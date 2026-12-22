"""Embeds texts with a Qwen3 embedding model in plain numpy, one layer in memory at a time (about 2 GB, no GPU).

    python -I qwen3_embed.py <model folder> <texts.json> <out.npy>

Python because the tokenizer and fast matrix products come as libraries. For tests, not for serving. The start that all
texts share is computed once. Last token, normalised, as the model's own server does it.
"""
import json, mmap, os, struct, sys, time
import numpy as np
from tokenizers import Tokenizer


class Weights:
    def __init__(self, folder):
        self.where, self.files = {}, {}
        for f in sorted(os.listdir(folder)):
            if f.endswith(".safetensors"):
                with open(os.path.join(folder, f), "rb") as h:
                    m = mmap.mmap(h.fileno(), 0, access=mmap.ACCESS_READ)
                n = struct.unpack("<Q", m[:8])[0]
                for name, t in json.loads(m[8:8 + n]).items():
                    if name != "__metadata__":
                        self.where[name.removeprefix("model.")] = (m, 8 + n, t)

    def raw(self, name):
        m, base, t = self.where[name]
        assert t["dtype"] == "BF16", t["dtype"]
        a, b = t["data_offsets"]
        return np.frombuffer(m, np.uint16, (b - a) // 2, base + a).reshape(t["shape"])

    def __call__(self, name):
        return widen(self.raw(name))


def widen(x):
    return (x.astype(np.uint32) << 16).view(np.float32)


def rms(x, w, eps):
    return x / np.sqrt((x * x).mean(-1, keepdims=True) + eps) * w


def main():
    folder, texts, out = sys.argv[1:4]
    c = json.load(open(os.path.join(folder, "config.json")))
    texts = json.load(open(texts))
    tok = Tokenizer.from_file(os.path.join(folder, "tokenizer.json"))
    tok = tok.compile() if hasattr(tok, "compile") else tok  # from tokenizers 1.0 on
    ids = [e.ids[:2048] for e in tok.encode_batch(texts)]
    w = Weights(folder)
    heads, kv, hd, eps = c["num_attention_heads"], c["num_key_value_heads"], c["head_dim"], c["rms_norm_eps"]
    theta = c.get("rope_theta") or c["rope_parameters"]["rope_theta"]
    # The shared start; at least one token of each text stays outside it.
    p = 0
    while all(len(i) > p + 1 and i[p] == ids[0][p] for i in ids):
        p += 1
    parts = [ids[0][:p]] if p else []
    parts += [i[p:] for i in ids]
    first = 1 if p else 0
    pos = np.concatenate([np.arange(p)] * first + [np.arange(p, p + len(i)) for i in parts[first:]])
    cut = np.cumsum([0] + [len(i) for i in parts])
    print(f"{len(ids)} texts, {cut[-1]} tokens after sharing the first {p}", flush=True)
    x = widen(w.raw("embed_tokens.weight")[np.concatenate(parts)])
    freq = 1.0 / theta ** (np.arange(0, hd, 2) / hd)
    angle = np.outer(pos, freq)
    cos = np.concatenate([np.cos(angle)] * 2, -1).astype(np.float32)[:, None]
    sin = np.concatenate([np.sin(angle)] * 2, -1).astype(np.float32)[:, None]

    def rope(t):
        return t * cos + np.concatenate([-t[..., hd // 2:], t[..., :hd // 2]], -1) * sin

    t0 = time.time()
    for n in range(c["num_hidden_layers"]):
        L = f"layers.{n}."
        h = rms(x, w(L + "input_layernorm.weight"), eps)
        q = rope(rms((h @ w(L + "self_attn.q_proj.weight").T).reshape(-1, heads, hd), w(L + "self_attn.q_norm.weight"), eps))
        k = rope(rms((h @ w(L + "self_attn.k_proj.weight").T).reshape(-1, kv, hd), w(L + "self_attn.k_norm.weight"), eps))
        v = (h @ w(L + "self_attn.v_proj.weight").T).reshape(-1, kv, hd)
        k, v = (np.repeat(a, heads // kv, 1).transpose(1, 0, 2) for a in (k, v))
        q = q.transpose(1, 0, 2)
        o = np.empty_like(q)
        for i in range(len(parts)):
            a, b = cut[i], cut[i + 1]
            ks, vs = k[:, a:b], v[:, a:b]
            seen = 0
            if i >= first and p:
                ks, vs, seen = np.concatenate([k[:, :p], ks], 1), np.concatenate([v[:, :p], vs], 1), p
            s = q[:, a:b] @ ks.transpose(0, 2, 1) / np.sqrt(hd)
            s += np.triu(np.full((b - a, b - a + seen), -np.inf, np.float32), seen + 1)
            s = np.exp(s - s.max(-1, keepdims=True))
            o[:, a:b] = s / s.sum(-1, keepdims=True) @ vs
        x = x + o.transpose(1, 0, 2).reshape(-1, heads * hd) @ w(L + "self_attn.o_proj.weight").T
        h = rms(x, w(L + "post_attention_layernorm.weight"), eps)
        g = h @ w(L + "mlp.gate_proj.weight").T
        g = g / (1 + np.exp(-np.clip(g, -80, 80))) * (h @ w(L + "mlp.up_proj.weight").T)
        x = x + g @ w(L + "mlp.down_proj.weight").T
        if n % 6 == 0:
            print(f"layer {n}, {time.time() - t0:.0f} s", flush=True)
    e = rms(x[cut[first + 1:] - 1], w("norm.weight"), eps)
    np.save(out, e / np.linalg.norm(e, axis=1, keepdims=True))
    print(f"done, {time.time() - t0:.0f} s")


main()
