# Local models on a laptop GPU: 0 of 80

**Host class:** a laptop with an RTX 3070 Laptop GPU (8 GB VRAM), 13 GB RAM and 8 GB swap. Inference ran on Lemonade/llama.cpp with CUDA.

**Commit run:** `37d494f`, with `scripts/local_prover.lua` and `scripts/lean_run.lua`. Timeouts are retried, and a probe decides whether the host or the proof is to blame.

**Settings:**
- `ROUNDS=2`, `SAMPLES=2`.
- `MAX_TOKENS=4000`, except Goedel, which ran at 8000.
- `LEMMA_FINDER` was **off**: the lemma finder is not on this host, so `lookups` is 0 in every row.

**Lemmas:** 10 in all.
- From `26d9b95`, Erdos1084EasyUpperD2: SectorInner, DistOfInner, CountByOrientation, ExistsTop, FLe.
- From `50481b1`, Erdos889V0Gt1: Bridge, Split, EvenExponent, NeThreePow, OtherPrime.

**llama.cpp settings for every model:**
- Model loading: `-ngl 99 -b 2048 -ub 512 -fa on`.
- Cache: `-ctk q8_0 -ctv q8_0 --cache-ram 1024`.
- Memory stayed flat throughout, at about 10.6 GB free RAM and about 1 GB swap.

## Control

Before the models ran, Lean (`lake env timeout -k 5 180 lean`, no network) checked the 10 finished proofs from main. It accepted **10/10**, each in 4–13 s. The run recorded no timeouts and no host-blamed failures.

## Models

| model (file, sha256) | context / slots | attempts | proved first try | proved after repair | seconds | tokens |
|---|---|---|---|---|---|---|
| unsloth Qwen3.5-4B-MTP `Qwen3.5-4B-UD-Q4_K_XL.gguf` `d2bfbee4de17c74e6308a4dc750be4c2271f92ae2df1e28f5c5afa0dcdb6fccc`, reasoning budget 0 | 131072 / 4 | 20 | 0 | 0 | 349 | 76253 |
| mradermacher Kimina-Prover-Distill-1.7B `Q4_K_M` `4f0b629850d8168e6c3c1ce2cb604a515db4bc5d35d8399c06f91797825b0802` | 40960 / 4 | 20 | 0 | 0 | 900 | 177597 |
| tinyopsec Pythagoras-Prover-4B `model_q4_k_m.gguf` `2e2ef65b9c91528ed60cd629c03e70217b5c9c41785b7e3c17f2693866a16023` | 8192 / 1 | 20 | 0 | 0 | 1465 | 178938 |
| mradermacher Goedel-Prover-V2-8B `Q4_K_M` `919203ed088d6260fbbe124688ca04cb3e213cf63a9ed35346c69e4bec914c02`, MAX_TOKENS 8000 | 32768 / 2 | 20 | 0 | 0 | 4414 | 297819 |

The failures were real:
- **Invented Mathlib names.** The models used constants that do not exist in v4.37.1.
- **Lean errors.** Instance synthesis failed, and `linarith` found no contradiction.
- **Truncated replies.** The reply was cut off before a complete code block. About half of Pythagoras's replies at 4000 tokens ended this way, and some of Goedel's at 8000 did too.

`results.jsonl` holds counts only, one line per attempt, with the fields `local_prover.lua` writes.
