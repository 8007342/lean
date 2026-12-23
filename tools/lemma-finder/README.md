# lemma-finder

Asks in plain words which Mathlib lemma says something, and prints only names Lean accepts.
It is expert E3 in `openspec/changes/lean-local-experts-runtime/design.md`. Everything stays on
this computer: Lean lists the declarations, the local embedding service compares meanings.

```sh
T=x86_64-unknown-linux-gnu; F=$CARGO_TARGET_DIR/release/lemma-finder
RUSTFLAGS="-C target-feature=+crt-static" cargo build --release --target $T --manifest-path tools/lemma-finder/Cargo.toml
mkdir -p $CARGO_TARGET_DIR/release && cp $CARGO_TARGET_DIR/$T/release/lemma-finder $F.new && mv $F.new $F
$F search "a prime that divides a product divides a factor" -k 5   # --no-check is faster
```

The program is static, because the service runs in the Lean image, whose glibc is older than the forge's. A static program cannot
resolve names there, so the service takes the embedding address from `TILLANDSIAS_INFERENCE_URL`, which the host sets. The linker's
warnings about `getaddrinfo` and `getpwuid_r` are expected.

**After a forge restart, look at `lean/.lake` first.** It must be a link to the compiled Mathlib in the cache. If it is a real directory, Lake
cloned the packages into the new checkout, and every check fails with "Imports are out of date" (`stale-imports` from the service). Then:

```sh
mv lean/.lake /some/other/place     # 197 MB of package sources; delete it once the link works
ln -s ~/.cache/tillandsias-project/lean/lake/lean__lean lean/.lake
```

The service notices by itself, within about a minute.

| Reply starts with | Exit | Meaning |
|---|---|---|
| a name | 0 | best first: name, module:line, score, then the signature Lean printed |
| `unsupported:` | 3 | best score is below the floor; Mathlib probably lacks it |
| `not-ready:` | 1 | no index, an index for another Mathlib, or no Lean or embedding service |

## The second layer: Lean Finder

`delta-lab-ai/lean-finder` runs on the processor as the service `lean-finder`: about 9 GB, most of it the mapped model file. To set it up again:

1. Build llama.cpp (used: `b13235`, commit 6790357) without a GPU, convert the model with its `convert_hf_to_gguf.py --outtype q8_0`, and put the result at
   `~/.cache/tillandsias-project/models/lean-finder-gguf/lean-finder-Q8_0.gguf`. Q4_K_M is only a little faster and less exact (cosine 0.988 against 0.9995).
2. Put `llama-server` and the libraries that `ldd` lists into `~/.cache/tillandsias-project/llama/`. The service starts it through the loader in that
   folder, since the service image has an older glibc and this forge has no static C++ library.
3. The vectors: `tools/embed-test/ExportTypes.lean` writes the corpus, a GPU embeds it (2.9 hours on our workstation), and
   `lemma-finder import-second <folder>` checks that the rows are our records and stores them as int8. Needed again after each change of Mathlib;
   until then the layer is skipped.

## Building the index

Needed after each change of the Mathlib revision in `lean/lake-manifest.json`. Run both through
`queue.submit` (`idempotent: true`):

- `lemma-finder extract`, class build, about 2 minutes: names, types and docstrings from Lean's
  environment (Mathlib, Batteries and Init, without tactics, private, deprecated or unnamed ones).
- `lemma-finder build --minutes 24`, class light: stops after that time and resumes when run
  again. Repeat it until it prints `complete`. All shards took 96 minutes together.

Data: `~/.cache/tillandsias-project/lemma-index/` (or `$LEMMA_INDEX`), 350,136 records: 179 MB
of vectors (512 dimensions, int8) and 126 MB of text.

## Two embedders

`LEMMA_MODEL` picks the embedder: `4b` (default, 512 dimensions) or `8b` (Qwen3-Embedding-8B, 4096
dimensions, kept in full so that a shorter vector can be cut from it). Each has its own folder,
`lemma-index` and `lemma-index-8b`, and `meta` records the model and the dimensions, so vectors of
one are never compared with a question of the other. The 8B index can start from a copy of the 4B
`records.tsv`. Its floor of 0.71 was chosen on the development questions. **Use the 4B:** on 891 public questions it is
slightly better, and its index is one eighth of the size (`plan/mathlib-access.md`, result of trial 2).

## Evaluation

`lemma-finder eval dev|held|all` runs `eval.tsv`. The questions were written before the index
existed; one expected name was corrected afterwards because Mathlib had renamed the theorem. The
floor (0.755) was chosen on the development questions; the held-out ones were then run once.

| | Development | Held out |
|---|---|---|
| Expected lemma in top 10 | 26/27 | 11/13 |
| Expected lemma first | 11/27 | 6/13 |
| Real questions refused | 0/27 | 0/13 |
| Absent topics refused | 7/7 | 3/3 |
| `grep -i` on a guessed name, first 10 matches | 19/27 | 11/13 |

The grep row is generous to grep: it searches the full names Lean gave, and the guesses were
written by someone who knows Mathlib's naming.

Missed: two-colourable iff no odd cycle (rank 27), coprime divisor of a product (rank 20),
pi is irrational (not in the top 100, though grep finds it at once).

## Weaknesses

- The floor is fragile: on the development questions the lowest real score was 0.759 and the
  highest absent one 0.751. An answer above the floor can still be beside the point.
- Lean confirms that a name exists, not that the lemma answers the question. Read the signature.
- Short, famous facts without a docstring can be missed. Also try grep or `exact?`.
- If you can guess the name, grep is about as good and quicker.

## Our own lemmas

`lemma-finder own` keeps a second, small index of what this project proved: `lean/LeanBoard/Proofs`, `lean/LeanBoard/Defs`
and the long tail in `lean/Tail`, private helpers included. Run it after a lemma is accepted. It reads again only the
files whose text, imports, toolchain or manifest changed. `search` and the service then show own entries beside the
Mathlib hits, each with its state. The index belongs to one checkout (`LEMMA_OWN` picks another folder); the Mathlib
index is not touched. `own list` counts the entries by state, `own ids` lists them, and `eval own [<questions.tsv>]`
measures what they add and cost (`own.tsv`, `plan/long-tail.md`).

The state is computed at each start and after each change, from what Lean said and from `lean/check-report.json`:

| State | Usable | Meaning |
|---|---|---|
| `kernel-checked` | yes | In the files behind a proof that the report calls kernel-checked, and none of those files, the toolchain or the manifest changed since |
| `compiled` | yes | Lean accepted it without `sorry` and with the standard axioms only; the checker has not confirmed it. Definitions are at most this, since the checker trusts them |
| `open` | no | It ends in `sorry`, or uses something of ours that does |
| `refuted` | no | From `lean/Tail/Refuted`: Lean proved that the statement after the `¬` is false |
| `extra-axioms`, `changed` | no | Rests on another axiom; the file changed since it was read |

## Serving it warm

`lemma-finder serve --port 7701 [--leans 1]` keeps the index in memory and one or more Lean processes warm
(lean-lsp-mcp children, `exact?` table built at start), and answers `health`, `search` and `check` requests in
milliseconds. The contract other tools code to, and the measurements, are in `PROTOCOL.md`. In the project's
service slot it is started from `.tillandsias/config.toml`; inside a forge, run it by hand with `--leans 1`.

`lemma-finder text` builds the full-text index (tantivy, BM25) beside the vectors in about a second (41 MB);
`serve` then answers `mode: "text"` too. What each mode finds, measured, is at the end of `PROTOCOL.md`.

`lemma-finder eval file <questions.tsv>` scores any list of `label<TAB>declaration<TAB>question` lines and prints the first 50
hits of each, which is what a reranker needs.
