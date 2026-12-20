---
id: lean/local-models-and-retrieval
claim: >
  As of 2026-12-20 the strongest published open-weight Lean 4 prover we found
  with a 4-bit GGUF small enough for 24 GB of VRAM is Goedel-Prover-V3 (27B,
  Apache-2.0, Lean 4.34), and Mathlib premise selection can run fully offline.
applies_to: [lean-proving, premise-selection, local-inference, autoformalization, proof-checking]
tags: [lean4, mathlib, prover-models, embeddings, reranker, mcp, comparator, licences]
sources:
  - url: https://princeton-pli.github.io/Goedel-Prover-V3/
    kind: primary-report
    title: "Goedel-Prover-V3: A Frontier Lean Agent for Research-level Mathematics on a Single GPU"
    authors: Park, S.; Ortega, T.; Porto, R.; et al.
    year: 2026
    venue: Princeton Language and Intelligence (project page; paper forthcoming)
    archived: "pending: no archive copy was made in this session"
    retrieved: 2026-12-20
  - url: https://github.com/chasenorman/PremiseSelection
    kind: primary-report
    title: PremiseSelection (local premise selector for Lean)
    authors: chasenorman (GitHub account)
    year: 2026
    venue: GitHub
    archived: "pending: no archive copy was made in this session"
    retrieved: 2026-12-20
  - url: https://arxiv.org/abs/2605.13137
    kind: primary-report
    title: "LeanSearch v2: Global Premise Retrieval for Lean 4 Theorem Proving"
    authors: Gao, G.; Sun, Z.; Jiang, J.; et al.
    year: 2026
    venue: arXiv (read through the huggingface.co/papers mirror)
    archived: "pending: no archive copy was made in this session"
    retrieved: 2026-12-20
  - url: https://github.com/leanprover/lean4/blob/v4.37.1/src/lake/Lake/CLI/Help.lean
    kind: primary-report
    title: Lake CLI help text, Lean v4.37.1
    authors: Lean project
    year: 2026
    venue: GitHub
    archived: "pending: no archive copy was made in this session"
    retrieved: 2026-12-20
authority: primary
strength: single-study
since: 2026-12-20
last_verified: 2026-12-20
status: current
origin: project
---
# Local models, retrieval and proof-checking tools for Lean 4

@trace spec:research-records

## How to read this

- **Reports** = the linked source says so. **Inference** = our reasoning.
  **Unverified** = we could not confirm it.
- Benchmark numbers are the authors' own. Nothing was downloaded or run here:
  no speed, VRAM or accuracy figure was measured on the A5000.
- "File size" is the byte count listed by the Hugging Face API, in decimal GB.
  24 GB of VRAM must also hold the context (KV cache) and buffers.
- The project is on Lean 4.37.1 / Mathlib v4.37.1.

## Claim

Goedel-Prover-V3 is the first prover to try locally, behind an agent loop that
can run Lean. For retrieval, local PremiseSelection/LeanHammer plus local
Loogle come first, then a Lean-tuned embedder or a reranker. Proofs should be
judged by the checkers already inside Lean 4.37.1.

## Recommended additions (inference, in order)

1. **Retrieval without a model server:** `PremiseSelection` (or LeanHammer,
   which uses it) and lean-lsp-mcp with local-only Loogle.
2. **Prover:** Goedel-Prover-V3 Q4_K_M, with a bash/Lean tool loop.
3. **Semantic search:** index the Apache-2.0 LeanSearch v2 Mathlib JSONL with
   the Qwen3-Embedding-4B already present, and add Qwen3-Reranker-4B. Compare
   with Lean Finder before replacing anything.
4. **Final check:** `lake comparator` or `lake check`, with an axiom allow-list.
5. **Faithfulness:** CriticLeanGPT-Qwen3-14B-RL as a warning signal only, never
   as the approval.

A prover at Q4 nearly fills the card, so embedder, reranker and prover should
be loaded in turn, or the small ones run on CPU (inference from file sizes).

## 1. Premise selection and lemma search

| Tool | Offline? | What the source reports |
|---|---|---|
| `exact?`, `apply?` | Yes, in core | Library-search tactics ([source](https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Tactics.lean)) |
| `suggestions`, `grind +suggestions` | Yes, in core | Use the registered suggestion engine ([tactic](https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Tactics.lean), [grind config](https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Grind/Config.lean)). The default is the symbolic "Sine Qua Non" plus current-file theorems ([source](https://github.com/leanprover/lean4/blob/v4.37.1/src/Lean/LibrarySuggestions/Default.lean)) |
| PremiseSelection | Yes, after one download | Local embedding model, no GPU, no internet, under 1 s; importing it binds `+suggestions` ([README](https://github.com/chasenorman/PremiseSelection)). The v4.37.0 release has `mathlib.db` (925 MB) and `lean.db` (128 MB) ([releases](https://github.com/chasenorman/PremiseSelection/releases)). MIT |
| LeanHammer (`hammer`) | Yes, from v4.36.0 | Earlier versions relied on an external premise server; selection is now local. Supports stable Lean v4.20.0 to v4.37.0. Combines Aesop, Duper/Zipperposition, grind and Lean-SMT/cvc5 ([README](https://github.com/JOSHCLUNE/LeanHammer)). Apache-2.0 |
| Loogle | Yes | Pattern/type search, not semantic. Must be built with the project's toolchain ([README](https://github.com/nomeata/loogle)). lean-lsp-mcp measured about 13 GiB peak RAM for the first Mathlib index and 7 GiB for a warm load ([README](https://github.com/oOo0oOo/lean-lsp-mcp)). Apache-2.0 |
| LeanSearch v2 | Yes, heavy | Qwen3-Embedding-8B plus Qwen3-Reranker-8B; the README says at least 2 GPUs. Corpus is Mathlib v4.28.0-rc1 ([README](https://github.com/frenzymath/LeanSearch-v2)). Apache-2.0 |
| Lean Finder | Yes | Fine-tuned 8B embedder, at least 16 GB VRAM; ready indices for Mathlib 4.19, 4.24, 4.28; can index your own corpus ([README](https://github.com/delta-lab-ai/lean-finder), [weights](https://huggingface.co/delta-lab-ai/lean-finder)). Apache-2.0 |
| LeanExplore | Yes | BM25 + FAISS + Qwen3-Embedding-0.6B + Qwen3-Reranker-0.6B; offline after the data and model fetch; GPU optional ([docs](https://github.com/lean-explore/lean-explore/blob/main/docs/local-backend.md)). Also indexes FormalConjectures. Apache-2.0. Hosted MCP: 30 POST requests per IP per 60 s ([README](https://github.com/lean-explore/lean-explore)) |
| `#leansearch`, `#statesearch`, `#loogle` | **No** | LeanSearchClient calls remote APIs ([README](https://github.com/leanprover-community/LeanSearchClient)) |
| ReProver (LeanDojo) | Yes, dated | MIT ByT5-small retriever, 218M parameters, last changed 2024-07 ([weights](https://huggingface.co/kaiyuy/leandojo-lean4-retriever-byt5-small)); repo last pushed 2025-01 ([repo](https://github.com/lean-dojo/ReProver)) |
| Moogle | No self-host route found | Current status **unverified**: moogle.ai was blocked here. A search summary of a community post calls it one of the first semantic Mathlib searches ([post](https://leanprover-community.github.io/blog/posts/searching-for-theorems-in-mathlib)) |

**Quality evidence, which conflicts.** The LeanSearch v2 abstract reports
nDCG@10 of 0.62 against 0.53 for the next system, *without* domain fine-tuning,
and proof success of 20% against 4% with no retrieval in one fixed prover loop
([paper](https://arxiv.org/abs/2605.13137)). A search summary of LeanExplore
Bench puts hosted Lean Finder first (72.7) ahead of LeanSearch (61.9) and
LeanExplore (40.0) ([paper](https://arxiv.org/pdf/2612.00494)); we could not
open that paper, so those figures are **unverified**.

**Embedding weights specialised for Lean/Mathlib:**

| Weights | Size | Licence | Notes |
|---|---|---|---|
| [lean-finder](https://huggingface.co/delta-lab-ai/lean-finder) | 8.2B | Apache-2.0 | Best-documented choice. The [v2 preview](https://huggingface.co/delta-lab-ai/lean-finder-v2-preview) has no card and no licence |
| [hpsearch family](https://huggingface.co/humanize-prover) | 0.3B to 7.6B | Apache-2.0 | Qwen3 embedders and [rerankers](https://huggingface.co/humanize-prover/hpsearch-rerank-4b-state-v2), several tuned on proof states. The linked code repo returned 404, and the cards we read give no scores |
| [hawk-embed-lean4-32m](https://huggingface.co/hawktalktech/hawk-embed-lean4-32m) | 32M | Apache-2.0 | CPU/ONNX, meant for fusion with BM25. Author-reported R@10 gain over BM25 alone is 12.3 points; last changed two days before this record |
| [lean-premise-distilroberta](https://huggingface.co/chasenorman/lean-premise-distilroberta-GGUF) | 82M | MIT | GGUF; its card targets a llama.cpp *fork* |
| [LeanSearch-PS](https://huggingface.co/FrenzyMath/LeanSearch-PS) | LoRA on e5-mistral-7b | none stated | Older (2025) |

**Inference for Local Experts:** the [LeanSearch v2 JSONL](https://huggingface.co/datasets/FrenzyMath/lsv2-mathlib-v4.28.0-rc1-jsonl)
(Apache-2.0) supplies informal descriptions ready to embed. The published
cuVS index cannot be queried with Qwen3-Embedding-4B, because it was built with
the 8B model. The corpus is nine minor versions behind, so every hit needs a
`#check`.

## 2. Open-weight provers and 24 GB

| Model | Parameters, licence | Reported result | Lean version | 24 GB? (inference from file size) |
|---|---|---|---|---|
| **[Goedel-Prover-V3](https://huggingface.co/PrincetonPLI/Goedel-Prover-V3)** (Dec 2026) | 27B, Apache-2.0 | PutnamBench 665/672 @4; FATE-H 95/100, FATE-X 59/100, ArXivLean 17/46 @1 ([site](https://princeton-pli.github.io/Goedel-Prover-V3/)) | 4.34.0 | [Q4_K_M 16.8 GB, Q5_K_M 19.4 GB](https://huggingface.co/mradermacher/Goedel-Prover-V3-GGUF): yes |
| [Leanstral 1.5](https://huggingface.co/mistralai/Leanstral-1.5-119B-A6B) (Jul 2026) | 119B MoE, 6.5B active, Apache-2.0 | PutnamBench 587/672 @8; FATE-H 87, FATE-X 34; miniF2F 100% ([Mistral](https://mistral.ai/news/leanstral-1-5/)) | Not stated | [Q4_K_M 72.2 GB](https://huggingface.co/GZGavinZhao/Leanstral-1.5-119B-A6B-GGUF): no; it would also need most of system RAM |
| [OProver](https://huggingface.co/m-a-p/OProver-32B) (2026) | 8B and 32B, Apache-2.0 | 32B: miniF2F 93.3%, PutnamBench 11.3% @32 ([paper](https://arxiv.org/abs/2605.17283)) | 4.15.0 | [32B GGUF](https://huggingface.co/mradermacher/OProver-32B-GGUF): Q4 probably, with little context |
| [Pythagoras-Prover](https://huggingface.co/Pythagoras-LM/Pythagoras-Prover-4B) (Jun 2026) | 4B and 32B, Apache-2.0 | 4B: miniF2F 86.1% @32 ([paper](https://arxiv.org/abs/2606.12594)) | 4.9.0-rc1 | [4B Q8 about 4.7 GB](https://huggingface.co/tinyopsec/Pythagoras-Prover-4B-GGUF): easily; [32B Q4 19.8 GB](https://huggingface.co/mradermacher/Pythagoras-Prover-32B-GGUF): tight |
| [Goedel-Prover-V2](https://huggingface.co/Goedel-LM/Goedel-Prover-V2-8B) (2025) | 8B and 32B, Apache-2.0 | miniF2F 84.6% (8B), 90.4% (32B, self-correction); 32B PutnamBench 86 ([paper](https://arxiv.org/abs/2508.03613)) | 4.9 | [8B Q8 8.7 GB](https://huggingface.co/mradermacher/Goedel-Prover-V2-8B-GGUF): yes; [32B Q4 19.8 GB](https://huggingface.co/mradermacher/Goedel-Prover-V2-32B-GGUF): tight |
| [BFS-Prover-V2](https://huggingface.co/ByteDance-Seed/BFS-Prover-V2-7B) (2025) | 7B and 32B, Apache-2.0 | miniF2F 82.4% (7B); 95.08% (32B with planner) | 4.10.0 ([paper](https://arxiv.org/abs/2509.06493)) | 7B: yes. Emits one tactic per state, so it needs a tree-search driver |
| [Kimina-Prover](https://huggingface.co/project-numina/Kimina-Prover-Distill-8B) (2025) | 1.7B, 8B: Apache-2.0; [72B](https://huggingface.co/project-numina/Kimina-Prover-72B): MIT | miniF2F @32: 77.86% (8B), 84.0% (72B) | 4.15.0 per [SafeVerify](https://github.com/GasStationManager/SafeVerify) | 8B: yes; 72B: no |
| [DeepSeek-Prover-V2-7B](https://huggingface.co/deepseek-ai/DeepSeek-Prover-V2-7B) (2025) | 6.9B, DeepSeek model licence | The card's headline 88.9% miniF2F is the 671B model, not the 7B | 4.9.0-rc2 ([paper](https://arxiv.org/abs/2504.21801)) | Yes |

"Lean version" is the evaluation or harness version. We did not establish the
exact versions behind each model's training data.

**Version drift (inference).** Most 2025-era models target Lean 4.9 to 4.15 and
will tend to emit renamed lemmas and old syntax on 4.37.1. V3 is the closest
(three minor versions behind), and it searches the installed Mathlib and
repairs from compiler errors, so it should tolerate drift best.

**Caveats on V3:**

- The reported scores do not come from a 24 GB card: the authors tested with
  80 GB GPUs, a 262,144-token context and a 2M-token budget per attempt, and one
  full-budget attempt takes about 12 h at their load
  ([repo](https://github.com/princeton-pli/Goedel-Prover-V3)). The effect of Q4
  is **unverified**, so do not expect those scores locally.
- Inference from its [config](https://huggingface.co/PrincetonPLI/Goedel-Prover-V3/raw/main/config.json)
  (16 full-attention layers, 4 KV heads, head size 256): about 64 KiB per token
  at 16-bit, so 64k tokens cost about 4 GiB. Q4_K_M with 64k context should fit.
- The model expects one `bash` tool, `qwen3_coder` tool calls, and its thinking
  returned across turns. Whether Ollama or Lemonade preserve this is **unverified**.
- The GGUF is a third-party conversion.

## 3. Autoformalisation and faithfulness

**Formalisers** (natural language to a Lean statement):

| Model | Licence | Reported |
|---|---|---|
| [Goedel-Formalizer-V2](https://huggingface.co/Goedel-LM/Goedel-Formalizer-V2-8B) 8B, 32B | Apache-2.0 | 32B: 228/300 Omni-MATH statements, against 161/300 for a Kimina formaliser |
| [ReForm-8B](https://huggingface.co/GuoxinChen/ReForm-8B) | Apache-2.0 | Generates, self-checks, refines; +22.6 points on average over the strongest baselines ([paper](https://arxiv.org/abs/2510.24592)) |
| [StepFun-Formalizer](https://huggingface.co/stepfun-ai/StepFun-Formalizer-7B) 7B, 32B | Apache-2.0 | Scores not extracted; see the [paper](https://arxiv.org/abs/2508.04440) |
| [Kimina-Autoformalizer-7B](https://huggingface.co/project-numina/Kimina-Autoformalizer-7B) | Apache-2.0 | Competition-style problems; 38.0% single-pass accuracy in [CriticLean's test](https://arxiv.org/abs/2507.06181) |

**Checkers** (does the Lean statement match?):

| Model | Reported | Licence |
|---|---|---|
| [CriticLeanGPT-Qwen3](https://huggingface.co/m-a-p/CriticLeanGPT-Qwen3-14B-RL) 8B, 14B, 32B | Accuracy 79.8 / 84.8 / 87.0% on 500 balanced pairs ([paper](https://arxiv.org/abs/2507.06181)) | No licence metadata on any of the three weights; the [8B card](https://huggingface.co/m-a-p/CriticLeanGPT-Qwen3-8B-RL) is a dataset README that says Apache-2.0 |
| [FormalRx-8B](https://huggingface.co/LARK-Lab/FormalRx-8b) | Verdict F1 0.88, plus error type, location and a fix; data unified to Lean 4.24 ([paper](https://arxiv.org/abs/2607.04655)) | **No model card, no licence** |
| [FormalAlign](https://huggingface.co/alisa-yingjia-wan/formalalign_v1-mistral-mma-forml4) 7B | Not checked | No licence stated |

We found no small cross-encoder reranker trained for faithfulness; the ones
above are fine-tuned language models.

The ReForm paper reports that human experts themselves make semantic errors in
up to 38.5% of cases ([paper](https://arxiv.org/abs/2510.24592)).
**Inference:** a local critic with 13 to 20% error can flag statements for
review but cannot certify them. Useful extra tests are back-translation, trying
to prove the negation, and checking that the hypotheses are not contradictory.
Lean's own checker says the same about its limits: it cannot tell whether a
challenge statement means what its author intended
([help text](https://github.com/leanprover/lean4/blob/v4.37.1/src/lake/Lake/CLI/Help.lean)).

## 4. Agent tooling

**[lean-lsp-mcp](https://github.com/oOo0oOo/lean-lsp-mcp)** 0.33.0, MIT
([tool list](https://github.com/oOo0oOo/lean-lsp-mcp/blob/main/docs/tools.md)):

- *Local, file and proof state:* `lean_file_outline`, `lean_diagnostic_messages`,
  `lean_goal`, `lean_term_goal`, `lean_hover_info`, `lean_declaration_file`,
  `lean_references`, `lean_completions`, `lean_run_code`, `lean_multi_attempt`,
  `lean_code_actions`, `lean_get_widgets`, `lean_get_widget_source`,
  `lean_profile_proof`, `lean_verify`, `lean_minimal_hypotheses`.
- *Local, other:* `lean_local_search` (needs ripgrep), `lean_build`.
- *Remote by default:* `lean_leansearch`, `lean_loogle`, `lean_leanfinder`,
  `lean_hammer_premise`. Most are limited to 3 requests per 30 s each.
- *Going local:* `LEAN_LOOGLE_LOCAL=true` **and** `LEAN_LOOGLE_LOCAL_ONLY=true`
  (otherwise it falls back to the remote service); `LEAN_FINDER_URL` and
  `LEAN_HAMMER_URL` for self-hosted servers. We saw no URL override for
  `lean_leansearch`; disable it with `LEAN_MCP_DISABLED_TOOLS`.
- Remote tools send queries or goal text to third parties (inference).

**Other runners:**

| Tool | Status |
|---|---|
| [Lean REPL](https://github.com/leanprover-community/repl) | Apache-2.0, active. Tag v4.37.0 exists; v4.37.1 returned 404. Use it at v4.37.0 built with the project toolchain (compatibility **unverified**) |
| [Pantograph](https://github.com/leanprover/Pantograph) | Apache-2.0; toolchain 4.35.0. Executes proofs and inspects the environment, which suits tree search (inference). Python wrapper: [PyPantograph](https://github.com/stanford-centaur/PyPantograph) |
| [Kimina Lean Server](https://github.com/project-numina/kimina-lean-server) | MIT; parallel REPL over HTTP; default Lean 4.26.0, 8 GB cap per REPL; last push 2026-01. The version is configurable; 4.37.1 is **unverified** |

**Proof checking against cheating:**

- **Already in the toolchain.** The standalone
  [comparator](https://github.com/leanprover/comparator) is deprecated and
  merged into core as of v4.35.0 (`lake comparator`, `lake check`).
  [lean4checker](https://github.com/leanprover/lean4checker) is deprecated too;
  it ships as `leanchecker` from v4.28.0.
- `lake comparator` checks that the solution proves the *same statement* as a
  trusted challenge file, uses only permitted axioms, and passes the kernel.
  `--paranoid` adds lean4lean, nanoda, con-leche, con-ron and
  leanchecker-paranoid ([help text](https://github.com/leanprover/lean4/blob/v4.37.1/src/lake/Lake/CLI/Help.lean)).
- It requires `bubblewrap`, an unprivileged user, and a clean build with no
  existing `.lake`. `bwrap` is on PATH in this forge; whether its sandbox works
  inside this container is **unverified**.
- [SafeVerify](https://github.com/GasStationManager/SafeVerify) (Apache-2.0)
  compares two `.olean` files and allows only the three standard axioms. Its
  toolchain is 4.27.0, so the built-in tools are the better fit here (inference).
- **Inference for this project:** "no `sorryAx`" alone is too weak for status
  `proved`, since a file can add its own axiom or alter the statement. Accept
  only `propext`, `Classical.choice` and `Quot.sound`, and compare against a
  trusted statement file.

## 5. Licences needing the operator's attention

- **Gated downloads:** none recommended here. The Hugging Face API showed
  `gated: false` for every original repository we queried. One third-party
  *mirror* of Kimina-Prover-72B (`Infinite-Information/...`) is gated; use
  `project-numina`.
- **Custom terms:** DeepSeek-Prover-V2 uses the
  [DeepSeek model licence](https://github.com/deepseek-ai/DeepSeek-Prover-V2/blob/main/LICENSE-MODEL)
  with use-based restrictions that pass to derivatives. Some third-party GGUFs
  label it MIT; the original card does not.
- **No licence stated (ask the authors or avoid):** FormalRx-8B, FormalAlign,
  lean-finder-v2-preview, LeanSearch-PS. CriticLeanGPT is unclear.

## Gaps and blocked hosts

- **Connection reset from this forge:** arxiv.org, lean-lang.org,
  loogle.lean-lang.org, leansearch.net, leanexplore.com, moogle.ai,
  leanpremise.net, openreview.net, aclanthology.org, proceedings.mlr.press,
  mathlib-changelog.org, opentrain.ai.
- **Consequence:** the remote lean-lsp-mcp tools for Loogle, LeanSearch and
  hammer premises would likely fail here, which favours local search (inference).
- arXiv papers were read through the huggingface.co/papers mirror when it had
  them. Not mirrored: LeanExplore Bench (2612.00494), Lean Finder V2 (2610.30843).
- LeanHammer and PremiseSelection are tagged for v4.37.0; building them on
  4.37.1 is **unverified**.

## How it applies

- As per research:lean/local-models-and-retrieval, try Goedel-Prover-V3 Q4_K_M
  on a few already-solved board problems before relying on it.
- Keep retrieval local, and confirm every retrieved name with `#check`.
- Let `lake comparator` or `lake check`, not a model, decide `proved`.
- Treat a faithfulness model's "match" as a hint; a person approves statements.

## Provenance

Every claim is linked in place. The four main sources are in the header; all
were retrieved 2026-12-20, and archive copies are pending.
