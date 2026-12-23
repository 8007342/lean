# Faster access to Mathlib: what to try, in what order, and how we decide

Status: plan, 2026-12-21, by the coordinator. The operator asked for it. Pass marks below are set before any trial runs.

## 1. The question

Mathlib (8,785 files, 7.2 GB compiled, 350,136 statements in our index) costs us time in three places:

| Cost | Measured on 2026-12-21 | Fixed by |
|---|---|---|
| Starting Lean again for every check | 3.3 s with Mathlib; BFS-Prover spent 6.5 s per step over 1,413 steps | Trial 1 |
| Not knowing a lemma's name | the 4B index finds 37 of 40 in its top 10; the final names still come from the model | Trials 2 and 4 |
| Closing small goals by hand | `exact?` takes 9.5 s, of which 5.7 s builds a table that is thrown away | Trials 1 and 3 |

It is **not** why the first swarm failed: Kimina 8B spent nearly all of its 11 hours writing, and 107 of 299 replies were cut
off. Better access helps a prover that can already prove. Trial 5 tests whether it helps ours.

## 2. What we found already

- **We have a warm Lean today.** `lean-mcp` (lean-lsp-mcp 0.33.0) runs in every forge with a Lean project. Loading Mathlib
  costs 5 to 7 s per kind of call; after that, a small check took 0.01 s and four tactics on one goal took 0.11 s together.
  Trivial goals, one client: Trial 1 measures real ones.
- The same server has switches for a REPL (`LEAN_REPL`) and a local Loogle (`LEAN_LOOGLE_LOCAL`). The host sets them.
- **LeanSearch v2 uses the embedder we chose**, Qwen3-Embedding-8B, and then a reranker. Its question set is public
  (Apache-2.0): 200 declarations, 946 questions; 188 of the 200 are in our index by name. That is a far better test than our 50.
- Qwen3-Reranker-4B, which its public site uses, is already on our inference service.
- **What the papers report** (opened 2026-12-21; the figures were extracted by a small model, so check a table before quoting it):
  - LeanSearch v2 ([2605.13137](https://arxiv.org/html/2605.13137v1)), recall in the top 10 on MathlibQR: 0.657 with the embedder
    alone, 0.780 with the 8B reranker; LeanFinder 0.698, LeanExplore 0.569. So most of the gain may come from the reranker, and
    trial 2 must score it separately. It embeds the statement **and** a description in words.
  - The same paper, Claude Sonnet 4.5 with 8 rounds, 100 FATE-H problems: 4 solved with no search, 14 with standard search, 20 with
    the reasoning mode. Search can matter a lot for a strong prover. This is not evidence about our small ones.
  - LeanExplore's benchmark ([2612.00494](https://arxiv.org/html/2612.00494)): 3,200 questions, CC BY 4.0. Its authors build one of the
    engines compared, and it has no row for a plain embedder. A possible second test set.
  - Kimina Lean Server ([2504.21230](https://arxiv.org/abs/2504.21230)) claims checks 1.5 to 2 times faster. Our trial 1 is not
    comparable: different files and a different baseline.

## 3. The trials

Each trial changes one thing. Lemmas for trials 3 and 5 are ones **we** already proved, with our proof files and their
imports removed from reach, so a tool cannot find the answer in the project.

| | Trial | Where | Test | Keep it if | Stop if |
|---|---|---|---|---|---|
| 1 | **Warm Lean** through `lean-mcp`, as a new way to check in `scripts/lean_run.lua` | coordinator forge | Replay stored swarm answers and all solved lemmas both ways, plus the cheat suite's files | same verdict on every file, and the median BFS-Prover check at least 3 times faster | one wrong "accepted" that we cannot explain |
| 2 | **8B index**, then **8B + reranker 4B** | coordinator forge, GPU of the workstation | the 188 known declarations of MathlibQR, and our 50 questions; the 4B index is the baseline | recall in the top 10 beats the 4B by 5 points or more on MathlibQR, and it does not lose on our 40 | less than that: keep the 4B, which is smaller |
| 3 | **LeanHammer**, and its premise selector alone | memo, in a separate Lake project on v4.37.0 | solved lemmas and their small gaps, 60 s each, against our tactic list | it closes at least 3 goals that the tactic list does not, and those proofs compile **without** the hammer | it does not build in one session, or needs more than 11 GiB |
| 4 | **Loogle**, run locally | the workstation, its own container | 20 questions by shape taken from our proofs, next to the winner of trial 2 | it finds at least 4 lemmas the index misses in its top 10 | the index covers it |
| 5 | **All that passed, in the swarm** | both forges | the same lemmas, budget and model, with and without the new tools | more lemmas closed for the same Lean time and tokens | no difference: say so, and spend the effort on the models |

**Order:** 1 and 2 first and side by side (one needs Lean, the other the GPU), 3 at the same time on memo, then 4, then 5.

Not planned, and why: **Kimina Lean Server** solves the same problem as trial 1 for many machines; take it up if one warm
Lean is not enough. **Pantograph** steps through proof states; its main branch is on Lean 4.35. **LeanExplore** is a second search of the
kind we have. **Snapshots of proof states** need a patched Lean, and we do not patch what we trust.

### Result of trial 1 (2026-12-21): kept

- 89 files (34 accepted proofs, a broken copy of each, 21 files from the first swarm): the same verdict and the same number of
  errors as a fresh Lean on every file.
- 55 of them again, without the broken copies, grouped by import line: median 0.09 s against 3.11 s; 11.9 s plus 56.4 s of loading, against
  179 s. Each change of the import line costs about 4 s, so a worker should stay on one lemma or one import line.
- First measurement, in mixed order: accepted proofs took 4.3 s against 3.2 s, because nearly every file changed the import
  line. The broken copies are not a fair timing, since Lean reuses the unchanged part.
- **Client built (2026-12-22):** `lemma-finder serve` keeps Lean warm, and `lemma-finder check FILE` prints what
  `lean FILE` prints. `scripts/lean_run.lua` uses it first and starts Lean as before when no warm Lean answers (exit
  75), so the swarm, CentiLEAN and the local prover all use it. On 10 files of the first swarm: same exit code and
  same errors on all 10, 2.3 s in total against 31.7 s. Restarts: a Lean child is replaced after 300 checks or a
  timeout. Still to measure: memory over a long run. The first `exact?` in a child costs about 10 s, so the service
  runs one at start.

### Result of trial 2 (2026-12-21): keep the 4B

MathlibQR questions whose declaration is in our index: 891, about 188 declarations. Right name in the top 10:

| Search | Top 1 | Top 10 | Top 50 | Our 40 questions, top 10 |
|---|---|---|---|---|
| **4B, 512 dimensions (kept)** | 33.1 % | **69.8 %** | 82.8 % | 37 |
| 8B, 4096 dimensions | 32.4 % | 66.7 % | 81.9 % | 38 |
| 4B, then `bge-reranker-v2-m3` on its top 50 | 35.5 % | 66.6 % | 82.8 % | not run |

- The mark was 5 points better. The 8B is 3.1 points **worse** (95 % interval 0.2 to 6.0, resampling declarations). The reranker is
  3.2 worse, and that may be chance (interval 6.8 worse to 0.3 better).
- The planned reranker, Qwen3-Reranker-4B, was **not tested**: the copy on our service is a broken conversion that crashes the
  model server. A good copy is a new download, so it needs the operator's yes. LeanSearch v2 gained 12 points with a larger
  one of that family, so this is still the best next try.
- The paper's 0.657 for the 8B alone is close to our 0.667, though the questions and the embedded text are not the same.
- `eval file` in `tools/lemma-finder` repeats the test. The 8B index may be deleted; it takes 1.4 GB.

### Trial 5 (2026-12-22): Lean Finder, a second embedder. Misses the bar for replacing the 4B, helps as a second layer

`delta-lab-ai/lean-finder` (8B, Apache-2.0, revision `a9e31229`) with its own index for Mathlib v4.28. Only the 200,394 names that both indexes have
are candidates, and only questions whose answer is among them count, so the figures are higher than in trial 2 and fair to both.
The questions ran on the processor (`tools/embed-test/`); 24 texts embedded that way match the published vectors (cosine 0.9998 or more).

| MathlibQR, 555 questions, 120 theorems | First | Top 10 | Top 50 |
|---|---|---|---|
| 4B, 512 numbers (today) | 43.8 | 78.7 | 89.7 |
| Lean Finder, all 4096 numbers | 53.7 | 82.9 | 92.4 |
| Lean Finder, first 1024, int8 | 52.8 | 83.2 | 92.3 |
| Both, fused by rank | 52.1 | 83.2 | 95.1 |
| Either one (the ceiling for a judge after them) | | | 96.2 |

- **The bar set before the test was +5 points in the top 10. It got +4.1** (95 % interval +0.2 to +8.3, by theorem). Not reached.
- What the bar did not ask: first place +9.9 (+4.3 to +15.5), and either top 50 against today +6.5 (+4.2 to +8.9). The second is what counts when Lean
  judges the candidates (`goal` in `tools/lemma-finder/PROTOCOL.md`).
- Our own 37 questions agree: first 54 to 73 %, top 10 94.6 to 100 %. Few questions, so a hint only.
- 1024 numbers as int8 lose nothing here: about 360 MB for our 350,136 records.
- **What it would cost:** its index has only 200,394 of our 350,134 names, so ours must be embedded once on the GPU, where it does not fit beside the
  Qwen4-35B-A3B. That is the operator's decision. Unknown: whether the model saw questions like MathlibQR in training.

**The whole index (2026-12-22 and 23).** Our workstation embedded all 350,136 records on its GPU, so all 891 questions count:

| MathlibQR, 891 questions, 188 theorems, no floor | First | Top 10 | Top 50 |
|---|---|---|---|
| 4B, 512 numbers | 33.2 | 70.0 | 82.9 |
| Lean Finder, first 1024, int8 | 42.0 | 71.8 | 85.1 |
| Both, fused by rank | 41.0 | 74.9 | 87.9 |
| Either one | | | 90.3 |

- **Alone it does not replace the 4B:** top 10 +1.8 (-1.8 to +5.4), far below the bar of +5. **Beside it, it helps:** fused top 10 +4.8 (+2.5 to +7.2).
- Part of the gain in the top 50 is only a longer list: the 4B's own top 100 has 86.8 %.
- On the 336 questions whose theorem is **not** in its published index, it alone is no better in the top 10 (-2.4, -8.9 to +4.2); fused still +4.5 (+0.3 to +8.7).
  It may know the older theorems from training.
- **Live, with the floor: 546 to 643 of 891 in the top 10, first 288 to 370, wrongly refused 72 to 42**, all 10 absent topics still refused. Much of the gain is
  fewer refusals. The fusion rule was chosen among eight on these same questions; the eight lie between +7.7 and +11.4, so expect a little less elsewhere.
- **As candidates for Lean the gain does not show yet:** on 32 goals the right lemma was first of `closes` in 26 with and without it.
- It runs on the processor, 0.8 s a question, and needs no room on the GPU.

Also measured on 2026-12-22, on the 891 questions: all 2560 numbers of the 4B to sort its top 50 again gives +3.5 in the top 10 (+0.4 to +6.8, 223 questions);
word search adds candidates (top 50 of either 84.1 against 82.9) but makes a fused list worse.

## 4. How it fits the forge

- **Trust does not move.** Warm Lean, the hammer and search are for finding a proof. Only `scripts/check_proofs.lua` accepts
  one: a fresh Lean, the locked statement, the three standard axioms, the kernel replay.
- **No new dependency in `lean/`.** The hammer brings Duper, lean-smt, cvc5 and Zipperposition. They stay in a separate Lake
  project, and only finished proof text crosses over. If its proofs need its own library, that text does not count.
- **Memory.** One Lean with Mathlib peaks at 4.2 GB. Here, normal calls share 16 GiB, so one warm Lean leaves room for about two
  other checks. memo reports about 11.7 GiB per job (calculated, not yet tried). Loogle's documented 13 GiB to
  build its index and 7 GiB to run fit neither, so it needs its own container on the workstation.
- **A long-lived process needs rules.** Restart after a set number of checks or when memory passes a limit; one caller at a
  time; if it dies, the check did not happen and is repeated, as in `lean_run.lua` now.
- **Local Experts.** The winner of trial 2 becomes the Mathlib tier (their row 3024-zimc): our vectors, with embedder, dimensions and Mathlib
  revision recorded. Then every forge asks one service, and none keeps its own copy.
- **Asked of the host:** the switches for Loogle and the REPL, and which models stay on the GPU.
  The 8B, the 4B and a small chat model leave about 3.4 GB free on the card, so a prover does not fit beside them.

## 5. How it fits CentiLEAN

CentiLEAN records a search in counts (`openspec/changes/proof-provenance/centilean.md`). Its rules stay; the tools plug in here:

| Part of CentiLEAN | What changes |
|---|---|
| **Refuter**, before a prover is paid | Confirming a candidate is a handful of tactics on one instance: with warm Lean, cheap enough for every gap. New attack kind to try: the hammer on the negation. Only a refutation Lean checked is a hit |
| **Attempts** | The hammer and the tactic list go first and cost 0 tokens. Their failures are counted by tool, **apart from the cap of 20**, so cheap tries cannot lock a lemma. A tool that did not run is not a failed attempt (`SummableLcm` was held back that way) |
| **Effort** | Lean seconds stand beside tokens. Otherwise a tool that costs only Lean time looks free |
| **`pick`** | The closeness of the best search hits could serve as the estimate. It stays fair for any estimate (`fair`), but fair is not good: compare it with recorded outcomes first |
| **Cache** | Results keyed by statement hash and Mathlib revision, so no goal is checked twice |
| **Status** | Search never changes a status. "Nothing found" is not evidence that a lemma is missing or false |

New journal fields: the tool, its version, Lean seconds, the index used, and whether the final proof uses a name that the
search returned. The last one shows whether search helped or merely ran.

## 6. The cloud side of the three-arm experiment

The operator's answer (2026-12-21): Codex and Antigravity are part of the fleet, with much smaller token allowances, and can run in
Tillandsias forges. So:

- Claude runs arms A and C on the whole lemma set. Codex and Antigravity run arm A on the same **five** lemmas, drawn before
  anyone starts. Compare tools on those five only.
- Five lemmas can show a tool that fails or shines, not a ranking.
- The set must be new. Sperner is not: a general Lean 4 proof was published on 2026-12-02 (`plan/sperner.md`).
- Trials 1 to 4 come first, so that every arm gets the same tools.
