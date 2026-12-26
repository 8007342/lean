# Design

Source: Codex's audit of `76a8c92`, 2026-12-26. Line numbers are of that commit.

## 1. Which work is live

- `scripts/centilean.lua:646` (`ranks`) calls every plan that is not refuted "used", also when its goal is proved. `scripts/swarm.lua:127` (`choose`)
  takes work that has no rank. Together they allow work that nobody needs.
- **Live:** start at the unproved roots. A goal is live if it is a root or a part of a viable plan of a live, unproved goal. Everything else is
  held with the reason `not needed`. A direct attempt at a live goal stays allowed while its parts are open: one such attempt won in swarm-1.
- Case to test: `G = (A and B) or C`, `H = A and D`. Close `C`: `A` stays live for `H`, `B` does not. Close `H` too: `A`, `B` and `D` are all held.
- Gates: `choose` (start), the retry loop, `ask` (`swarm.lua:196`, a running reply), and the step search (`:289`), which today stop only when
  their own lemma is solved. A stopped attempt is recorded as `dropped`, never as `failed`: it must not use up the cap of 20 or a budget.
- Two workers must not take the same job by accident: reserve it before the start. A wanted race is a separate role.

## 2. What is recorded

- `lean/journal/swarm-1/plans.jsonl`: one line for each split: plan id, goal id, part ids, time, state. No proof text, no private data.
- `lua scripts/centilean.lua view` must give the same counts with an empty `CENTILEAN_SWARM_TMP`. An attempt without a known plan is counted as an orphan.

## 3. Evidence belongs to a run

- `SWARM_TRY` changes the folders, but `attacks.tsv` is shared (`centilean.lua:34-36`), and an old hit beats a later "survived" at the same slot.
  Keep it under the run's own folder.
- `lean/CentiLean/Core.lean:1238` assumes unique ids. A result may be shared between goals only if the whole proposition is the same (binders,
  instances, imports, toolchain, allowed library), and it is replayed at each use. Never on equal text alone.

## 4. Counting

- `view` counts a goal as proved when all its parts are closed. Show `ready to assemble`, `assembled` and `kernel-checked` apart.
- `lean/CentiColon/README.md` warns that splitting changes counts: the weight of a split goal stays fixed.
- `lean/CentiLean/Core.lean:1463` proves fairness for fixed candidates and estimates. New plans break that assumption: a job's waiting time counts
  across plans, and is recorded.

## 5. How we will know

First replay the journal of swarm-1: how much work would have been held? That bounds the exposure; it is not the saving, because a free worker takes
other work. Then, with the operator's go: matched goals nobody has seen, the same budget, old against new. Measure from the start to an
accepted root, with outline, waiting and assembly, tokens by role, dropped jobs, and an independent check.

## 6. Second-review additions (2026-12-26, Antigravity `centilean-review-v2.md`)

Audit of `0b94bae` uncovered additional runtime and model defects that belong in this change before any new swarm run:

- **Suspect isolation (`centilean.lua:280, 646-659`, `swarm.lua:127`):** When plan `[A, B]` has `A` marked `suspect`, `pick()` skips the goal so `B` has `order[B] = nil`, yet `ranks()` leaves `held[B] = nil` — allowing `swarm.lua` to dispatch `B` at rank `math.huge`, violating `Core.lean`'s `advise_work`. `ranks()` must hold siblings of any suspect (recursively across nested sub-plans).
- **Budget precedence (`Core.lean:1525-1536`, `centilean.lua:121-130, 270`):** `advise` / `adviseCore` return `writePlan` on `needsPlan` before checking `budget <= spent`, contradicting `M.pick()`. Check budget first.
- **`history()` accounting (`swarm.lua:64-71`):** `history()` currently counts every line of `attempts.jsonl` (including `"dropped"`, `"sketched"`, and `"assembler"` failures) toward `w.attempts` and `w.after`. Filter to genuine prover attempts (`failed`/`proved` by prover workers).
- **Concurrency & `publish()` (`swarm.lua:370-395, 513-524`):** Wrap `try_sketch` writes (`*.count`, `subs.txt`, `sketches.txt`, `attacks.tsv`) in `flock`. Remove hardcoded retired branch `work/0889-runs` and old `Claude-Session` trailer from `publish()`; read branch from config/env and emit `Prover-Tool:` / `Prover-Model:` / `Arm:` per `AGENTS.md`.
- **Confirmation tactics & hygiene (`centilean.lua:597`, `swarm.lua:645`, `scripts/swarm.centilean.patch`):** Add `omega`, `grind`, and `aesop` to `confirm_file` (per `centilean-review.md` §3.2); remove the already-applied `scripts/swarm.centilean.patch`; fix `lua scripts/swarm.lua self-test` so it uses a synthetic fixture instead of requiring `sorry` in already-proved `swarm-1` lemmas.
