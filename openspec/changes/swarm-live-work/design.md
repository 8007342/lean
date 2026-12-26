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
