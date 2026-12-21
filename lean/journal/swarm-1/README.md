# A small swarm of local models on 17 open lemmas

Registered on 2026-12-20 before the first attempt. Goal set by the operator: as many of the 17 lemmas as possible
in 24 hours, by about 18:00 UTC on 2026-12-21, with local models first and cloud models only afterwards.

## How it works

- **Lean's own tactics** go first. They cost no tokens.
- **Quick models** try every lemma with short answers.
- **A thinking model** prefers lemmas the others have failed on. It sees the last rejected proof and Lean's error.
- When Lean accepts a proof, all other workers drop that lemma at once, even in the middle of an answer.
- Every worker can ask the Mathlib lemma finder. `fleet.json` lists the workers; changes to it are commits.

A lemma counts as proved only if Lean accepts the trusted statement with the three standard axioms. The harness
writes the proof into the file, never the model, so a wrong answer costs time and nothing else. The two problems
change status only after the full check with a kernel replay.

## What changes in the comparison (`local-models-1`)

Its rule said that the best model takes these lemmas, with one attempt each if it solved fewer than five of ten.
The operator has replaced that rule: the local swarm goes first. This was decided after seeing Goedel V2-8B's
result (1 of 10) and eight attempts by Ternary-Bonsai (2 proved). Goedel V3 and the two Qwen models are postponed,
not dropped, so the comparison cannot name a best model yet.

## What it can and cannot show

The workers differ in model, size, answer length and number of tries, and they share one computer. The result says
what this fleet did, not which model is best, and not that a swarm beats one model. That needs its own test.

## Changed after trials on solved lemmas, before the first attempt on an open one

On 2026-12-20, from three short trials on lemmas of Erdős 889 that were already proved. No trial proved one.

- **Models take turns on the graphics card.** Kimina 8B and BFS-Prover 7B come first, then Ternary-Bonsai 27B alone
  on what is left. Two Bonsai models at once ran at about a third of the speed.
- **Bonsai 8B was taken out.** All ten of its replies in the trial were cut off; the one we read repeated a line.
- **Bonsai 27B's thinking is capped**, so that it has room to answer.
- **Each prover gets the request it was trained on** (`scripts/prompts.lua`).
- **When Lean itself cannot start, the try is repeated** and nothing is counted. In the first trial such a failure
  was counted as a rejected proof.
- **A check that did not happen is not a rejection.** When Lean runs out of time, the check is repeated, and a small
  proof that always works tells whether the computer or the proof is to blame. Only then is the proof called too slow.
- **Controls:** Kimina 8B proved one of three solved lemmas of Erdős 889 (`Split`) in a trial, and the step worker with
  BFS-Prover 7B proved an easy theorem made for the purpose. It had proved none of the three solved lemmas.

## Where help came from

- `EvenDerangement4` was proved by the tactic list, without a model. The line that did it, `revert ρ` and then
  `decide +kernel`, is in the list because the cloud planner had noted that this lemma can be decided by the kernel.
- Every lemma file holds a short paper proof and Mathlib names written by the cloud planner, and every worker sees them.

## Splitting a lemma into smaller ones (added 2026-12-20, 20:45 UTC)

A model may hand in an outline whose hard steps are `sorry`, at most six. Lean checks the rest, `extract_goal` states
each gap, and each gap becomes a lemma that any worker can take, before the larger lemmas. Lean then checks that the
outline closes the original goal with those lemmas. When all of them are proved, the pieces are put together and Lean
checks the whole proof again; only that is published. A gap may be split once more, not further. At most three
outlines per lemma.

Trial on a theorem made for the purpose: an outline with two gaps, both closed by Lean's own tactics, then put together
and accepted by Lean.
- From 21:10 UTC an outline is refused when one of its gaps is the whole lemma again. The first two accepted outlines
  (`SummableLcm`, `ExactCover`) were of that kind, a single `sorry`, and were withdrawn before anyone worked on them.

## Cloud planners write outlines (from 2026-12-20, about 22:05 UTC)

After 100 minutes and 83 attempts, the local workers had proved 1 of 17 lemmas (by Lean's tactics). From here a cloud
agent (Claude Sonnet) writes, for each open lemma, an outline whose hard steps are `sorry`. The `cloud-outlines`
worker hands these in, and they go through the same path as a model's outline: Lean checks them, each gap becomes a
lemma, and the gaps are for the local workers. The cloud agents are told not to prove the lemmas themselves. A lemma
proved this way is credited to both, and the journal keeps which outline it came from.

### Correction: `Enum` was proved by a cloud agent, not by the local swarm

Commit `052cde9` says "Local swarm proves Erdos269Infinite/Enum ... Found by cloud planner, outline only on our own
hardware". That is wrong. The cloud planner handed in a complete proof with no gaps, and no local model took part; only
Lean ran here. Its line in `attempts.jsonl` names the worker `cloud-outlines`. From now on a planner's answer without
gaps is recorded and committed as a cloud agent's complete proof. The planners may hand in complete proofs when a lemma
is easy for them; outlines with gaps remain the main task.
- 22:25 UTC: `PartialLcm` and `FactorizationLcm` were first refused because Lean saw `sorry` in a lemma they import,
  through a compiled file made before that lemma was proved. Each proved lemma is now built as soon as it is published,
  and the two answers are handed in again, unchanged, as a second try.
- 22:30 UTC: a lemma that imports another proof file now waits until that file is proved and compiled again. The
  planner's first answers for `FactorizationLcm`, `TailLcmOne`, `SummableLcm` and `GoodPrime` were refused for that
  reason alone; they are handed in again, unchanged, once the runner with this rule is running.

## CentiLEAN steers the swarm (from 2026-12-20, about 23:05 UTC)

`scripts/centilean.lua` is the first small version of the design in
`openspec/changes/proof-provenance/centilean.md`, ported from `lean/CentiLean/Core.lean`. From now on:
- A goal is an OR over plans (accepted outlines), and a plan is an AND over its gaps. A closed lemma is counted once,
  whoever reuses it.
- Workers take lemmas in CentiLEAN's `pick` order, the least (open lemmas in its plan + failed attempts). The
  estimate is cheap and says nothing about difficulty; the fairness bound of `Core.lean` holds for it.
- Before an outline's gaps become lemmas, a refuter tries small values on each gap and asks Lean to prove the
  negation. A gap Lean refutes ends its plan, not the goal, and the goal goes back to "write a plan". A candidate Lean
  does not confirm makes the gap suspect, and a suspect is settled first.
- Tested offline (40 checks, including the section 9 replay rows) and on 7 planted lemmas: all 5 false ones were
  refuted and neither true one was flagged. On the lemmas open at 23:00 it could search none: they are over sets of
  primes or real numbers, which a small-value search cannot reach.
- 23:50 UTC: `SummableLcm` was refused four times because `TailLcmTwo`, which it imports, had been compiled before
  `FactorizationLcm` (imported by `TailLcmTwo`) was proved; the waiting rule looked only one import deep. After each
  proof the swarm now rebuilds every module of that problem. The planner's unchanged answer was handed in a fifth time.
- 00:30 UTC (21 December): `SummableLcm` was proved by the cloud planner's unchanged first answer, put in by the
  coordinator by hand. CentiLEAN held the lemma back from the workers once it had passed its cap of 20 failed attempts,
  most of them refusals caused by the stale build; so it was checked by hand the same way the swarm does it: the
  statement is identical, Lean compiles it, and it uses only `propext`, `Classical.choice` and `Quot.sound`. This is the
  last open lemma of Erdős 269 and 835. Not counted in `attempts.jsonl`.

## The full check (21 December, 00:35 UTC)

`scripts/check_proofs.lua` passed the statement and axiom checks for Erdős 269 and 835: the trusted statements match
the lock, and both proofs use only `propext`, `Classical.choice` and `Quot.sound`. The kernel replay was "unfinished"
for both. The host's kernel log shows `leanchecker` killed at the 16 GiB memory cap of every Lean container. Replayed
one module at a time, every lemma module passes: 11 of 12 for 835 and 13 of 14 for 269, 4 to 46 s each. Only the two
top-level files, which tie the lemmas together, need more memory than the cap. A larger cap for heavy Lean jobs is on
its way to the host. Neither problem is marked proved until the full replay passes.
