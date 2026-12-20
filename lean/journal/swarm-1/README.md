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
