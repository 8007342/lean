# Can models on one computer prove these lemmas?

Registered on 2026-12-20, before any model in the list was tried. Every model is reported, whether it
does well or not.

## The task

Ten lemmas that cloud agents have already proved: the five of Erdős 1084 (commit `26d9b95`) and the five
of Erdős 889 (commit `50481b1`). Each model gets the file exactly as it stood then: the statement, the
planner's short paper proof and the Mathlib names it suggested, ending in `sorry`.

## The rules

- **An attempt** is up to 3 tries. After a failed try, the model sees Lean's error.
- **Four independent attempts** per lemma. We report how many lemmas are solved within 1, 2 and 4
  attempts (pass@1, pass@2, pass@4), and the time and tokens of each attempt.
- **Solved** means that Lean accepts the file with the three standard axioms. The harness writes only the
  proof, so a model cannot change the statement.
- **Local Experts are on:** the Mathlib lemma finder suggests lemmas before the first try and after most
  errors. It must have passed its own test first. The best model also runs once with it off.
- At most 16,000 tokens a reply, temperature 0.6, and at most 3 hours a model. Attempts that did not run
  because time was up are reported as not run.
- In this part, one model at a time, with nothing else on the GPU except the embedder.

**Added before any model was tried, at the operator's request: both provers together.** Goedel V2-8B and
Goedel V3 also run at the same time, each on all ten lemmas under the same rules, with whatever does not
fit on the GPU running on the CPU.

- **Throughput** is the number of different lemmas solved per hour of wall time, from the start until both
  have finished.
- It is compared with each model alone, and with the two run one after the other.
- We also report how much each model slows down, and how much of it ran on the GPU.

## The models

| Model | Size | Kind |
|---|---|---|
| Ternary-Bonsai 27B | 8.2 GB | general |
| Qwen3.6-35B-A3B | 22.1 GB | general |
| Qwen4-35B-A3B | 34.6 GB, partly on the CPU | general |
| Goedel-Prover-V2-8B Q4_K_M | 5.0 GB | trained for Lean |
| Goedel-Prover-V3 Q4_K_M | 16.8 GB | trained for Lean |

## Changed after the first four attempts, which were voided

On 2026-12-20, before any counted attempt (reasons in `void/README.md`):

- The Goedel models get the request they were trained on; the others get short instructions. All see the same
  file and the same lemma suggestions.
- An answer may be bare tactics or a whole Lean file. From a file, the harness takes the proof of our theorem and
  any helper lemmas before it. The statement never comes from the model.
- The limit for a reply went from 8,000 to 16,000 tokens, for every model.
- Nothing is recorded when the inference service fails to answer.

## What it can and cannot show

- The lemmas are short and were planned by a stronger cloud model. This tests proving, not planning.
- The cloud agents used for comparison each had up to 12 compile attempts, or had planned the proof
  themselves. The comparison is of cost and time on the same lemmas, not of equal conditions.
- The general models and Goedel-Prover-V3 may expect other prompts or tools than this harness gives them,
  so a poor result says something about the pair, not only about the model.
- Ten lemmas are few: one lemma is ten points.
- In the run with both provers they do not talk to each other yet. It measures shared hardware, not
  cooperation.

## Decided in advance

The best model takes the 17 open lemmas of Erdős 269 and 835. If it solves fewer than half of these ten
within 4 attempts, those lemmas go to cloud agents after a single local attempt each.

## Notes after Ternary-Bonsai's run

- 18 of 40 attempts ran in its 3 hours, and 2 of 10 lemmas were proved. In 14 of the 18, the token count is exactly
  that of three replies cut off at 16,000 tokens, so no proof was handed in. Its score is mostly about that limit.
- Both runs used a harness that counted a check as a rejected proof when Lean failed to start or ran out of time.
  This was found later, in trials and on another host, and fixed at 19:50 and 20:17 UTC on 2026-12-20. We cannot tell
  whether it happened in these runs, because the errors were not kept; the last saved conversation of each model
  shows no failed start.
- From now on Kimina and Pythagoras get the requests they were trained on. Goedel's request has not changed.
