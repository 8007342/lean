# Where to pick up (2026-12-20, 10:30 UTC)

Read this first in a new session, then `roadmap.md`. Delete lines as they are done.

## Running or waiting
1. **Mathlib lemma finder** (`tools/lemma-finder`, not committed yet): its index is being built by queued
   jobs and resumes by itself. Then it takes its own test (`lemma-finder eval`). Commit the source.
2. **Local-model comparison** (registered in `lean/journal/local-models-1/`): start it only when the finder has
   passed its test. It costs no cloud tokens. Submit it to the host queue, in bundles of 25 minutes, until
   `report` shows 40 attempts for each model or its three hours are used:
   `lua scripts/local_compare.lua run 25`, then `lua scripts/local_compare.lua report`.
3. **Both Goedel provers together:** message macuahuitl-fedora "start" first. It unloads Qwen4-35B, loads both
   provers with fixed GPU layers and sends the loaded set. Send "end" afterwards.
4. **CentiLEAN revision** after its review: a Fable agent is editing `lean/CentiLean/Core.lean` and
   `centilean.md` in the main checkout. Recompile, read the new theorems, commit, then update the site page.

## Open lemmas, local models first
- Erdős 269, eleven: Enum, PartialLcm, FactorizationLcm, TailLcmOne, SummableLcm, IrrationalCriterion, SumInvSq,
  LacunarySummable, SmoothCount, SmallProduct, GoodPrime.
- Erdős 835, six: ExactCover, Divisibility, ExchangePerm, Relabel, EvenDerangement4, EvenDerangement6.
- Attack each with the numeric search before paying a cloud prover (`centilean-review.md`).

## Branches
- `work/0889-runs`: proofs and runs (main checkout). `work/3001-site`: the website (`worktrees/site`).
- Releases: merge into `dev`, then `main`. Every push to `main` deploys; a few a day at most.

## Waiting on others
- macuahuitl-fedora: `experts_retrieve`, the Lean MCP start, `bwrap`, re-indexing and the NPU for Local Experts.
  It will message before any relaunch. Everything in `~/.cache/tillandsias-project` survives one.
- The operator: whether "a new Lean proof from the paper, without seeing the existing Lean" counts as the
  second Navier-Stokes proof; a human proof-read of the statements; the illustrated proofs (`proof-shows`).
