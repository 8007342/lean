# Where to pick up (2026-12-21, about 16:15 UTC)

Read this first in a new session, then `plan/cloud-and-local.md` and `plan/roadmap.md`.

## State

- **Erdős 1084, 889, 269 and 835:** all kernel-checked (`lean/check-report.json`, 2026-12-21 16:02 UTC), and the
  cheat suite passes.
- The replays of 269 and 835 were killed because `leanchecker M` also replays every module whose name starts with `M`,
  all at once, each with its own Mathlib. `scripts/check_proofs.lua` now sets `LEAN_NUM_THREADS=1`.
- **Memory:** normal Lean calls from a forge share one container with 16 GiB, so run at most about three at once.
  A `heavy` queue job gets its own container (47 GiB here), and the queue runs one heavy job at a time. Submit
  `scripts/check_proofs.lua` and its `--cheats` run as two heavy jobs. macuahuitl-fedora is routing a fix for the
  shared cap.
- Who proved what: the cloud planner (Claude Sonnet) proved 15 of the 17 swarm lemmas, plus `SummableLcm`, put in
  by hand; Lean's tactics proved `EvenDerangement4`; local models proved none (`lean/journal/swarm-1/README.md`).

## Next, in order

1. Local Experts: a fixed embedding endpoint and a new index come with the relaunch. A Mathlib tier is filed with
   macuahuitl. Until then: `TILLANDSIAS_EMBED_ENDPOINT=http://inference:13305/api/v1 tillandsias-plan experts-retrieve "<q>"`.
2. Then the three-arm experiment of `plan/cloud-and-local.md` on fresh lemmas (next problems: `mathlib-sperner`,
   then the Navier-Stokes ladder). CentiLEAN (`scripts/centilean.lua`) steers the swarm. Build the claims lister
   and the outline importer first.

The operator wants frequent commits and pushes to work branches. Only `main` deploys, at milestones, after the gates.
Pictures come last.

**Branches:** `work/0889-runs` is finished: all of it is in `dev` and `main`. The mirror refuses further pushes to it,
because the redesign moved `web/` files to `site/`. Start new work on a new `work/` branch from `dev`.
