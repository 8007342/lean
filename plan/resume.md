# Where to pick up (2026-12-23)

Read this first in a new session, then `plan/cloud-and-local.md` and `plan/roadmap.md`.

## State

- **Navier–Stokes ladder:** rungs 1 to 5 are kernel-checked (2026-12-22, one cloud agent). Rung 1 copies Clay's (A) to
  (D) from formal-conjectures as named propositions and proves five tests of their definitions; none of the four is
  proved. That meets "3 of 4 proved" of gate 2 in `openspec/changes/millennium-program/plan.md`, but gate 2's **cost
  measurements** (30 lemmas, roles against one agent) are not done, and no tokens were recorded for these.
  **No person has reviewed** the statements, `Defs/NavierStokes.lean` or `Defs/ClayNavierStokes.lean`.
- **Uniqueness of smooth periodic solutions** (problem 10 of that plan) is proved: `ns-periodic-uniqueness`, one cloud agent.
  No person has reviewed the statement. No tokens were recorded per lemma.
- **Warm Lean and search run as a service** (2026-12-22): `services.ensure {name: lean-search}`, port 7701, two Leans.
  A check of a real proof file takes 0.1 to 2 s, a trivial one 15 to 30 ms (`plan/bottlenecks.md`). Local Experts answer Mathlib
  questions through it (`mathlib` key; from outside the project pass `--root`). The binary runs in the Lean image, whose
  glibc is older than the forge's, so it is static (how to build it: `tools/lemma-finder/README.md`).
- **After every forge restart, check that `lean/.lake` is a link** to the cache. On 2026-12-22 it was missing: Lake cloned the packages
  into the new checkout, and the warm Lean called every proof wrong. The repair is in `tools/lemma-finder/README.md`. The service now
  refuses (`stale-imports`) and recovers once the link is back. Missing again on 2026-12-23. According to macuahuitl-fedora, Tillandsias
  56.12.23.1 makes the link itself; this forge still ran 56.12.22.1. After the update and a restart, check once more, then drop this point.
- **The stop of 2026-12-23** was the host's proxy and vault going down, not Lean or memory (according to macuahuitl-fedora). No work was lost.
  After a restart also run `npm ci` and start both services (`lean-search`, `lean-finder`).
- **New in the forge image of 2026-12-22 16:57:** glibc-static (used), a log tail for failed queue jobs, and removed services are created
  again (both according to macuahuitl-fedora).
- **Checks, in two stages** (approved by the operator 2026-12-22; `plan/bottlenecks.md`): while working and before a merge into `dev`,
  `lua scripts/check_proofs.lua --fast` (3 to 42 s, verdict `replayed`, never "proved"); once per merged batch and before a release, the full check
  (about 190 s, better in the background) and `--cheats`, with and without `--fast`. If the two replays ever disagree, the full check fails: release
  nothing until that is understood.
- **Telemetry:** 306 lines from before 2026-12-22 06:50 UTC are garbled; `scripts/lemma_clock.lua` skips them.
- **Each iteration follows the loop in `plan/bottlenecks.md`.** Before a restart: `lua scripts/writer_clock.lua --save`, or the writers' times are lost.
- **The search has a second layer** (2026-12-23): `services.ensure {name: lean-finder}`, port 7702, on the processor. Start it after a restart, or search goes on
  without it. The host reads services from `dev`, not from work branches. Setup: `tools/lemma-finder/README.md`.
- **Two new theorems** (2026-12-23), kernel-checked, no person has reviewed the statements: `zeta-classical-zero-free` (problem 14 in full) and
  `mertens-third`. All 22 proofs and the cheats pass.
- **The site for mathematicians** (2026-12-23): `/findings/` (what we have beside what others have), `/review/` ("Needs quick human review!", questions
  for each statement, answers through a GitHub issue form), `/graph/` (what rests on what) and a new menu. `plan/prior-art.md` records what exists in Lean
  elsewhere: 19 of the 22 have the same or a stronger result there, and the Lean proof of the Riemann hypothesis of November 2026 implies both
  zero-free regions. An AI agent reviewed the site as a hostile referee, and its points are worked in. **No person has reviewed a statement.** A person
  records a review in `lean/reviews.json`; it counts only while the hashes of the statement and its definitions match.
- **Pictures:** the map and 14 more theorems have theirs, released 2026-12-23 04:26 UTC (`b18bbf7`). `work/4026-artw` is merged.
- **Next bottleneck** (`plan/bottlenecks.md`, blind runs): while proving, the length of the proof; over all, what comes after the proof. Search did not matter on
  textbook theorems. **Next test:** a problem without a textbook proof, where search and outlines may count.
- **Two build-class queue jobs at once failed** on 2026-12-22 because every Lean call asked for 19 GB. The recipe is in `plan/bottlenecks.md`
  (Queue jobs). Directly in the forge, the full check takes about 3 minutes.
- **Erdős 1084, 889, 269 and 835:** all kernel-checked (`lean/check-report.json`, 2026-12-21 16:02 UTC), and the
  cheat suite passes.
- The replays of 269 and 835 were killed because `leanchecker M` also replays every module whose name starts with `M`,
  all at once, each with its own Mathlib. `scripts/check_proofs.lua` now sets `LEAN_NUM_THREADS=1`.
- **Memory:** normal Lean calls from a forge share one container with 16 GiB, so run at most about three at once.
  A `heavy` queue job gets its own container (47 GiB here), and the queue runs one heavy job at a time. Submit
  `scripts/check_proofs.lua` and its `--cheats` run as two heavy jobs. macuahuitl-fedora is routing a fix for the
  shared cap.
- **If a heavy job says `runtime_busy`** (it asks for 47.9 GB, more than is free while models are loaded): submit the
  check as class `build` with `CHECK_PARALLEL=2`. All 10 problems passed that way on 2026-12-22.
  Unloading models frees graphics memory, not RAM: Lean itself holds the RAM (about 26 GB during a check).
- Who proved what: the cloud planner (Claude Sonnet) proved 15 of the 17 swarm lemmas, plus `SummableLcm`, put in
  by hand; Lean's tactics proved `EvenDerangement4`; local models proved none (`lean/journal/swarm-1/README.md`).

## Next, in order

0. **Read `plan/bottlenecks.md`.** Problems 5, 7, 8, 9, 11 and 12 of that plan are proved, 13 for the right half of the strip, 14 in a
   weak form (ninth power of the logarithm), and Mertens' second theorem. Next: (a) copy `tools/agents/lean-prover.md` to
   `.claude/agents/`, restart, and measure what it costs before it works; (b) two agents with two lemmas each against the numbers there;
   (c) the same outline style with local models; (d) problem 14 in full, with the first power of the logarithm.
1. **Mathlib search: done, the 4B stays.** Neither the 8B index nor a small reranker beat it (`plan/mathlib-access.md`, result of
   trial 2). Local Experts now answer Mathlib questions with it.
2. **Proof pages** (`plan/proofreading-ux.md`): released 2026-12-21. Still to try: Firefox, Safari, a screen reader, print.
   Optional ideas are in its section 12. `refs.json` can still gain `where` (theorem or page) for papers.
   **Pictures** (`plan/art-brief.md`): one computer of the fleet drew exact layouts for six scenes (`work/3031-blko`, reviewed, to be merged).
   another makes drafts of three. The finals are made on the workstation once the 8B index is done: Qwen-Image-Edit-2511 in
   the studio with macron.dev's `art/workflows/qwen-edit-layout.json` (picture 1 the characters, picture 2 the layout).
   a third reviews candidates. The operator chooses.
3. **Mathlib access trials** (`plan/mathlib-access.md`): warm Lean passed (client still to be built);
   the 8B index and a small reranker did not help; next LeanHammer, Loogle, then the swarm with them. memo cannot check proofs until its Tillandsias is updated.
4. Then the three-arm experiment of `plan/cloud-and-local.md` on fresh lemmas (not `mathlib-sperner`, which has a public proof;
   a new set is still to be chosen). CentiLEAN (`scripts/centilean.lua`) steers the swarm. The claims lister and
   the outline importer are built (`scripts/claims.lua`).

The operator wants frequent commits and pushes to work branches. Only `main` deploys, at milestones, after the gates.
Pictures come last.

**Branches:** `work/0889-runs` is finished: all of it is in `dev` and `main`. The mirror refuses further pushes to it,
because the redesign moved `web/` files to `site/`. Start new work on a new `work/` branch from `dev`.
