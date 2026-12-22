# Where to pick up (2026-12-22)

Read this first in a new session, then `plan/cloud-and-local.md` and `plan/roadmap.md`.

## State

- **Navier–Stokes ladder:** rungs 1 to 5 are kernel-checked (2026-12-22, one cloud agent). Rung 1 copies Clay's (A) to
  (D) from formal-conjectures as named propositions and proves five tests of their definitions; none of the four is
  proved. That meets "3 of 4 proved" of gate 2 in `openspec/changes/millennium-program/plan.md`, but gate 2's **cost
  measurements** (30 lemmas, roles against one agent) are not done, and no tokens were recorded for these.
  **No person has reviewed** the statements, `Defs/NavierStokes.lean` or `Defs/ClayNavierStokes.lean`.
- **Warm Lean and search, first thing after the restart of 2026-12-22:** the host now has the fix (#2736), so
  1. Call `services.ensure {name: lean-search}`. Nothing else may use port 7701. If it says `runtime_busy`, ask macuahuitl-fedora.
  2. Check `health`, one `check` and one `search` (`tools/lemma-finder/PROTOCOL.md`), and note the time until the port answers.
  3. Run `tillandsias-plan --version`, then `tillandsias-plan experts-retrieve "<a lemma question>"`: the answer should have a
     `mathlib` key (#2733). Before the restart it had none.
  4. Report all of it to macuahuitl-fedora and yoga-silverblue.
  If the service still fails, run `lemma-finder serve --port 7701 --leans 1` in the forge. Do not wrap it in `lake env`.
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

0. **Uniqueness of smooth periodic solutions** (problem 10 of that plan) has started on `work/4012-uniq`: stated, split into 9
   lemmas, the assembly and `Gronwall` proved, 8 lemmas open. It is not in `dev`, and not in `lean/problems.json`. Next: prove them,
   record tokens and Lean time per lemma, and use that for gate 2's measurements.
1. **Mathlib search with the 8B embedder.** `LEMMA_MODEL=8b lemma-finder build` runs as a queue job (started 16:31 UTC,
   about 2.8 hours; it resumes where it stopped). When `lemma-index-8b/meta` exists: run `lemma-finder eval dev` with
   `LEMMA_MODEL=8b`, choose the floor from it, then run `eval held` once, and compare with the 4B (26/27 and 11/13 in the
   top 10). Tell macuahuitl-fedora when the 8B can be unloaded; the Mathlib tier of Local Experts (their row 3024-zimc)
   can take the vectors. Until that tier exists, `experts_retrieve` answers Mathlib questions with project files.
2. **Proof pages** (`plan/proofreading-ux.md`): released 2026-12-21. Still to try: Firefox, Safari, a screen reader, print.
   Optional ideas are in its section 12. `refs.json` can still gain `where` (theorem or page) for papers.
   **Pictures** (`plan/art-brief.md`): yoga-silverblue drew exact layouts for six scenes (`work/3031-blko`, reviewed, to be merged).
   lenovinha-silverblue makes drafts of three. The finals are made on macuahuitl once the 8B index is done: Qwen-Image-Edit-2511 in
   the studio with macron.dev's `art/workflows/qwen-edit-layout.json` (picture 1 the characters, picture 2 the layout).
   yolanda-windows reviews candidates. The operator chooses.
3. **Mathlib access trials** (`plan/mathlib-access.md`): warm Lean passed (client still to be built);
   then reranker, LeanHammer, Loogle, then the swarm with them. memo cannot check proofs until its Tillandsias is updated.
4. Then the three-arm experiment of `plan/cloud-and-local.md` on fresh lemmas (not `mathlib-sperner`, which has a public proof;
   a new set is still to be chosen). CentiLEAN (`scripts/centilean.lua`) steers the swarm. The claims lister and
   the outline importer are built (`scripts/claims.lua`).

The operator wants frequent commits and pushes to work branches. Only `main` deploys, at milestones, after the gates.
Pictures come last.

**Branches:** `work/0889-runs` is finished: all of it is in `dev` and `main`. The mirror refuses further pushes to it,
because the redesign moved `web/` files to `site/`. Start new work on a new `work/` branch from `dev`.
