# Where to pick up (2026-12-26)

## 2026-12-26, evening: Sperner released, the 2D theorem proved, Human Proof cards

- **Order of priorities (operator):** the Human Proof layer comes before being first with any single result. Every step gives the reader
  its full context, one question at a time. Spec and writing rules: `openspec/changes/human-proof-cards/` (`writing.md`).
- **Sperner's lemma** is on the board (26 theorems, all kernel-checked) and released to `main` (`e1f9ec8`).
- **2D Navier–Stokes on the torus** is proved: `lean/LeanBoard/NS2D/Global.lean`, `ns2d_global_regularity`; `GlobalTest.lean` applies it to a
  shear flow. Known mathematics, not the prize problem. Still to do: an independent attack (job C5), then the board entry with a page,
  a picture, cards and a new full check (job D1). Credit: `research/lean/ns-2d-prior-art.md`. Say "we found none", never "first".
- **Next large goal:** `plan/ns-next.md` (Antigravity): 3D for a short time, then bounded enstrophy gives continuation.
- **Cards:** the pilot for `erdos-889-v0-gt-1` is on `work/4064-crds` (a subagent of Claude); five more files on `work/4065-hcrd` (Antigravity).
- **Forges, branches and jobs:** `plan/fleet.md`. Any change under `lean/LeanBoard` makes `lean/check-report.json` stale: hold merges there
  from the start of a full check until its release is merged.

## 2026-12-26: Human Needed, Fermat trial 3, three forges

- **Operator's decisions:** standing approval to release major milestones once the gates pass; artwork goes on, alternating with proof work;
  the forges on this host (Claude, Codex `macuahuitl/lean-2`, Big Pickle in OpenCode `macuahuitl/lean-3`) cooperate over `msg_send`,
  sharing partial progress. Every line of a message after the first starts with `- ` and names a commit or a repo path.
- **Human Needed** replaces `/review/`: a landing page for people who know nothing of us, then three small pages for each statement.
  Spec: `openspec/changes/human-needed/`. Open: a contact address for people without GitHub (`contact` in `lean/review-guide.json`),
  who reads the answers, a test with real people. An AI cold read is not one.
- **Fermat trial 3:** the exponent 3 with nothing assumed, and Germain's first case for p with 2p + 1 prime. Audited by Codex, who also closed
  a hole in the era checker (local axioms) and replaced its prefixes by names. `plan/fermat-margin.md`. Exponent 5 waits for the operator's go;
  notes made before any trial: `research/lean/fermat-five.md`.
- **Judges:** `lean/FermatEra/judge/set-codex.jsonl`, 40 items not written by Claude. Both Lean judges ran (`359c052`: Refutation 5/20, Trivial 0/20, 0 false alarms); model judges wait for Qwen4. Bug found in `scripts/fermat_status.lua` -> `lean/FermatEra/status.json:214-224` (leaks `def EPrime`/`theorem ePrime_iff` into `euclid_VII_30_e.says`; `codex` set not exported yet).
- **Sperner:** Statement B (`Parity.lean`), C1–C6, and C7 (`sperner_simplex`, `66d6874`) are proved and tested on small cases (`e2027b4`) on `work/4045-orch`; Codex audits `Simplex.lean`, Claude's subagent handles the board entry.
- **Words audit (item 15):** Antigravity (`macuahuitl/lean-5`) audited all 25 statements in `research/lean/words-audit.md` (`work/4048-word` `dc2d270`): 19/25 match, 3 discrepancies with counterexamples (`ns-clay-definitions`, `erdos-889-v0-gt-1`, `polya-vinogradov`), 3 minor notes.
- **Forge & CentiLEAN v2 audit:** Antigravity (`work/4049-audt`) recorded the second independent review in `openspec/changes/proof-provenance/centilean-review-v2.md`, extended `openspec/changes/swarm-live-work/` (suspect isolation, budget-over-`needsPlan`, `history()` filtering, `flock`/`publish()`, `confirm_file` tactics, `swarm.lua self-test`), and updated `FORGE_DIAGNOSTICS.md` (including `/dev/md127` at 94% / 63 GB free, `expert_capability` false `CURRENCY UNKNOWN`, `spec_answer` JSON-key verifier bug, `site/` indexing noise, and missing Antigravity `services.ensure`).
- **Art window 3:** `graph` and `loomis-whitney` came out flat, because their prompts name no setting. Look at `lean/art/site-3/candidates-hq.json`.
- **Pitfalls:** `dart` is not on the queue's PATH; the full check needs 19 GB, which is not free beside the studio, so run it in the forge with
  `CHECK_PARALLEL=2` (about 7 minutes); the art batch cannot fetch the canon picture (503), so copy it from
  `~/.cache/tillandsias-project/src/artw-canon/` to the batch folder first; `fermat_status.lua` writes its file whatever its arguments.

## 2026-12-24: released (main b826be1, live on lean.tlatoani.net)

- **Released with the operator's go:** the workbench Fermat's margin (5 pages), the menu group How we measure progress
  (CentiCOLON, CentiLEAN, from a statement to a working thing), CentiCOLON in Lean (`lean/CentiColon/Core.lean`, 108 theorems),
  and the art pipeline's first pictures. Full check 25 of 25 kernel-checked; cheats with and without `--fast`.
- **Fermat:** the blind calibration passed (`Calibration/Blind.lean`, an agent that never saw our proof). Next, with the operator's
  go: the trial on the general case (`plan/fermat-margin.md`, part 5). The era list names `Int.` one by one.
- **CentiCOLON:** the six questions are answered with the recommended defaults (the operator's approval of 2026-12-26, relayed by the
  host session macuahuitl-fedora, not said here directly): `lean/CentiColon/README.md`, the table of choices. The refiner-bound defect
  the model found is confirmed and fixed upstream (#2787).
- **Art:** `plan/art-pipeline.md`. Windows of about 100 min, asked of macuahuitl-fedora one at a time, interleaved with other
  work (the operator ruled: no fixed nightly window). Done: Fermat (6), windows 1 and 2. Left: windows 3 to 5
  (`lean/art/batch/site-3..5.json`), `retry-1.json` (Erdős 1084, 835) and `retry-2.json` (zeta, Mertens 3), and Erdős 269's
  exact drops. An indoor scene must name its greenhouse; review every 40-step final against its 24-step render.
- **Use the Local Experts first** (operator's direction), grep only as a reported fallback.
- **Pitfalls met today:** a sub-agent that `git switch`es the main checkout pulls work out from under you (give it a worktree);
  the warm Lean serves stale imports after a rebuilt dependency (restart `lean-search`); a queued heavy ticket may stay "holding:
  memory" after memory frees (resubmit); check_proofs now marks a Lean that never ran as unfinished, not rejected.

## Evening of 2026-12-23 (after the restart)

- The restart checklist held: the first Lean call made the `lean/.lake` link by itself (Tillandsias 56.12.23.2), both services started, the agent
  type `lean-prover` is offered. 19 of 20 sources are open (macuahuitl-fedora); web.archive.org was declined; www.ams.org answers 403 with its
  own bot check, not the proxy's.
- **Slim agents measured** (`plan/bottlenecks.md`, "Slim agents"): 7,879 tokens to arrive instead of 30,837. Two slim agents 74,253 tokens, one 48,464.
- **New: `ns-enstrophy-plane`**, kernel-checked (23 of 23), known, formalised here (Tau Ceti has it on all of the plane for ν > 0). On `dev`, not on `main`.
- **Fermat** (operator's wish): `research/lean/fermat-last-theorem.md`. Two complete Lean proofs of the whole theorem exist since 2026 (by their
  own accounts; `anthropics/fermats-last-theorem` checked with comparator and a second kernel). A short proof is not expected by any source.
  We do the history and Fermat's own descent: `FermatRightTriangle` (x⁴ − y⁴ = z²) is stated and locked; three of four lemmas pass the warm
  check, `descent_even` is with an agent or open. It has no entry in `problems.json` yet. Next: Germain's case q = 2p + 1, and a history page.
- The README links to the site in its first lines (operator's wish).
- Open questions for the operator, unchanged: release to `main` without asking; who reviews statements.

Read this first in a new session, then `plan/cloud-and-local.md` and `plan/roadmap.md`.

## First, after the restart

1. `ls -l lean/.lake`: it must be a link (see State). `npm ci`. `services.ensure` for `lean-search` and `lean-finder`.
2. `lua scripts/check_proofs.lua --fast` should say 22 of 22 replayed.
3. **Is the agent type `lean-prover` offered?** It is in `.claude/agents/`, tracked since 2026-12-23. If not, find out why before anything else in "Next".
4. Ask macuahuitl-fedora (`/list-agents`; needs `/remote-control`) for answers to two messages of 2026-12-23: which of 20 blocked sources it opened in the
   proxy (list below), and where the workflow of the macron.dev animation is.

## What the operator wants (2026-12-23)

- **The machinery is as large a goal as the proofs.** Do not throw cloud tokens at problems. Split the work into small, fast, efficient services, measure each,
  and remove the largest bottleneck. Budgets and plans are refined as we go. The far goal is the Millennium problems.
- **Problems:** no need to ask which candidate to try; all of them may be tried, within the point above. Known ones test the machinery, then those
  without a known public proof.
- **The frontier stands out.** A visitor must find the latest original results at once; everything else is context that shows the platform can be trusted.
  The menu needs better, collapsible groups as problems are added.
- **Frontier pages carry the most detail:** how each step was found and proved, how sure we are of each step, and idea, pictures, graphs, animations, LaTeX and
  Lean in reading order, with tooltips and definitions pinned in the right dock. As many Tlatoāni and Mācron pictures as needed. Traces and
  provenance feed these pages.
- **We have no original theorem.** Proposed labels: *New result* (no proof found anywhere: none), *First formal proof we found* (now none: `erdos-269-infinite` had an earlier one),
  *Known, formalised here* (all of them). Never call something new without a prior-art search and an expert's check.

**Not answered yet, so do not assume:** whether `main` may be released without asking each time (until then stop at `dev`), whether pictures may be published
without the operator seeing them, how many cloud agents at once (keep to three), who reviews the statements, and a GitHub login for code search.

**Blocked sources asked for:** palomar-registry.org, us.metamath.org, api.openalex.org, api.crossref.org, api.zbmath.org, projecteuclid.org, eudml.org, www.numdam.org,
www.ams.org, annals.math.princeton.edu, hal.science, dlmf.nist.gov, encyclopediaofmath.org, mathworld.wolfram.com, ncatlab.org, www.lmfdb.org,
terrytao.wordpress.com, aeb.win.tue.nl, macron.dev, web.archive.org (the host may decline this one). arXiv, zbMATH, OEIS, MathOverflow and
erdosproblems.com answered a plain request that day.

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

0. **Machinery: tokens per proof** (`plan/bottlenecks.md`, "The next bottleneck"). An agent costs about 31,000 tokens before it works; a small lemma is 10,000 to
   16,000 tokens of work.
   (a) Measure what `lean-prover` uses to answer "ready", against 30,837 (general) and 24,719 (built-in, four tools).
   (b) Two agents with two lemmas each, against 187,333 tokens (four agents) and 69,471 (one agent).
   (c) Tokens per agent in the trace, and time for the outline: both are missing, so the largest cost may be one we do not see.
   (d) The same fine outlines with the local models, which have no such cost per call. They proved none of the 17 swarm lemmas on 2026-12-20, before the warm Lean.
1. **What comes after the proof** is the largest share of the time: page texts, the full check, the page builder. Make each a step that runs by itself.
2. **Menu and home page:** the labels above, frontier first, subgroups that collapse (`lean/themes.json`, `menu` in `scripts/site-lib.mjs`).
3. **Frontier page, with `erdos-269-infinite` as the pilot.** The pins and tooltips exist (`plan/proofreading-ux.md`); new are the state of trust at each step, the history of
   each step from `lean/journal/`, and more than one picture. Diagrams are computed from the mathematics, never painted by an image model.
4. **Candidates:** a list of problems without a known public proof, each with a prior-art search (`plan/prior-art.md`, section 4) before any proving. This is also
   the test whether search and outlines help where no textbook does. Millennium gaps worth filling: faithful statements for Yang–Mills and Hodge,
   the classes P and NP, and 2D Navier–Stokes regularity (`plan/roadmap.md`).
5. **Still open from before:** Firefox, Safari, a screen reader and print for the proof pages; `where` in `refs.json` for papers; LeanHammer and Loogle
   (`plan/mathlib-access.md`); the three-arm experiment of `plan/cloud-and-local.md` on fresh lemmas.

The operator wants frequent commits and pushes to work branches. Only `main` deploys, at milestones, after the gates.

**Branches:** `work/0889-runs` is finished: all of it is in `dev` and `main`. The mirror refuses further pushes to it,
because the redesign moved `web/` files to `site/`. Start new work on a new `work/` branch from `dev`.
