# Roadmap

**Aim (operator, 2026-12-20):** support the whole set of Millennium problems, including those
already claimed or proved, by extending, checking and explaining them. Show that many small
cooperating agents on modest hardware, helped by Local Experts, can do this faster, and share the
framework. Status and sources: `research/lean/millennium-formalisation-status.md`.

Small problems come first. They test the framework, and every result must pass the same check.

## Where we can help, problem by problem
Candidates drawn from the research file. Check each is still needed before starting.

| Problem | A useful first contribution |
|---|---|
| Navier-Stokes | The 12-step ladder of known theorems; 2D global regularity is the large goal |
| Yang-Mills | A faithful Lean statement: none was found |
| Hodge | A faithful Lean statement: the published one is trivially true |
| P vs NP | The classes P and NP, which were not found in Mathlib |
| Riemann | Help people understand the machine-checked proof: explain and simplify parts of it |
| Birch and Swinnerton-Dyer | Wait for review of the December claim, then rebuild and check it |
| Poincaré | Rebuild the existing Lean proof and check it independently |

## Next
1. **Small cooperating agents.** Roles, hand-offs and telemetry: `lean-local-experts-runtime`,
   design section 15. Start with a planner and provers on one problem from item 2.
2. **Port the first five statements** from google-deepmind/formal-conjectures
   (Apache-2.0) into `lean/LeanBoard/Statements/` (one file each, upstream reference and licence in
   the docstring), and set each `decl` and `module` in `lean/problems.json`:
   - Erdős 1084 `erdos_1084.variants.easy_upper_d2` (f₂(n) < 3n, "easy to check")
   - Erdős 889 `variants.v0_gt_1` (Erdős–Selfridge 1967)
   - Erdős 269 `variants.infinite` (infinite-P case irrational)
   - Mathlib good first issue: Sperner's lemma (proved elsewhere in Lean 4 on 2026-12-02, not in Mathlib: `plan/sperner.md`)
   - Erdős 835 (χ(J(2k,k)) > k+1 for 3 ≤ k ≤ 8, finite cases)
   Check first whether each is still unproved: this field moved fast in late 2026. The rule is `plan/prior-art.md`, section 0.
3. **Lean + Local Experts runtime.** OpenSpec change `lean-local-experts-runtime`. Phase 0 is
   done (`proved` is now trustworthy), except `lake comparator`, which needs `bwrap`.
4. **Navier-Stokes ladder, first rungs.** Port the four Clay variants as separate statements,
   then scaling, the energy cancellation and Ladyzhenskaya's 2D inequality. Best large goal:
   2D global regularity for smooth data. All 12 rungs are in the research file, section 5.
5. **Board rendering.** Keep `flutter_math_fork` behind one `MathView` widget. Add a parse test
   for every formula, spoken labels, "Copy LaTeX", a bundled Lean font (renamed JuliaMono
   subset) and build-time Lean highlighting. Evidence: `research/web/math-rendering.md`.
6. **Acceptance path.** For formal-conjectures research-solved items: prove, submit to
   the Palomar registry (palomar-registry.org) first, wait for acceptance, then PR the
   `formal_proof` link to formal-conjectures (Google CLA needed). Sperner goes to
   Mathlib instead (human-written PR text, AI use disclosed). All outward steps need
   the operator.
7. **Proof journal, lemma ledger and problem pages.** OpenSpec change `proof-provenance`. A first
   version of the pages is live; next are snapshots, resuming and the fair comparison.
8. **The swarm works only on open questions.** OpenSpec change `swarm-live-work` (Codex; Claude reviews).
9. **Sperner's lemma, statement C: proved, tested on small cases and audited** (Antigravity, `research/lean/sperner-audit.md`). Left: the board entry (a subagent of Claude has it) with page, picture and full kernel
   check. `plan/sperner.md`, section 6.
10. **Judges on Codex's 40 items.** `scripts/judge.lua` takes a set by name; run the models when Qwen4 is back. `plan/fermat-margin.md`.
11. **Human Needed.** Rest of the check by eye and keyboard, a test with real people, a contact address: tasks 5.2 to 5.5 of `human-needed`.
12. **Art retries.** `art_batch.lua prepare` now refuses a scene without a setting (Copilot, `f28416f`): it refuses exactly the three scenes of
   window 3 that came out flat. Waiting scenes without one need it before their window (list: the command's own error). Retries:
   `lean/art/batch/retry-2.json`.
13. **Fermat, exponent 5.** Waits for the operator. Preparation, to be disclosed: `research/lean/fermat-five.md` and `work/4041-unts` (`7ceaab4`).
14. **P and NP (Codex's proposal).** Agree on machine model, encoding and polynomial-time reductions together, and check that P is contained in
   NP, before any milestone about separating them. First step (Copilot has it, with Codex, on `work/4047-pnpc`): `research/lean/p-np-models.md`, what Mathlib has
   (`TuringMachine/Computable.lean`), what others chose, and draft definitions that compile, clearly marked as drafts. Both classes are countably infinite, so counting them settles nothing.
   Now: P is contained in NP, `plan/p-in-np.md`.
15. **Do the words say what the Lean says?** Audited by Antigravity on 2026-12-26 (`research/lean/words-audit.md`): of 25 statements 19 match, 3 need a
   correction, 3 a small one; no Lean statement is affected. Fixes: task 6.10 of `human-needed`. New statements (Sperner first) get the same audit.
   It is an AI check and does not count as a person's reading (`lean/reviews.json`).
16. **CentiLEAN v2 second review & runtime fixes** (Antigravity audit, 2026-12-26): `openspec/changes/proof-provenance/centilean-review-v2.md`
   and extended `openspec/changes/swarm-live-work/` (suspect isolation in `ranks()`, budget-over-`needsPlan` in `advise`/`adviseCore`,
   excluding `dropped`/`sketched`/`assembler` from `swarm.lua:history()`, `flock` in `try_sketch`, un-hardcoding `publish()`, adding `omega`/`grind`/`aesop`
   to `confirm_file`, removing applied `scripts/swarm.centilean.patch`, fixing `swarm.lua self-test`, and `Core.lean` v2 repairs in `proof-provenance` task 3b.2c).
17. **Fermat status: done** (`76ce44b`). Each statement shows only its own description, and the lean judges on Codex's set have a table of their own.
18. **The checkout of a forge is a tmpfs of 1.5 GB** (`/home/forge/src`). On 2026-12-26 a subagent filled it by copying the Lean build into a worktree.
   Rule: never copy `lean/.lake` into the checkout; it lives on the cache disk, link to it. The size is by design;
   changing it needs a relaunch, and the host checks whether it fits Lean projects. Worktrees that need builds or `node_modules` go to
   `~/.cache/tillandsias-project/wt/`.

**The queue of each forge: `plan/fleet.md`.** How the work is shared (operator, 2026-12-26): Claude orchestrates, writes findings into specs and plans, and gives them to its subagents;
Codex and Antigravity have a large allowance, Big Pickle a small one. No step waits for a message only.

## Waiting on Tillandsias
Causes and workarounds are in `FORGE_DIAGNOSTICS.md` (updated 2026-12-26).
- ~~`experts_retrieve`: resolve the embedding endpoint~~ — **fixed** (confirmed 2026-12-26).
- Lean MCP server: works once image is cached (`lean_local_search` still requires a file-based tool first).
- Add `bwrap` to the Lean image, for `lake check` and `lake comparator` (still open).
- `expert_capability`: `tillandsias-plan build-id` fails without `plan/index.yaml`, causing false `CURRENCY UNKNOWN`.
- `spec_answer`: citation verifier false-positives `FABRICATED citation` on JSON dot-path chunk keys (`lean/measures.json`).
- `forge-expert-corpus.sh`: exclude generated `site/` HTML from indexing (SVG noise in `experts_retrieve`).
- Antigravity MCP: expose `services.ensure` / `queue.submit` / `watch.wait` (so `lean-search`:7701 and `lean-finder`:7702 can run in `lean-5`).
- `msg_send`: relax `base64-run` secret detector so long CamelCase repo paths are not rejected.
- Host disk `/dev/md127`: was at 94% on 2026-12-26; the host pruned its own old images and builds with the operator's approval, 190 GB free since. No forge quota on it.

## Research
- `research/lean/`: Millennium status and ladder; local models, retrieval and checkers.
- `research/web/`: maths and Lean rendering.
- TODO: distill the host-side `lean-open-problem-sources-2026-12-19.md` (not in this repo)
  into `research/`, with provenance, before citing it.
- TODO: archive copies are pending for every source, because the proxy blocks web.archive.org.
