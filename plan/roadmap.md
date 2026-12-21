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
   Check first whether each is still unproved: this field moved fast in late 2026.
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

## Waiting on Tillandsias
Causes and workarounds are in `FORGE_DIAGNOSTICS.md`.
- Lean MCP server: do not time out while the Lean image is first built.
- `experts_retrieve`: resolve the embedding endpoint the way `spec_answer` does.
- Add `bwrap` to the Lean image, for `lake check` and `lake comparator`.

## Research
- `research/lean/`: Millennium status and ladder; local models, retrieval and checkers.
- `research/web/`: maths and Lean rendering.
- TODO: distill the host-side `lean-open-problem-sources-2026-12-19.md` (not in this repo)
  into `research/`, with provenance, before citing it.
- TODO: archive copies are pending for every source, because the proxy blocks web.archive.org.
