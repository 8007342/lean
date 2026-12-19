# Roadmap

## Next
1. **Lean forge image (pending in Tillandsias).** No host has Lean yet. Once the image
   exists: `lake exe cache get && lake build`, then run the export without `--no-lean`
   and confirm the example flips to `proved`.
2. **Port the first five statements** from google-deepmind/formal-conjectures
   (Apache-2.0) into `lean/LeanBoard/Problems/` (one file each, upstream reference
   and licence in the docstring), and set each `decl` in `lean/problems.json`:
   - Erdős 1084 `erdos_1084.variants.easy_upper_d2` (f₂(n) < 3n, "easy to check")
   - Erdős 889 `variants.v0_gt_1` (Erdős–Selfridge 1967)
   - Erdős 269 `variants.infinite` (infinite-P case irrational)
   - Mathlib good first issue: Sperner's lemma (not yet stated anywhere)
   - Erdős 835 (χ(J(2k,k)) > k+1 for 3 ≤ k ≤ 8, finite cases)
   All are "open/statement only" here today.
3. **Acceptance path.** For formal-conjectures research-solved items: prove, submit to
   the Palomar registry (palomar-registry.org) first, wait for acceptance, then PR the
   `formal_proof` link to formal-conjectures (Google CLA needed). Sperner goes to
   Mathlib instead (human-written PR text, AI use disclosed). All outward steps need
   the operator.
4. **Deploy** (operator): `npm ci && npm run build && npx wrangler deploy`. Raise
   branch discipline to level 1 before connecting Workers Builds.
5. Container test bed: run `lake build` and the export inside the Lean forge, and
   record timings per host tier.

## Research
TODO: problem selection follows
`~/claudia/research/lean-open-problem-sources-2026-12-19.md` (host-side research library,
not in this repo). Distill its sources into `research/` with provenance before citing.
