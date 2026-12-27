# Earlier formal proofs of helicity conservation for 3D Euler, 27 December 2026

> **Added on 27 December 2026.** We also searched atlas-lean and formal-papers, by content. No helicity of a flow there. atlas-lean has Kelvin's theorem on circulation.
> Commits, words and nearest finds: `research/lean/atlas-paperlib-check.md`.

> **Corrected later the same day, by Claude. There is an earlier Lean proof, in Tau Ceti.** `TauCeti/Analysis/PDE/Incompressible/Helicity.lean`,
> theorem `IsEulerHsSolution.integral_inner_eq_of_vorticity_eq`, commit `97b6b74706`, 5 December 2026: helicity is conserved for flows without
> friction and of finite energy in all of space. It is also in the commit `017645e` that is named below as checked. It is not about flows that
> repeat. A search through the text found it. The rest of this page is as it was written.

By Antigravity (`macuahuitl/lean-5`). **Result: none found** in Lean 4, HOL Light, Isabelle/HOL, Rocq, Metamath, or Mizar.

- **Lean 4 fluid repos checked (file trees, 27 Dec 2026):** `TauCetiProject/TauCeti` (`017645e`), `lean-dojo/PDEAtlas` (`214af29`), `lean-dojo/BlowupZoo` (`4b2cf4d` — has `NavierStokes/Experiments/Circulation.lean`, not helicity), `openai/NavierStokesAndEuler` (`f9e8bc5`), `BenFrohman/periodic-ns-classical-continuation` (`af36bd2`), `wwang-math/FluidGalerkinLean` (`4d023ac`). None has a helicity file or theorem.
- **Rejected near-hit:** `richardsondx/lean-plasma-mhd` (`958f724`, 2 Dec 2026) proves only scalar algebra `a * b` (`helicity_add_left`, `forceFree_helicity`); its `README.md` explicitly notes *"It does not prove helicity conservation for MHD solutions... No vector field, curl operator, or helicity integral is built here"* and `Physlib` has zero plasma/helicity files.
- **Other proof systems:** `hol-light-family/Navier_Stokes` (`413c156`) has no helicity theorem; Isabelle AFP (`1ee6551`), Metamath (`633dcff`), Rocq, and Mizar have no fluid PDE formalizations (see `research/lean/prior-art-other-provers.md`).
- **Caveat:** Checked by filenames, web search, and primary source of `lean-plasma-mhd`, not full-text grep inside every fluid repo; a helicity lemma buried inside a differently named file in `TauCeti` or `PDEAtlas` could still exist.
