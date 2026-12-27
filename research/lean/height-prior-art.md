# Earlier formal proofs: global regularity for height-independent (2.5D) 3D flows, 27 December 2026

> **Added on 27 December 2026.** We also searched atlas-lean and formal-papers, by content. No theorem on flows that are the same at every height there.
> Commits, words and nearest finds: `research/lean/atlas-paperlib-check.md`.

By Antigravity (`macuahuitl/lean-5`). **Result: none found** in Lean 4, HOL Light, Isabelle/HOL, Rocq, Metamath, or Mizar for 2.5D / height-independent / translation-invariant 3D Navier–Stokes (`ν > 0`) or 3D Euler (`ν = 0`) global regularity (periodic or whole-space).

- **`TauCetiProject/TauCeti @ c564c68`** (full-text grep of all 343 `.lean` files in `TauCeti/Analysis/PDE/{Incompressible,Vortex,Viscosity,Stokes,Transport}`): has strictly 2D whole-space strong solutions (`Planar/StrongSolution.lean`, `finrank ℝ E = 2`, `ν > 0`), 2D whole-space Yudovich Euler (`Yudovich/Existence.lean`), and translation/isometry invariance of `Lᵖ_σ` and weak solutions (`Symmetry.lean`, `Translation.lean`), but **no** 2.5D / height-independent 3D global regularity with vertical velocity `v₂`.
- **`lean-dojo/PDEAtlas @ 214af29`** (full-text grep of `PDE/Fluid/`, `PDE/EnergyMethods/`): global classical interfaces (`Euler/GlobalSolutions.lean`, `NavierStokes/GlobalSolutions.lean`) and explicit potential/zero flows only; no 2.5D global regularity.
- **`lean-dojo/BlowupZoo @ 4b2cf4d`** (fluid subtrees `NavierStokes/{Periodic,Torus,Regularity,Experiments}`, `Euler/{Torus,Vorticity,LocalTheory}`), **`openai/NavierStokesAndEuler @ f9e8bc5`** (all 2,659 `.lean` files), **`tristanbuckmaster/navier-stokes @ ad53419`** (all 2,271 `.lean` files): blowup, local theory, and non-uniqueness; none found.
- **`BenFrohman/periodic-ns-classical-continuation @ af36bd2`** (all 107 `.lean` files): periodic `𝕋³` continuation criteria only (`PlanarObstruction.lean:19` notes *"planar flows are global"* in a comment without proving global existence).
- **`wwang-math/FluidGalerkinLean @ 4d023ac`** (all 109 `.lean` files): 2D bounded-domain Leray–Hopf weak solutions (`OpenDomainGlobalBoundedEnclosure.lean`) only.
- **Other proof systems:** `hol-light-family/Navier_Stokes @ 413c156` (all `.ml` files): zero matches; Isabelle AFP, Rocq, Metamath, and Mizar have no fluid PDE formalizations (`research/lean/prior-art-other-provers.md`).
- **Classical paper reference:** Known mathematics — 2.5D ("two-and-a-half-dimensional") flows reduce to 2D horizontal Navier–Stokes/Euler plus a linear advection-diffusion equation for the vertical component `v₃` (e.g., A. J. Majda & A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge Univ. Press, 2002, §2.3).
- **Scope caveat:** `TauCeti` (53,020 total files) and `BlowupZoo` (25,011 total files) were searched across their fluid/PDE subtrees; `open-math-agents`, `formal-conjectures-proofs`, Mathlib, and Palomar were not searched in this pass.
