# Prior Art Check: 2D Maximum Vorticity Principle (Row C)

> **Added on 27 December 2026.** We also searched atlas-lean and formal-papers, by content. No greatest spin of a flow there.
> Commits, words and nearest finds: `research/lean/atlas-paperlib-check.md`.

- **Date:** 2026-12-27
- **Author:** Antigravity (`macuahuitl/lean-5`)
- **Branch:** `work/4114-spin` (`lean/LeanBoard/PlaneSpin/{MaxSpin,Test}.lean`)

## Repos checked at the source (2026-12-27)

Shallow-cloned and full-text searched (`vorticity`, `curl`, `enstro`, `maximum`, `max_principle`, `linf`, `omega`, `planar`, `2d`) across all `.lean` and `.md` files:

- **`Protonk/toromi` (`21497d2`, MIT, Lean 4):** Strictly 3D periodic Navier–Stokes (`ν = 1`, period `2π`, mean 0). `formal/Toromi/Handoff.lean` checks the algebraic identity that planar velocity has vertical vorticity and zero vortex stretching; `formal/Toromi/GlobalControlEnstrophy.lean` proves `L²` enstrophy decay (`doubled_shear_decay`) for a specific 3D doubled-shear trajectory. **No pointwise / `L^∞` maximum vorticity principle found.**
- **`Protonk/a-pulso` (`2b29e5a`, Lean 4):** Follow-up adding forcing on top of Toromi (`ν = 1`, period `2π`, mean 0). `APulso/PlanarReading.lean` proves planar invariance (`Arc.planar`, `observable_lt_of_planar`) and `APulso/PlanarCoast.lean` proves global existence (`APulso.Planar.global`) and the **`L²` enstrophy decay rate** (`enstrophy_rate`: `d/dt |u|₁² = -2 |u|₂²`) for unforced planar 3D flows. **No pointwise / `L^∞` maximum vorticity principle found.**

## Earlier finds from `research/lean/flow-candidates.md` (row C)

- **`TauCeti` (`c564c68`):** Whole-plane 2D Euler (`ν = 0`) vorticity rearrangement / sup-norm preservation (`CauchyFormula.lean`).
- **`open-math-agents` (`c4d0ce9`):** Periodic 2D Navier–Stokes (`ν = 1`), vorticity stays bounded inside a larger regularity proof (`NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H2.R1.H1.R1.H1.lean`).

## Verdict

For periodic `𝕋²` flows covering **all `ν ≥ 0`** (both Navier–Stokes and Euler), with exact monotone non-increasing `sup_x |ω(x, t)|` (`plane_iSup_spin_antitone`) and preserved vorticity range `[m, M]` (`plane_spin_range_preserved`), **no exact match was found in Toromi or A pulso** (both prove `L²` enstrophy control for `ν = 1` instead).
