# Prior Art Check: `L²` Continuous Dependence on Initial Data (Row D)

> **Added on 27 December 2026.** We also searched atlas-lean and formal-papers, by content. formal-papers has equal flows for equal starts, in a channel in the plane. No bound for different starts.
> Commits, words and nearest finds: `research/lean/atlas-paperlib-check.md`.

- **Date:** 2026-12-27
- **Author:** Antigravity (`macuahuitl/lean-5`)
- **Branch:** `work/4143-near` (`lean/LeanBoard/Stability/{ContinuousDep,Test}.lean`)

## Repos checked at the source (2026-12-27)

- **`TauCetiProject/TauCeti` (`89598ff`, `TauCeti/Analysis/PDE/Incompressible`):**
  - `WeakStrongUniqueness.lean`: proves **whole-space `ℝᵈ` (`d ∈ {2, 3, 4}`, `ν > 0`) `L²` weak–strong stability with an exponential factor** (`exists_ae_norm_sub_sq_add_integral_le_mul_exp_of_memLp` and `exists_ae_norm_sub_sq_le_mul_exp_of_memLp`, Leray–Hopf vs weak Prodi–Serrin solutions).
  - `MildSolution/FujitaKato.lean`: proves local Lipschitz dependence on the datum for 3D whole-space `H¹` mild solutions (`ν > 0`).
  - No periodic `𝕋ⁿ` or inviscid (`ν = 0`) version found there.
- **`Protonk/toromi` (`21497d2`, MIT, Lean 4):** Strictly 3D periodic, `ν = 1`, mean 0. `formal/Toromi/PeriodicStability.lean` proves `H³`/`H⁴` barrier stability (`beyond_finite_maximum`) and `LifetimeComparisonLaw.lean` proves `observable_residual`. No general `L²` `exp(2GT)` bound for `ν ≥ 0`.
- **`Protonk/a-pulso` (`2b29e5a`, Lean 4):** Strictly 3D periodic, `ν = 1`, mean 0. `APulso/Distance.lean` bounds edits on its `observable`; `APulso/CarryScalar.lean` proves `drift_stability` for a 1D scalar ODE. No general `L²` `exp(2GT)` bound for `ν ≥ 0`.
- **`lefttosolve2/open-math-agents` (`da1ff4c`, 21 `proofs/NavierStokes*` files):** No continuous dependence theorem found (only an internal `gronwall_linear` helper in `NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H2.R1.H1.R1.H1.R1.H1.lean`).

## Verdict

Whole-space viscous `L²` stability with an exponential factor **already exists in Tau Ceti** (`WeakStrongUniqueness.lean`, `ν > 0`, `d ∈ {2, 3, 4}`), and 3D `ν = 1` periodic stability in stronger norms exists in Toromi. For **smooth periodic flows in every dimension `n : ℕ`, every `ν ≥ 0` (including Euler `ν = 0`), any common force `f`, and any size of initial difference**, with the elementary factor **`exp(2 G t)`**, no exact match was found in the four repos above. Note: Palomar registry was not searched here.

## Added later: a wider search (27 December 2026, a subagent of Claude)

**The verdict above needs two corrections.** Tau Ceti does have a version for every dimension from 2 on, and for `ν = 0`. It is in a file that the first search did not open. And three more projects have near relatives.

| Project, commit | Theorem | Date | What it says | What is different here |
|---|---|---|---|---|
| Tau Ceti, `017645e1e7` | `IsNavierStokesHsSolution.eLpNorm_sub_le` (`NavierStokesHsSolution.lean`) | 8 December 2026 (`4ce17a41bc`) | `‖u(t) - v(t)‖₂ ≤ ‖u(a) - v(a)‖₂ exp (∫ₐᵗ ‖∇v‖_∞)`, `ν ≥ 0`, dimension 2 or more (`s ≥ 2`) | all of space, finite energy; the rate may change with time, which is stronger |
| Tau Ceti | `IsEulerHsSolution.eLpNorm_sub_le` (`EulerHsSolution.lean`) | December 2026, before the one above (its text names it as #53669) | the same for `ν = 0` | all of space |
| OpenAI, `f9e8bc5` | `l2_energy_bound`, `l2_stability` (`Euler/OrdinaryEulerL2Stability.lean`) | 8 September 2026 (`8937a8f4cb`) | the squared distance grows by `exp (2 K t)` at most | Euler, all of ℝ³ |
| Frohman, periodic uniqueness, `2b8a065` | `cellEnergy_deriv_le` (`NSTorusUniqueness/Energy.lean`) | 11 November 2026 (`aaabf410ab`) | `E' ≤ 2 C E` for two smooth periodic flows, `ν ≥ 0` | dimension 3; used for equal starts only |
| BlowupZoo, `4b2cf4d` | `l2Norm_sub_le` and others (`NavierStokes/Experiments/Dependence.lean`) | published 1 December 2026 (`5fc473b5a8`) | the bound with two different forces, `ν ≥ 0` | ℝ³, 0 outside a compact set. It also contains OpenAI's theorem |

With Frohman's inequality our theorem in dimension 3 is one step away: Grönwall's inequality with a start that is not 0.

**Searched, by names of theorems and by shapes of statements:** Mathlib, Tau Ceti, OpenAI, BlowupZoo, PDEAtlas (`PDE/Fluid`), theorem-b, five projects of Frohman, pdelib, navier-formal,
lean-fluid-regularity, leray-hopf, CaffarelliKohnNirenberg, EscauriazaSereginSverak, navier-stokes-breakdown-lean4, `awkronos/navier`, Buckmaster's `navier-stokes`, FluidGalerkinLean,
omega-navier-stokes, una-navier-stokes-research-lab, navier-stokes-three-pins, Toromi, A pulso: 26 in all. In open-math-agents (`1d748ef`): the 53 files on Navier–Stokes and Euler.
A search by names can miss a theorem with an unusual name. Nothing was built.

**Not searched:** all code on GitHub, and the data of the Palomar registry.

**Verdict now.** The bound is not new in Lean. For smooth flows that repeat, with different starts, in every dimension and for every `ν ≥ 0`: none found on 27 December 2026.
