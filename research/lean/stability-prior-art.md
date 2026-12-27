# Prior Art Check: `L²` Continuous Dependence on Initial Data (Row D)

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
