import Mathlib
import LeanBoard.NS2D.Series
import LeanBoard.NS2D.ModeAlgebra

/-! L13 and L14: the velocity and the pressure. Statements: `LeanBoard/Drafts/NS2D.lean`; plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

/-- **L13 & L14:** Smooth velocity + explicit Fourier pressure reconstruction:
given the limit mode trajectory `v̂` from L12, define `v(x, t) = evalMode (v̂ t) x` and
`p(x, t)` via `p̂(0, t) = 0`, `p̂(k, t) = -i (k · advectMode(v̂, v̂)(k)) / (2π |k|²)` (`k ≠ 0`).
Then `(v, p)` is a smooth 1-periodic Navier–Stokes solution with viscosity `ν` and force `0`. -/
theorem reconstruct_periodic_solution {nu : ℝ} (hnu : 0 < nu)
    {u₀ : ClayNavierStokes.Space 2 → ClayNavierStokes.Space 2}
    {m₀ : Mode2} (hm₀ : ∀ x, evalMode m₀ x = u₀ x)
    {vHat : ℝ → Mode2}
    (hv_reg : ∀ t ≥ 0, RapidDecay (vHat t) ∧ IsRealMode (vHat t) ∧ IsDivFreeMode (vHat t))
    (hv_init : vHat 0 = m₀)
    (hv_smooth : ∀ k i, ContDiffOn ℝ ∞ (fun τ => vHat τ k i) (Ici 0))
    (hv_dt : ∀ j m : ℕ, ∀ T ≥ 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T,
      MemH (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => vHat τ k i) (Ici 0) t) ∧
      sobolevNormSq (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => vHat τ k i) (Ici 0) t) ≤ M)
    (hv_ode : ∀ t ≥ 0, ∀ k : Freq, ∀ i : Fin 2,
      HasDerivWithinAt (fun τ => vHat τ k i)
        ((nu : ℂ) * laplacianMode (vHat t) k i - lerayMode (advectMode (vHat t) (vHat t)) k i)
        (Ici 0) t) :
    ∃ v p, ClayNavierStokes.NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p := by
  sorry

end LeanBoard.NS2D
