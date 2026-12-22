import LeanBoard.Defs.NavierStokes

/-!
# Statement: the energy cancellation

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
A classical fact, stated for this project (rung 4 of the ladder in
`research/lean/millennium-formalisation-status.md`).
-/

open MeasureTheory

namespace NavierStokes

/-- Let `u` be a divergence-free `C¹` field and `v` a `C¹` field with compact support. Then the transport
term `(u·∇)v` does no work on `v`: `∫ ⟨(u·∇)v, v⟩ = 0`. With `v = u`, the nonlinear term of Navier–Stokes
does not change the energy. -/
theorem energy_cancellation {n : ℕ} (u v : Space n → Space n) (hu : ContDiff ℝ 1 u)
    (hdiv : ∀ x, divergence u x = 0) (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    ∫ x, inner ℝ (fderiv ℝ v x (u x)) (v x) = 0 := by
  sorry

end NavierStokes
