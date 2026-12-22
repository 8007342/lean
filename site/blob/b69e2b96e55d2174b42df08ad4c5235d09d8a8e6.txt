import LeanBoard.Proofs.PeriodicUniqueness.Basic
import LeanBoard.Proofs.PeriodicUniqueness.IntegralFDeriv

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- A divergence-free periodic flow does no work on what it carries. -/
theorem integral_box_transport {u v : Space n → Space n} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hup : IsOnePeriodic u) (hvp : IsOnePeriodic v) (hdiv : ∀ x, divergence u x = 0) :
    ∫ x in box n, inner ℝ (fderiv ℝ v x (u x)) (v x) = 0 := by
  have h2 : ContDiff ℝ 1 fun x => ‖v x‖ ^ 2 := hv.norm_sq ℝ
  have h := integral_box_divergence (v := fun x => ‖v x‖ ^ 2 • u x) (h2.smul hu)
    fun x i => congrArg₂ (fun a b => ‖a‖ ^ 2 • b) (hvp x i) (hup x i)
  have e : ∀ x, divergence (fun y => ‖v y‖ ^ 2 • u y) x = 2 * inner ℝ (fderiv ℝ v x (u x)) (v x) := by
    intro x
    rw [divergence_smul (h2.differentiable one_ne_zero x) (hu.differentiable one_ne_zero x), hdiv,
      ((hv.differentiable one_ne_zero x).hasFDerivAt.norm_sq).fderiv]
    simp [real_inner_comm]
  simp_rw [e, integral_const_mul] at h
  linarith

end ClayNavierStokes
