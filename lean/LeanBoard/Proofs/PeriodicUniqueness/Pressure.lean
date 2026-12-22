import LeanBoard.Proofs.PeriodicUniqueness.Basic
import LeanBoard.Proofs.PeriodicUniqueness.IntegralFDeriv

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- The pressure does no work on a divergence-free periodic flow. -/
theorem integral_box_pressure {p : Space n → ℝ} {v : Space n → Space n} (hp : ContDiff ℝ 1 p)
    (hv : ContDiff ℝ 1 v) (hpp : IsOnePeriodic p) (hvp : IsOnePeriodic v)
    (hdiv : ∀ x, divergence v x = 0) :
    ∫ x in box n, inner ℝ (gradient p x) (v x) = 0 := by
  rw [← integral_box_divergence (v := fun x => p x • v x) (hp.smul hv)
    fun x i => congrArg₂ (· • ·) (hpp x i) (hvp x i)]
  congr 1 with x
  rw [divergence_smul (hp.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x), hdiv]
  simp [gradient]

end ClayNavierStokes
