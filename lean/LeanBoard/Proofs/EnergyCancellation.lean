import LeanBoard.Defs.NavierStokes

/-!
# the energy cancellation

Apply integration by parts to `|v|²` and each component of `u`. The derivatives of `u` add up to its
divergence, which is 0.
-/

open MeasureTheory

namespace NavierStokes

/-- Let `u` be a divergence-free `C¹` field and `v` a `C¹` field with compact support. Then the transport
term `(u·∇)v` does no work on `v`: `∫ ⟨(u·∇)v, v⟩ = 0`. With `v = u`, the nonlinear term of Navier–Stokes
does not change the energy. -/
theorem energy_cancellation {n : ℕ} (u v : Space n → Space n) (hu : ContDiff ℝ 1 u)
    (hdiv : ∀ x, divergence u x = 0) (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    ∫ x, inner ℝ (fderiv ℝ v x (u x)) (v x) = 0 := by
  let e : Fin n → Space n := fun i => EuclideanSpace.single i 1
  let f : Space n → ℝ := fun x => ‖v x‖ ^ 2
  have hf : ContDiff ℝ 1 f := hv.norm_sq ℝ
  have hfc : HasCompactSupport f := hc.comp_left (g := fun y => ‖y‖ ^ 2) (by simp)
  have hui : ∀ i, ContDiff ℝ 1 (fun x => u x i) := fun i => by fun_prop
  have hfd : ∀ x w, fderiv ℝ f x w = 2 * inner ℝ (fderiv ℝ v x w) (v x) := by
    intro x w
    have h := ((hv.differentiable (by simp)) x).hasFDerivAt.norm_sq
    rw [show f = fun x => ‖v x‖ ^ 2 from rfl, h.fderiv]
    simp [real_inner_comm]
  have hsum : ∀ x, u x = ∑ i, u x i • e i := by
    intro x; ext j; simp [e, Finset.sum_apply, Pi.single_apply]
  have hcf' : ∀ i, Continuous fun x => fderiv ℝ f x (e i) := fun i =>
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcu' : ∀ i, Continuous fun x => fderiv ℝ (fun y => u y i) x (e i) := fun i =>
    ((hui i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hfc' : ∀ i, HasCompactSupport fun x => fderiv ℝ f x (e i) := fun i =>
    (hfc.fderiv ℝ).comp_left (g := fun L : Space n →L[ℝ] ℝ => L (e i)) (by simp)
  have i1 : ∀ i, Integrable fun x => fderiv ℝ f x (e i) * u x i := fun i =>
    ((hcf' i).mul (hui i).continuous).integrable_of_hasCompactSupport ((hfc' i).mul_right)
  have i2 : ∀ i, Integrable fun x => f x * fderiv ℝ (fun y => u y i) x (e i) := fun i =>
    (hf.continuous.mul (hcu' i)).integrable_of_hasCompactSupport hfc.mul_right
  have i3 : ∀ i, Integrable fun x => f x * u x i := fun i =>
    (hf.continuous.mul (hui i).continuous).integrable_of_hasCompactSupport hfc.mul_right
  have parts : ∀ i, ∫ x, f x * fderiv ℝ (fun y => u y i) x (e i) =
      -∫ x, fderiv ℝ f x (e i) * u x i := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 i) (i2 i) (i3 i)
      (fun x _ => hf.differentiable (by simp) x) (fun x _ => (hui i).differentiable (by simp) x)
  have hd : ∀ x, ∑ i, f x * fderiv ℝ (fun y => u y i) x (e i) = 0 := by
    intro x
    have h1 : ∀ i, fderiv ℝ (fun y => u y i) x (e i) = fderiv ℝ u x (e i) i := by
      intro i
      have h := (((hu.differentiable (by simp)) x).hasFDerivAt)
      have := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x h).fderiv
      exact congrArg (fun L => L (e i)) this
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun i _ => h1 i]
    have := hdiv x
    simp only [divergence] at this
    rw [show ∑ i, fderiv ℝ u x (e i) i = 0 from this, mul_zero]
  have key : ∫ x, 2 * inner ℝ (fderiv ℝ v x (u x)) (v x) = 0 := by
    calc ∫ x, 2 * inner ℝ (fderiv ℝ v x (u x)) (v x)
        = ∫ x, ∑ i, fderiv ℝ f x (e i) * u x i := by
          congr 1; ext x
          rw [← hfd]
          conv_lhs => rw [hsum x]
          simp [map_sum, mul_comm]
      _ = ∑ i, ∫ x, fderiv ℝ f x (e i) * u x i := integral_finsetSum _ fun i _ => i1 i
      _ = -∫ x, ∑ i, f x * fderiv ℝ (fun y => u y i) x (e i) := by
          rw [integral_finsetSum _ fun i _ => i2 i, Finset.sum_congr rfl fun i _ => parts i]
          simp
      _ = 0 := by simp [hd]
  rw [integral_const_mul] at key
  linarith

end NavierStokes
