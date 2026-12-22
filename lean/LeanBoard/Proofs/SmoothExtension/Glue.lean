import Mathlib

open Filter Topology ContDiff Set

namespace SmoothExtension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two smooth pieces with matching derivatives at `a` fit together smoothly. -/
theorem contDiff_glue {f b : ℝ → F} {a : ℝ} (hf : ContDiffOn ℝ ∞ f (Iio a)) (hb : ContDiff ℝ ∞ b)
    (h : ∀ k, Tendsto (iteratedDeriv k f) (𝓝[<] a) (𝓝 (iteratedDeriv k b a))) :
    ContDiff ℝ ∞ fun x => if x < a then f x else b x := by
  let G : ℕ → ℝ → F := fun k x => if x < a then iteratedDeriv k f x else iteratedDeriv k b x
  have left : ∀ k, ∀ x < a, G k =ᶠ[𝓝 x] iteratedDeriv k f := fun k x hx => by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact if_pos hy
  have right : ∀ k, ∀ x > a, G k =ᶠ[𝓝 x] iteratedDeriv k b := fun k x hx => by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact if_neg (not_lt.2 (le_of_lt hy))
  have hbd : ∀ k, Differentiable ℝ (iteratedDeriv k b) := fun k =>
    hb.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)
  have cont : ∀ k, ContinuousAt (G k) a := by
    intro k
    have e : G k a = iteratedDeriv k b a := if_neg (lt_irrefl a)
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · rw [ContinuousWithinAt, e]
      refine (h k).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (if_pos hy).symm
    · rw [ContinuousWithinAt, e]
      refine ((hbd k).continuous.tendsto a |>.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (if_neg (not_lt.2 (le_of_lt hy))).symm
  have off : ∀ k, ∀ x ≠ a, HasDerivAt (G k) (G (k + 1) x) x := by
    intro k x hx
    rcases lt_or_gt_of_ne hx with hx | hx
    · have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (Iio_mem_nhds hx)
      have hd : DifferentiableAt ℝ (iteratedDeriv k f) x := by
        rw [iteratedDeriv_eq_equiv_comp]
        exact (LinearIsometryEquiv.differentiableAt _).comp x
          (hfx.differentiableAt_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _))
      rw [(left (k + 1) x hx).eq_of_nhds, iteratedDeriv_succ]
      exact hd.hasDerivAt.congr_of_eventuallyEq (left k x hx)
    · rw [(right (k + 1) x hx).eq_of_nhds, iteratedDeriv_succ]
      exact (hbd k x).hasDerivAt.congr_of_eventuallyEq (right k x hx)
  have all : ∀ k x, HasDerivAt (G k) (G (k + 1) x) x := fun k x =>
    hasDerivAt_of_hasDerivAt_of_ne' (off k) (cont k) (cont (k + 1)) x
  have eq : ∀ k, iteratedDeriv k (G 0) = G k := by
    intro k
    induction k with
    | zero => rw [iteratedDeriv_zero]
    | succ k ih => rw [iteratedDeriv_succ, ih]; exact funext fun x => (all k x).deriv
  have e0 : (fun x => if x < a then f x else b x) = G 0 := by funext x; simp [G]
  rw [e0]
  exact contDiff_of_differentiable_iteratedDeriv (n := ⊤) fun k _ => by
    rw [eq k]; exact fun x => (all k x).differentiableAt

end SmoothExtension
