import Mathlib

/-!
# `u' = u²` blows up exactly at time `1/u(0)`

`u` never decreases, so it stays positive, and `1/u + t` has derivative 0. So `1/u = 1/a - t`.
-/

open Set Filter Topology

namespace NavierStokes

/-- Let `a > 0`. Every solution of `u' = u²`, `u 0 = a` on `[0, T)` has `T ≤ 1/a` and equals `a / (1 - a t)`.
That formula is a solution on `[0, 1/a)`, and it tends to infinity as `t` approaches `1/a`. -/
theorem square_blowup (a : ℝ) (ha : 0 < a) :
    (∀ (T : ℝ) (u : ℝ → ℝ), u 0 = a →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt u (u t ^ 2) (Ico 0 T) t) →
        T ≤ 1 / a ∧ ∀ t ∈ Ico 0 T, u t = a / (1 - a * t)) ∧
    (∀ t ∈ Ico 0 (1 / a), HasDerivAt (fun s => a / (1 - a * s)) ((a / (1 - a * t)) ^ 2) t) ∧
    Tendsto (fun t => a / (1 - a * t)) (𝓝[<] (1 / a)) atTop := by
  refine ⟨fun T u h0 hu => ?_, fun t ht => ?_, ?_⟩
  · have hc : ContinuousOn u (Ico 0 T) := fun t ht => (hu t ht).continuousWithinAt
    have hpos : ∀ t ∈ Ico 0 T, 0 < u t := by
      intro t ht
      have hm : MonotoneOn u (Ico 0 T) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T) hc (f' := fun t => u t ^ 2)
        · intro x hx
          exact (hu x (interior_subset hx)).mono interior_subset
        · intro x _; positivity
      have := hm ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht ht.1
      linarith
    have key : ∀ t ∈ Ico 0 T, 1 / u t = 1 / a - t := by
      intro t ht
      have hd : ∀ x ∈ Ico 0 T, HasDerivWithinAt (fun s => (u s)⁻¹ + s) 0 (Ico 0 T) x := by
        intro x hx
        have h := ((hu x hx).inv (hpos x hx).ne').add (hasDerivWithinAt_id x _)
        have hne := (hpos x hx).ne'
        refine h.congr_deriv ?_
        field_simp
        ring
      have := (convex_Ico 0 T).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun s => (u s)⁻¹ + s)
        (fun x hx => (hd x hx).differentiableWithinAt)
        (fun x hx => by
          have h1 := (hd x hx).hasFDerivWithinAt.fderivWithin
            ((uniqueDiffOn_Ico 0 T) x hx)
          rw [h1]; ext; simp) ht ⟨le_rfl, ht.1.trans_lt ht.2⟩
      simp only [h0] at this
      rw [one_div, one_div]; linarith
    have hlt : ∀ t ∈ Ico 0 T, t < 1 / a := by
      intro t ht
      have := key t ht
      have h2 := one_div_pos.mpr (hpos t ht)
      linarith
    refine ⟨?_, fun t ht => ?_⟩
    · by_contra hT
      push Not at hT
      exact lt_irrefl _ (hlt (1 / a) ⟨(one_div_pos.mpr ha).le, hT⟩)
    · have h1 := key t ht
      have h2 := hpos t ht
      have h3 : 1 - a * t ≠ 0 := by
        have := hlt t ht
        rw [lt_div_iff₀ ha] at this
        nlinarith
      field_simp at h1 ⊢
      linarith
  · have h3 : 1 - a * t ≠ 0 := by
      have := ht.2
      rw [lt_div_iff₀ ha] at this
      nlinarith
    have h := (hasDerivAt_const t a).div (((hasDerivAt_id t).const_mul a).const_sub 1) h3
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  · have h1 : Tendsto (fun t : ℝ => 1 - a * t) (𝓝[<] (1 / a)) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have : Tendsto (fun t : ℝ => 1 - a * t) (𝓝 (1 / a)) (𝓝 (1 - a * (1 / a))) := by
          apply Continuous.tendsto; fun_prop
        rw [mul_one_div_cancel ha.ne', sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have : t < 1 / a := ht
        rw [lt_div_iff₀ ha] at this
        show 0 < 1 - a * t
        nlinarith
    simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop ha

end NavierStokes
