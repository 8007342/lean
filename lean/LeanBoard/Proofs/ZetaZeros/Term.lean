import Mathlib

open Complex Set

namespace ZetaZeros

/-- One term of a series for `(s - 1) ζ(s) - 1` that converges for `Re s > 0`. -/
noncomputable def term (n : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * ((n + 1 : ℝ) : ℂ) ^ (-s) + (((n + 1 + 1 : ℝ) : ℂ) ^ (1 - s) - ((n + 1 : ℝ) : ℂ) ^ (1 - s))

theorem hasDerivAt_cpow {t : ℝ} (ht : 0 < t) (c : ℂ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (t : ℂ) ^ (c - 1)) t := by
  have h := (hasDerivAt_id (t : ℂ)).cpow_const (c := c) (ofReal_mem_slitPlane.2 ht)
  simpa using h.comp_ofReal

/-- The power `t ^ (-s)` changes slowly after `m`. -/
theorem norm_cpow_sub_le {m t : ℝ} (hm : 0 < m) (h1 : m ≤ t) (h2 : t ≤ m + 1) {s : ℂ} (hs : 0 < s.re) :
    ‖(t : ℂ) ^ (-s) - (m : ℂ) ^ (-s)‖ ≤ ‖s‖ * m ^ (-s.re - 1) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc m (m + 1)) (C := ‖s‖ * m ^ (-s.re - 1))
    (f := fun y : ℝ => (y : ℂ) ^ (-s)) (f' := fun y : ℝ => -s * (y : ℂ) ^ (-s - 1))
    (fun y hy => (hasDerivAt_cpow (hm.trans_le hy.1) (-s)).hasDerivWithinAt)
    (fun y hy => by
      have hy0 : 0 < y := hm.trans_le hy.1
      rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hy0]
      simp only [sub_re, neg_re, one_re]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm hy.1 (by linarith)) (norm_nonneg s))
    (convex_Icc _ _) (left_mem_Icc.2 (by linarith)) ⟨h1, h2⟩
  refine h.trans ?_
  have : ‖t - m‖ ≤ 1 := by rw [Real.norm_of_nonneg (by linarith)]; linarith
  have hp : 0 ≤ ‖s‖ * m ^ (-s.re - 1) := by positivity
  nlinarith

/-- The terms fall like `n ^ (-Re s - 1)`. -/
theorem norm_term_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖term n s‖ ≤ ‖s - 1‖ * ‖s‖ * (n + 1 : ℝ) ^ (-s.re - 1) := by
  have hm : (0 : ℝ) < n + 1 := by positivity
  set m : ℝ := n + 1 with hmdef
  let φ : ℝ → ℂ := fun t => (s - 1) * ((t : ℂ) - m) * (m : ℂ) ^ (-s) + (t : ℂ) ^ (1 - s)
  have hφ : ∀ t ∈ Icc m (m + 1), HasDerivWithinAt φ (-(s - 1) * ((t : ℂ) ^ (-s) - (m : ℂ) ^ (-s))) (Icc m (m + 1)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => (s - 1) * ((t : ℂ) - m) * (m : ℂ) ^ (-s)) ((s - 1) * 1 * (m : ℂ) ^ (-s)) t :=
      (((hasDerivAt_id (t : ℂ)).comp_ofReal.sub_const _).const_mul _).mul_const _
    have h2 := hasDerivAt_cpow (hm.trans_le ht.1) (1 - s)
    rw [show 1 - s - 1 = -s by ring] at h2
    convert (h1.add h2).hasDerivWithinAt using 1
    ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := ‖s - 1‖ * (‖s‖ * m ^ (-s.re - 1))) hφ
    (fun t ht => by
      rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_left (norm_cpow_sub_le hm ht.1 ht.2 hs) (norm_nonneg _))
    (convex_Icc _ _) (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
  have e : φ (m + 1) - φ m = term n s := by
    simp only [φ, term, ← hmdef]
    push_cast
    ring
  rw [e] at h
  refine h.trans_eq ?_
  rw [add_sub_cancel_left, norm_one]
  ring

end ZetaZeros
