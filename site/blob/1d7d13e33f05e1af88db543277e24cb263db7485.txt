import Mathlib

namespace PolyaVinogradov

lemma sin_lower (x : ℝ) (h0 : 0 < x) (h1 : x < 1) : 2 * x * (1 - x) ≤ Real.sin (Real.pi * x) := by
  have hp := Real.pi_pos
  rcases le_total x (1/2) with h | h
  · have := Real.mul_le_sin (x := Real.pi * x) (by positivity) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    rw [e] at this
    nlinarith
  · have := Real.mul_le_sin (x := Real.pi * (1 - x)) (mul_nonneg hp.le (by linarith)) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
    rw [e, show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub] at this
    nlinarith

lemma geom_bound (q : ℕ) [NeZero q] (a : ZMod q) (ha : a ≠ 0) (M N : ℕ) (hMN : M ≤ N) :
    ‖∑ n ∈ Finset.Ico M N, ZMod.stdAddChar ((n : ZMod q) * a)‖ ≤
      q / 2 * (1 / (a.val : ℝ) + 1 / ((q : ℝ) - a.val)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hv : (0 : ℝ) < a.val := by
    exact_mod_cast Nat.pos_of_ne_zero (by simpa [ZMod.val_eq_zero] using ha)
  have hv' : (a.val : ℝ) < q := by exact_mod_cast ZMod.val_lt a
  set z : ℂ := ZMod.stdAddChar a with hz
  have hz1 : ‖z‖ = 1 := by simp [hz]
  have hs := sin_lower (a.val / q) (by positivity) (by rw [div_lt_one hq]; exact hv')
  have hx : 0 < 2 * ((a.val : ℝ) / q) * (1 - a.val / q) := by
    have : (a.val : ℝ) / q < 1 := by rw [div_lt_one hq]; exact hv'
    have h2 : 0 < (a.val : ℝ) / q := by positivity
    have : 0 < 1 - (a.val : ℝ) / q := by linarith
    positivity
  have hzn : ‖z - 1‖ = 2 * Real.sin (Real.pi * (a.val / q)) := by
    have : z = Complex.exp (Complex.I * ((2 * (Real.pi * (a.val / q)) : ℝ) : ℂ)) := by
      rw [hz, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
      congr 1; push_cast; ring
    rw [this, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (two_ne_zero),
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hpos : 0 < ‖z - 1‖ := by rw [hzn]; linarith
  have hsum : (∑ n ∈ Finset.Ico M N, ZMod.stdAddChar ((n : ZMod q) * a)) * (z - 1) = z ^ N - z ^ M := by
    rw [← geom_sum_Ico_mul z hMN]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  have hn : ‖∑ n ∈ Finset.Ico M N, ZMod.stdAddChar ((n : ZMod q) * a)‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hsum]
    refine (norm_sub_le _ _).trans ?_
    simp [hz1]; norm_num
  have h3 := (le_div_iff₀ hpos).2 hn
  refine h3.trans ?_
  rw [hzn]
  have hd : (0 : ℝ) < q - a.val := by linarith
  calc _ ≤ 2 / (2 * (2 * ((a.val : ℝ) / q) * (1 - a.val / q))) := by gcongr
    _ = _ := by field_simp; ring

lemma sum_bound (q : ℕ) [NeZero q] :
    ∑ a : ZMod q, ((q : ℝ) / 2 * (1 / (a.val : ℝ) + 1 / ((q : ℝ) - a.val))) ≤
      q * (1 + Real.log q) := by
  have hh := harmonic_le_one_add_log q
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  simp only [Nat.succ_eq_add_one] at *
  have e := Fin.sum_univ_eq_sum_range (fun i : ℕ => (((k + 1 : ℕ) : ℝ) / 2 *
    (1 / (i : ℝ) + 1 / (((k + 1 : ℕ) : ℝ) - i)))) (k + 1)
  refine (le_of_eq e).trans ?_
  have hH : ((harmonic (k + 1) : ℚ) : ℝ) = ∑ i ∈ Finset.range (k + 1), 1 / ((i : ℝ) + 1) := by
    simp [harmonic]
  have h1 : ∑ i ∈ Finset.range (k + 1), 1 / (i : ℝ) ≤ (harmonic (k + 1) : ℚ) := by
    rw [hH, Finset.sum_range_succ', Finset.sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    simpa using this
  have h2 : ∑ i ∈ Finset.range (k + 1), 1 / (((k + 1 : ℕ) : ℝ) - i) = (harmonic (k + 1) : ℚ) := by
    rw [hH, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
    rw [show k + 1 - 1 - i = k - i by omega, Nat.cast_sub this]
    push_cast; congr 1; ring
  rw [← Finset.mul_sum, Finset.sum_add_distrib, h2]
  have : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  nlinarith

/-- One constant `C` works for every modulus `q > 1`, every primitive Dirichlet character `χ` modulo `q` and every
interval: the sum of `χ n` for `M ≤ n < N` has absolute value at most `C √q log q`. -/
theorem polya_vinogradov : ∃ C : ℝ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
    ∀ M N : ℕ, ‖∑ n ∈ Finset.Ico M N, χ (n : ZMod q)‖ ≤ C * √q * Real.log q := by
  refine ⟨3, fun q χ hq hχ M N => ?_⟩
  haveI : NeZero q := ⟨by omega⟩
  haveI : Fact (1 < q) := ⟨hq⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hlog : 1 / 2 ≤ Real.log q := by
    have h1 := Real.log_two_gt_d9
    have h2 : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
    linarith
  rcases le_total N M with h | hMN
  · rw [Finset.Ico_eq_empty_of_le h]
    simp only [Finset.sum_empty, norm_zero]
    positivity
  set G := gaussSum χ (ZMod.stdAddChar (N := q)) with hG
  have hGn : ‖G‖ = √q := DirichletCharacter.norm_gaussSum_stdAddChar hχ
  have key : (∑ n ∈ Finset.Ico M N, χ⁻¹ (n : ZMod q)) * G =
      ∑ a : ZMod q, χ a * ∑ n ∈ Finset.Ico M N, ZMod.stdAddChar ((n : ZMod q) * a) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, hG, ← gaussSum_mulShift_of_isPrimitive _ hχ]
    rw [Finset.sum_comm]
    simp [gaussSum, AddChar.mulShift_apply]
  have hconj : ‖∑ n ∈ Finset.Ico M N, χ⁻¹ (n : ZMod q)‖ = ‖∑ n ∈ Finset.Ico M N, χ (n : ZMod q)‖ := by
    rw [← norm_star (∑ n ∈ Finset.Ico M N, χ (n : ZMod q)), star_sum]
    simp_rw [MulChar.star_apply']
  have hb : ‖∑ n ∈ Finset.Ico M N, χ (n : ZMod q)‖ * √q ≤ q * (1 + Real.log q) := by
    rw [← hconj, ← hGn, ← norm_mul, key]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun a _ => ?_) (sum_bound q))
    rw [norm_mul]
    by_cases ha : a = 0
    · subst ha
      rw [MulChar.map_zero]
      simp; positivity
    · refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one a)).trans
        (geom_bound q a ha M N hMN)
  have hs : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq0
  refine le_of_mul_le_mul_right (hb.trans ?_) hs
  have := Real.mul_self_sqrt hq0.le
  calc (q : ℝ) * (1 + Real.log q) ≤ q * (3 * Real.log q) := by gcongr; linarith
    _ = 3 * (√q * √q) * Real.log q := by rw [this]; ring
    _ = _ := by ring

end PolyaVinogradov
