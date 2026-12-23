import Mathlib

namespace PolyaVinogradov

lemma inv_sin_le {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    1 / Real.sin (Real.pi * x) ≤ (1 / x + 1 / (1 - x)) / 2 := by
  have hp := Real.pi_pos
  have h2 : 0 < 1 - x := by linarith
  have key : ∀ y : ℝ, 0 < y → y ≤ 1/2 → 1 / Real.sin (Real.pi * y) ≤ (1 / y) / 2 := by
    intro y hy hy2
    have h := Real.mul_le_sin (x := Real.pi * y) (by positivity) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * y) = 2 * y := by field_simp
    rw [e] at h
    calc 1 / Real.sin (Real.pi * y) ≤ 1 / (2 * y) := one_div_le_one_div_of_le (by positivity) h
      _ = _ := by field_simp
  have a1 : 0 < 1 / x := by positivity
  have a2 : 0 < 1 / (1 - x) := by positivity
  rcases le_total x (1/2) with h | h
  · linarith [key x h0 h]
  · have := key (1 - x) h2 (by linarith)
    rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub] at this
    linarith

lemma geom_bound (z : ℂ) (hz : ‖z‖ = 1) (h1 : z ≠ 1) (M N : ℕ) :
    ‖∑ n ∈ Finset.Ico M N, z ^ n‖ ≤ 2 / ‖z - 1‖ := by
  rcases le_total M N with h | h
  · rw [geom_sum_Ico h1 h, norm_div]
    gcongr
    calc _ ≤ ‖z ^ N‖ + ‖z ^ M‖ := norm_sub_le _ _
      _ = 2 := by simp [hz]; norm_num
  · rw [Finset.Ico_eq_empty_of_le h]; simp; positivity

lemma std_bound (q : ℕ) [NeZero q] (a : ZMod q) (ha : a ≠ 0) (M N : ℕ) :
    ‖∑ n ∈ Finset.Ico M N, (ZMod.stdAddChar a : ℂ) ^ n‖ ≤
      q / 2 * (1 / (a.val : ℝ) + 1 / ((q : ℝ) - a.val)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hv : (0 : ℝ) < a.val := by
    exact_mod_cast Nat.pos_of_ne_zero (by rwa [Ne, ZMod.val_eq_zero])
  have hv2 : (a.val : ℝ) < q := by exact_mod_cast ZMod.val_lt a
  have hs : 0 < (q : ℝ) - a.val := by linarith
  have hx0 : 0 < (a.val : ℝ) / q := by positivity
  have hx1 : (a.val : ℝ) / q < 1 := by rwa [div_lt_one hq]
  have e : (ZMod.stdAddChar a : ℂ) =
      Complex.exp (Complex.I * ((2 * (Real.pi * ((a.val : ℝ) / q)) : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1; push_cast; ring
  have hsin : 0 < Real.sin (Real.pi * ((a.val : ℝ) / q)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hn : ‖(ZMod.stdAddChar a : ℂ) - 1‖ = 2 * Real.sin (Real.pi * ((a.val : ℝ) / q)) := by
    rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (two_ne_zero),
      Real.norm_of_nonneg (by positivity)]
  have h1 : (ZMod.stdAddChar a : ℂ) ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hn; linarith
  refine (geom_bound _ (by rw [e, Complex.norm_exp_I_mul_ofReal]) h1 M N).trans ?_
  rw [hn]
  calc _ = 1 / Real.sin (Real.pi * ((a.val : ℝ) / q)) := by field_simp
    _ ≤ _ := inv_sin_le hx0 hx1
    _ = _ := by
      have : 1 - (a.val : ℝ) / q ≠ 0 := by linarith
      have h3 : 1 - (a.val : ℝ) / q = (q - a.val) / q := by field_simp
      rw [h3]; field_simp

lemma sum_val (q : ℕ) [NeZero q] (f : ℕ → ℝ) :
    ∑ a : ZMod q, f a.val = ∑ i ∈ Finset.range q, f i := by
  obtain _ | m := q
  · exact absurd rfl (NeZero.ne 0)
  · exact Fin.sum_univ_eq_sum_range f (m + 1)

lemma sum_bound (q : ℕ) (hq : 1 < q) :
    ∑ k ∈ Finset.range q, (q : ℝ) / 2 * (1 / (k : ℝ) + 1 / ((q : ℝ) - k)) ≤
      q * (1 + Real.log q) := by
  have hH : ∑ k ∈ Finset.range q, 1 / ((k : ℝ) + 1) ≤ 1 + Real.log q := by
    have := harmonic_le_one_add_log q
    simpa [harmonic] using this
  have h2 : ∑ k ∈ Finset.range q, 1 / ((q : ℝ) - k) = ∑ k ∈ Finset.range q, 1 / ((k : ℝ) + 1) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have : k + 1 ≤ q := Finset.mem_range.mp hk
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast; congr 1; ring
  have h1 : ∑ k ∈ Finset.range q, 1 / (k : ℝ) ≤ ∑ k ∈ Finset.range q, 1 / ((k : ℝ) + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ _ m]
    have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    simpa using this
  rw [← Finset.mul_sum, Finset.sum_add_distrib, h2]
  have : (0 : ℝ) < q := by positivity
  nlinarith

/-- One constant `C` works for every modulus `q > 1`, every primitive Dirichlet character `χ` modulo `q` and every
interval: the sum of `χ n` for `M ≤ n < N` has absolute value at most `C √q log q`. -/
theorem polya_vinogradov : ∃ C : ℝ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
    ∀ M N : ℕ, ‖∑ n ∈ Finset.Ico M N, χ (n : ZMod q)‖ ≤ C * √q * Real.log q := by
  refine ⟨3, fun q χ hq hχ M N => ?_⟩
  haveI : NeZero q := ⟨by omega⟩
  haveI : Fact (1 < q) := ⟨hq⟩
  have hstar : ‖∑ n ∈ Finset.Ico M N, χ (n : ZMod q)‖ =
      ‖∑ n ∈ Finset.Ico M N, χ⁻¹ (n : ZMod q)‖ := by
    rw [← norm_star, star_sum]
    congr 1
    exact Finset.sum_congr rfl fun n _ => MulChar.star_apply' χ _
  have hτ := DirichletCharacter.norm_gaussSum_stdAddChar hχ
  have key : (∑ n ∈ Finset.Ico M N, χ⁻¹ (n : ZMod q)) * gaussSum χ ZMod.stdAddChar =
      ∑ a : ZMod q, χ a * ∑ n ∈ Finset.Ico M N, (ZMod.stdAddChar a : ℂ) ^ n := by
    simp_rw [Finset.sum_mul, ← gaussSum_mulShift_of_isPrimitive _ hχ, gaussSum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => ?_
    rw [AddChar.mulShift_apply, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  have hb : ‖∑ n ∈ Finset.Ico M N, χ⁻¹ (n : ZMod q)‖ * √q ≤ q * (1 + Real.log q) := by
    rw [← hτ, ← norm_mul, key]
    refine le_trans ?_ (sum_bound q hq)
    rw [← sum_val q (fun k => (q : ℝ) / 2 * (1 / (k : ℝ) + 1 / ((q : ℝ) - k)))]
    refine norm_sum_le_of_le _ fun a _ => ?_
    by_cases ha : a = 0
    · subst ha
      rw [MulChar.map_zero]
      simp
      positivity
    · rw [norm_mul]
      calc _ ≤ 1 * ‖∑ n ∈ Finset.Ico M N, (ZMod.stdAddChar a : ℂ) ^ n‖ := by
            gcongr; exact DirichletCharacter.norm_le_one χ a
        _ ≤ _ := by rw [one_mul]; exact std_bound q a ha M N
  have hs : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsq : √(q : ℝ) * √q = q := Real.mul_self_sqrt (by positivity)
  have hl : 1 ≤ 2 * Real.log q := by
    have : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
    linarith [Real.log_two_gt_d9]
  rw [hstar]
  refine le_of_mul_le_mul_right (hb.trans ?_) hs
  calc (q : ℝ) * (1 + Real.log q) ≤ q * (3 * Real.log q) := by gcongr; linarith
    _ = 3 * (√q * √q) * Real.log q := by rw [hsq]; ring
    _ = _ := by ring

end PolyaVinogradov
