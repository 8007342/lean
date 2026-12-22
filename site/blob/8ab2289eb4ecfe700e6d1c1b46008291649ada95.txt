import LeanBoard.Proofs.PolyaVinogradov.GeomSum
import LeanBoard.Proofs.PolyaVinogradov.CharDist
import LeanBoard.Proofs.PolyaVinogradov.HarmonicSum

/-!
# The Pólya–Vinogradov inequality for primitive characters

The Gauss sum turns `∑ χ n` into a sum of geometric sums, one for each non-zero residue `a`. Each is at most
`2 / |e(a/q) - 1|`, and these add up to at most `q (1 + log q)`. The Gauss sum has absolute value `√q`.
-/

open Finset

namespace PolyaVinogradov

/-- The Gauss sum of `χ⁻¹` times the character sum is a sum of geometric sums. -/
theorem gaussSum_mul_sum {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ⁻¹.IsPrimitive) (M N : ℕ) :
    (∑ n ∈ Ico M N, χ (n : ZMod q)) * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ a : ZMod q, χ⁻¹ a * ∑ n ∈ Ico M N, (ZMod.stdAddChar a : ℂ) ^ n := by
  simp_rw [mul_sum]
  rw [sum_mul, sum_comm]
  refine sum_congr rfl fun n _ => ?_
  have h := gaussSum_mulShift_of_isPrimitive (ZMod.stdAddChar (N := q)) hχ (n : ZMod q)
  rw [inv_inv] at h
  rw [← h, gaussSum]
  refine sum_congr rfl fun a _ => ?_
  rw [AddChar.mulShift_apply, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

/-- The bound with the constant 1 and `1 + log q`. -/
theorem norm_sum_le {q : ℕ} (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (M N : ℕ) :
    ‖∑ n ∈ Ico M N, χ (n : ZMod q)‖ ≤ √q * (1 + Real.log q) := by
  haveI : NeZero q := ⟨by omega⟩
  haveI : Fact (1 < q) := ⟨hq⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hχ' : χ⁻¹.IsPrimitive := hχ.inv
  have big : ‖∑ a : ZMod q, χ⁻¹ a * ∑ n ∈ Ico M N, (ZMod.stdAddChar a : ℂ) ^ n‖ ≤ q * (1 + Real.log q) := by
    have zero : ∑ a : ZMod q, χ⁻¹ a * ∑ n ∈ Ico M N, (ZMod.stdAddChar a : ℂ) ^ n =
        ∑ a : ZMod q with a ≠ 0, χ⁻¹ a * ∑ n ∈ Ico M N, (ZMod.stdAddChar a : ℂ) ^ n := by
      rw [sum_filter]
      refine sum_congr rfl fun a _ => ?_
      split_ifs with h
      · rfl
      · rw [not_not.1 h, MulChar.map_zero, zero_mul]
    rw [zero]
    calc _ ≤ ∑ a : ZMod q with a ≠ 0, ‖χ⁻¹ a * ∑ n ∈ Ico M N, (ZMod.stdAddChar a : ℂ) ^ n‖ := _root_.norm_sum_le _ _
      _ ≤ ∑ a : ZMod q with a ≠ 0, (q : ℝ) / 2 * (1 / (a.val : ℝ) + 1 / ((q : ℝ) - a.val)) := by
          refine sum_le_sum fun a ha => ?_
          obtain ⟨h1, h2⟩ := two_div_norm_stdAddChar_sub_one_le (mem_filter.1 ha).2
          rw [norm_mul]
          calc _ ≤ 1 * ‖∑ n ∈ Ico M N, (ZMod.stdAddChar a : ℂ) ^ n‖ := by
                gcongr; exact DirichletCharacter.norm_le_one _ _
            _ ≤ _ := by
                rw [one_mul]
                exact (norm_geom_sum_Ico_le (by simp [ZMod.stdAddChar_apply]) h1 M N).trans h2
      _ ≤ q * (1 + Real.log q) := by
          rw [← mul_sum]
          have := mul_le_mul_of_nonneg_left (sum_one_div_val_le (q := q)) (by positivity : (0 : ℝ) ≤ q / 2)
          linarith
  rw [← gaussSum_mul_sum hχ', norm_mul, DirichletCharacter.norm_gaussSum_stdAddChar hχ'] at big
  have hs : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq0
  refine le_of_mul_le_mul_right ?_ hs
  calc _ ≤ q * (1 + Real.log q) := big
    _ = √q * √q * (1 + Real.log q) := by rw [Real.mul_self_sqrt hq0.le]
    _ = √q * (1 + Real.log q) * √q := by ring

/-- One constant `C` works for every modulus `q > 1`, every primitive Dirichlet character `χ` modulo `q` and every
interval: the sum of `χ n` for `M ≤ n < N` has absolute value at most `C √q log q`. -/
theorem polya_vinogradov : ∃ C : ℝ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
    ∀ M N : ℕ, ‖∑ n ∈ Finset.Ico M N, χ (n : ZMod q)‖ ≤ C * √q * Real.log q := by
  refine ⟨1 / Real.log 2 + 1, fun q χ hq hχ M N => (norm_sum_le hq hχ M N).trans ?_⟩
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have h1 : 1 ≤ 1 / Real.log 2 * Real.log q := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ l2]; linarith
  calc √q * (1 + Real.log q) ≤ √q * (1 / Real.log 2 * Real.log q + Real.log q) := by gcongr
    _ = _ := by ring

end PolyaVinogradov
