import Mathlib

open Finset

namespace PolyaVinogradov

/-- Adding `1/v + 1/(q-v)` over the non-zero residues gives at most `2 (1 + log q)`. -/
theorem sum_one_div_val_le {q : ℕ} [NeZero q] :
    ∑ a : ZMod q with a ≠ 0, (1 / (a.val : ℝ) + 1 / ((q : ℝ) - a.val)) ≤ 2 * (1 + Real.log q) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have move : ∑ a : ZMod q with a ≠ 0, (1 / (a.val : ℝ) + 1 / ((q : ℝ) - a.val)) =
      ∑ v ∈ Ico 1 q, (1 / (v : ℝ) + 1 / ((q : ℝ) - v)) := by
    refine sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
    · intro a ha
      have := (ZMod.val_ne_zero a).2 (mem_filter.1 ha).2
      exact mem_Ico.2 ⟨by omega, ZMod.val_lt a⟩
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro v hv
      obtain ⟨h1, h2⟩ := mem_Ico.1 hv
      have e : ((v : ZMod q)).val = v := ZMod.val_cast_of_lt h2
      refine ⟨v, mem_filter.2 ⟨mem_univ _, fun h => ?_⟩, e⟩
      rw [h, ZMod.val_zero] at e
      omega
    · intro a _; rfl
  have har : ∑ v ∈ Ico 1 q, 1 / (v : ℝ) ≤ 1 + Real.log q := by
    have h := harmonic_le_one_add_log (q - 1)
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    have e : Icc 1 (q - 1) = Ico 1 q := by ext; simp; omega
    rw [e] at h
    simp_rw [one_div]
    refine h.trans ?_
    rcases Nat.eq_or_lt_of_le hq with h1 | h1
    · simp [← h1]
    · have : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
      have h3 : ((q - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q 1
      gcongr
  have refl : ∑ v ∈ Ico 1 q, 1 / ((q : ℝ) - v) = ∑ v ∈ Ico 1 q, 1 / (v : ℝ) := by
    refine sum_bij' (fun v _ => q - v) (fun v _ => q - v) ?_ ?_ ?_ ?_ ?_
    · intro v hv; have := mem_Ico.1 hv; exact mem_Ico.2 ⟨by omega, by omega⟩
    · intro v hv; have := mem_Ico.1 hv; exact mem_Ico.2 ⟨by omega, by omega⟩
    · intro v hv; have := mem_Ico.1 hv; omega
    · intro v hv; have := mem_Ico.1 hv; omega
    · intro v hv
      have := mem_Ico.1 hv
      rw [Nat.cast_sub this.2.le]
  rw [move, sum_add_distrib, refl]
  linarith

end PolyaVinogradov
