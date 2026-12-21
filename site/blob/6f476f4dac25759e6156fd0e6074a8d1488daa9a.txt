import LeanBoard.Defs.Erdos269
import LeanBoard.Proofs.Erdos269Infinite.Enum
import LeanBoard.Proofs.Erdos269Infinite.PartialLcm
import LeanBoard.Proofs.Erdos269Infinite.TailLcmTwo

/-!
The series converges.

Paper proof. Choose three elements `r < s < p` of the infinite set `P`, and `N` with `a_N = p`. By
`tail_lcm_two`, `1 / L_{N+1+j} ≤ r * s * p / (L_N * a_{N+j} ^ 2)`, and `a_{N+j} ≥ N + j ≥ j`; better,
`a_{N+j} ≥ j + 1`, since `a` is strictly increasing with `a_0 ≥ 1`. Compare with `∑ 1/(j+1)^2`, then
drop the first `N + 1` terms.

Mathlib: `Set.Infinite.exists_gt`, `Summable.of_nonneg_of_le`, `summable_nat_add_iff`,
`Real.summable_one_div_nat_pow`, `Summable.mul_left`, `StrictMono.le_apply`.
-/

namespace Erdos269

theorem summable_partialLcm (P : Set ℕ) (h : ∀ p ∈ P, p.Prime) (h_inf : P.Infinite) :
    Summable fun n => (1 : ℝ) / (partialLcm P n) := by
  obtain ⟨hmono, hmem, hall⟩ := a_enum P h h_inf
  obtain ⟨hpos, hdvd⟩ := partialLcm_pos_and_dvd P h h_inf
  obtain ⟨r, hr⟩ := h_inf.nonempty
  obtain ⟨s, hs, hrs⟩ := h_inf.exists_gt r
  obtain ⟨p, hp, hsp⟩ := h_inf.exists_gt s
  obtain ⟨N, hN⟩ := hall p ⟨(h p hp).pos, fun q hq hqp => by
    rw [(Nat.prime_dvd_prime_iff_eq hq (h p hp)).1 hqp]; exact hp⟩
  -- the tail bound from `tail_lcm_two`
  have hbound : ∀ j : ℕ, (1 : ℝ) / partialLcm P (N + 1 + j) ≤
      ((r * s * p : ℕ) / (partialLcm P N : ℝ)) * (1 / ((j : ℝ) + 1) ^ 2) := by
    intro j
    have hge : ∀ k, k + 1 ≤ a P k := by
      intro k
      induction k with
      | zero => exact (hmem 0).1
      | succ k ih =>
        have : a P k < a P (k + 1) := hmono (Nat.lt_succ_self k)
        omega
    have h1 := tail_lcm_two P h h_inf hr hs hp hrs.ne (hrs.trans hsp) hsp hN j
    have h2 : j + 1 ≤ a P (N + j) := by have := hge (N + j); omega
    have h3 : ((j : ℝ) + 1) ≤ (a P (N + j) : ℝ) := by exact_mod_cast h2
    have hL : (0 : ℝ) < partialLcm P N := by exact_mod_cast hpos N
    have hL' : (0 : ℝ) < partialLcm P (N + 1 + j) := by exact_mod_cast hpos _
    have h1' : (partialLcm P N : ℝ) * (a P (N + j) : ℝ) ^ 2 ≤
        (r * s * p : ℕ) * partialLcm P (N + 1 + j) := by exact_mod_cast h1
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [div_mul_div_comm, div_le_div_iff₀ hL' (by positivity)]
    calc (1 : ℝ) * ((partialLcm P N : ℝ) * ((j : ℝ) + 1) ^ 2)
        ≤ (partialLcm P N : ℝ) * (a P (N + j) : ℝ) ^ 2 := by
          rw [one_mul]; gcongr
      _ ≤ _ := h1'
      _ = _ := by ring
  have hsumm : Summable fun j : ℕ => (1 : ℝ) / partialLcm P (N + 1 + j) := by
    refine Summable.of_nonneg_of_le (fun j => ?_) hbound ?_
    · have := hpos (N + 1 + j)
      positivity
    · have h2 : Summable fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
        have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
        simpa [Nat.cast_add, Nat.cast_one] using this
      exact h2.mul_left _
  -- shift back
  have : Summable fun n => (1 : ℝ) / partialLcm P (n + (N + 1)) := by
    simpa [add_comm, add_left_comm, add_assoc] using hsumm
  exact (summable_nat_add_iff (N + 1)).1 this

end Erdos269
