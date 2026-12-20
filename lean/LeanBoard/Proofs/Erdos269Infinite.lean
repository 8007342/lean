import LeanBoard.Defs.Erdos269
import LeanBoard.Proofs.Erdos269Infinite.Enum
import LeanBoard.Proofs.Erdos269Infinite.PartialLcm
import LeanBoard.Proofs.Erdos269Infinite.TailLcmOne
import LeanBoard.Proofs.Erdos269Infinite.TailLcmTwo
import LeanBoard.Proofs.Erdos269Infinite.SummableLcm
import LeanBoard.Proofs.Erdos269Infinite.IrrationalCriterion
import LeanBoard.Proofs.Erdos269Infinite.TailBound
import LeanBoard.Proofs.Erdos269Infinite.GoodPrime

/-!
Assembly. Write `L_n = partialLcm P n`. If the sum were rational with denominator `B`, then for every
`N` the positive number `B * ∑_{n > N} L_N / L_n` would be an integer. We make it less than `1` by
stopping just before a well-chosen prime `p = a_N` of `P`: the next terms each have the new factor
`1/p`, and few smooth numbers come before the next prime of `P` adds a second new factor.
-/

namespace Erdos269

/-- The tail after a well-chosen prime of `P` is as small as we like. -/
private theorem small_tail (P : Set ℕ) (h : ∀ p ∈ P, p.Prime) (h_inf : P.Infinite)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N, (partialLcm P N : ℝ) * ∑' j, (1 : ℝ) / partialLcm P (N + 1 + j) < ε := by
  classical
  obtain ⟨hmono, hsm, hsurj⟩ := a_enum P h h_inf
  obtain ⟨hpos, hdvd⟩ := partialLcm_pos_and_dvd P h h_inf
  obtain ⟨r, hr, -⟩ := h_inf.exists_gt 0
  obtain ⟨s, hs, hrs⟩ := h_inf.exists_gt r
  -- the cutoff `C`, chosen so that `2 r s / C < ε / 4`
  obtain ⟨C, hC⟩ := exists_nat_gt (8 * ((r : ℝ) * s) / ε)
  have hC0 : (0 : ℝ) < C := lt_of_le_of_lt (by positivity) hC
  obtain ⟨Y, hY⟩ := exists_nat_gt (4 * (C : ℝ) / ε)
  obtain ⟨p, hp, p', hp', hX, hpp, hcard⟩ :=
    exists_good_prime P h_inf (ε / 4) (by positivity) C (max (s + 1) Y)
  have hsp : s < p := lt_of_lt_of_le (Nat.lt_succ_self s) ((le_max_left _ _).trans hX)
  have hYp : (Y : ℝ) ≤ p := by exact_mod_cast (le_max_right _ _).trans hX
  have hp0 : 0 < p := (h p hp).pos
  have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hpp0 : (0 : ℝ) < p' := by exact_mod_cast (h p' hp').pos
  have hpsm : HasPrimeFactorsIn P p :=
    ⟨hp0, fun q hq hd => by rwa [(Nat.prime_dvd_prime_iff_eq hq (h p hp)).mp hd]⟩
  obtain ⟨N, hN⟩ := hsurj p hpsm
  refine ⟨N, ?_⟩
  have hLN : (0 : ℝ) < partialLcm P N := by exact_mod_cast hpos N
  have hL : ∀ j, (0 : ℝ) < partialLcm P (N + 1 + j) := fun j => by exact_mod_cast hpos _
  have key : ∑' j, (partialLcm P N : ℝ) * (1 / partialLcm P (N + 1 + j)) ≤
      ε / 4 + C / p + 2 * ((r : ℝ) * s) / C := by
    refine tail_bound (HasPrimeFactorsIn P) (fun j => a P (N + j)) _ p p' C ((r : ℝ) * s) (ε / 4)
      (fun i j hij => hmono (by omega)) (fun j => hsm _) hp0 (by simp [hN]) hpp.le
      (by exact_mod_cast hC0) (by positivity) (fun j => by have := hL j; positivity) ?_ ?_ ?_ ?_
    · intro j
      have := Nat.le_of_dvd (hpos _) (tail_lcm_one P h h_inf hp hN j).1
      have h' : (p : ℝ) * partialLcm P N ≤ partialLcm P (N + 1 + j) := by exact_mod_cast this
      rw [mul_one_div, div_le_div_iff₀ (hL j) hp0']
      linarith
    · intro j hj
      have := Nat.le_of_dvd (hpos _) ((tail_lcm_one P h h_inf hp hN j).2 p' hp' hpp hj)
      have h' : (p : ℝ) * p' * partialLcm P N ≤ partialLcm P (N + 1 + j) := by exact_mod_cast this
      rw [mul_one_div, div_le_div_iff₀ (hL j) (by positivity)]
      linarith
    · intro j
      have := tail_lcm_two P h h_inf hr hs hp hrs.ne (hrs.trans hsp) hsp hN j
      have h' : (partialLcm P N : ℝ) * (a P (N + j) : ℝ) ^ 2 ≤
          r * s * p * partialLcm P (N + 1 + j) := by exact_mod_cast this
      have ha : (0 : ℝ) < a P (N + j) := by exact_mod_cast (hsm (N + j)).1
      rw [mul_one_div, div_le_div_iff₀ (hL j) (by positivity)]
      linarith
    · convert hcard
  rw [tsum_mul_left] at key
  have e1 : (C : ℝ) / p < ε / 4 := by
    rw [div_lt_iff₀ hε] at hY
    rw [div_lt_iff₀ hp0']
    nlinarith
  have e2 : 2 * ((r : ℝ) * s) / C < ε / 4 + ε / 8 := by
    rw [div_lt_iff₀ hε] at hC
    rw [div_lt_iff₀ hC0]
    nlinarith
  linarith

/-- If the set of primes $P$ is infinite, the sum is irrational. -/
theorem erdos_269.variants.infinite (P : Set ℕ) (h : ∀ p ∈ P, p.Prime) (h_inf : P.Infinite) :
    Irrational (series P) := by
  obtain ⟨hpos, hdvd⟩ := partialLcm_pos_and_dvd P h h_inf
  exact irrational_of_small_tails (partialLcm P) hpos hdvd (summable_partialLcm P h h_inf)
    (small_tail P h h_inf)

end Erdos269
