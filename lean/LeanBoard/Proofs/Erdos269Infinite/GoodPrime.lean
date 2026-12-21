import LeanBoard.Defs.Erdos269
import LeanBoard.Proofs.Erdos269Infinite.LacunarySummable
import LeanBoard.Proofs.Erdos269Infinite.SmoothCount
import LeanBoard.Proofs.Erdos269Infinite.SmallProduct

/-!
There are arbitrarily late `p < p'` in `P` with few smooth numbers in `[p, min p' (C p))`.
This is the step that handles dense and sparse `P` at once.

Paper proof. Suppose not: for some `ε, C, X`, every pair `p < p'` in `P` with `p ≥ X` has more than
`ε * p` smooth numbers in `[p, min p' (C p))`. That interval has at most `p' - p` members, so
`p' > (1 + ε) * p`. By `summable_of_lacunary`, `∑_{p ∈ P} 1/p < ∞`. If `C = 0` the interval is empty
and the count `0` is not above `ε * p`: done. Otherwise `exists_small_product` with `δ = ε / (2 C)`
and `smooth_count_le` with `x = C * p` give at most `ε * p / 2 + ∏ q` smooth numbers below `C * p`.
Take `p ∈ P` with `p ≥ X` and `p ≥ 2 * ∏ q / ε`, and any larger `p' ∈ P`: contradiction.

Mathlib: `Set.Infinite.exists_gt`, `Nat.card_Ico`, `Finset.card_filter_le`, `Finset.card_le_card`,
`exists_nat_gt`.
-/

namespace Erdos269

open scoped Classical in

theorem exists_good_prime (P : Set ℕ) (h_inf : P.Infinite) (ε : ℝ) (hε : 0 < ε) (C X : ℕ) :
    ∃ p ∈ P, ∃ p' ∈ P, X ≤ p ∧ p < p' ∧
      (((Finset.Ico p (min p' (C * p))).filter (HasPrimeFactorsIn P)).card : ℝ) ≤ ε * p := by
  by_contra hcon
  push Not at hcon
  -- hcon : every pair `p < p'` in `P` with `X ≤ p` has more than `ε * p` smooth numbers
  -- Step 1: the interval has at most `p' - p` members, so `P` is lacunary
  have hlac : ∀ p ∈ P, ∀ p' ∈ P, X ≤ p → p < p' → (1 + ε) * (p : ℝ) ≤ p' := by
    intro p hp p' hp' hX hlt
    have h1 := hcon p hp p' hp' hX hlt
    have h2 : ((Finset.Ico p (min p' (C * p))).filter (HasPrimeFactorsIn P)).card ≤ p' - p := by
      calc _ ≤ (Finset.Ico p (min p' (C * p))).card := Finset.card_filter_le _ _
        _ = min p' (C * p) - p := Nat.card_Ico _ _
        _ ≤ p' - p := Nat.sub_le_sub_right (min_le_left _ _) _
    have h3 : (((Finset.Ico p (min p' (C * p))).filter (HasPrimeFactorsIn P)).card : ℝ) ≤ (p' : ℝ) - p := by
      have := (Nat.cast_le (α := ℝ)).2 h2
      rwa [Nat.cast_sub hlt.le] at this
    linarith
  have hsum : Summable (P.indicator fun n : ℕ => (1 : ℝ) / n) := summable_of_lacunary P ε hε X hlac
  -- Step 2: `C = 0` is immediate
  rcases Nat.eq_zero_or_pos C with hC | hC
  · obtain ⟨p, hp, hXp⟩ := h_inf.exists_gt X
    obtain ⟨p', hp', hpp'⟩ := h_inf.exists_gt p
    have := hcon p hp p' hp' hXp.le hpp'
    subst hC
    simp at this
    have : (0 : ℝ) < ε * p := by
      have : (0 : ℝ) < p := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le X) hXp)
      positivity
    linarith
  -- Step 3: a finite set `F` of primes outside `P` with a small product
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  obtain ⟨F, hF, hprod⟩ := exists_small_product P hsum (ε / (2 * C)) (by positivity)
  set Qr : ℝ := ∏ q ∈ F, (q : ℝ) with hQr
  -- Step 4: choose `p ∈ P` large and any larger `p'`
  obtain ⟨p, hp, hpbig⟩ := h_inf.exists_gt (max X ⌈2 * Qr / ε⌉₊)
  obtain ⟨p', hp', hpp'⟩ := h_inf.exists_gt p
  have hXp : X ≤ p := le_trans (le_max_left _ _) hpbig.le
  have hQp : 2 * Qr / ε ≤ p := by
    have := le_trans (le_max_right _ _) hpbig.le
    exact (Nat.ceil_le.1 this)
  have hlow := hcon p hp p' hp' hXp hpp'
  -- Step 5: smooth numbers in the interval are among those below `C * p`
  have hsub : (Finset.Ico p (min p' (C * p))).filter (HasPrimeFactorsIn P) ⊆
      (Finset.range (C * p)).filter (HasPrimeFactorsIn P) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Ico] at hm
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_lt_of_le hm.1.2 (min_le_right _ _), hm.2⟩
  -- Step 6: combine `smooth_count_le` with the choice of `p`
  have hbound : (((Finset.range (C * p)).filter (HasPrimeFactorsIn P)).card : ℝ) ≤ ε * p := by
    have h1 := smooth_count_le P F hF (C * p)
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have h2 : ((C * p : ℕ) : ℝ) * ∏ q ∈ F, (1 - 1 / (q : ℝ)) ≤ (C * p : ℝ) * (ε / (2 * C)) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hprod.le (by positivity)
    have h3 : (C * p : ℝ) * (ε / (2 * C)) = ε * p / 2 := by field_simp
    have h4 : Qr ≤ ε * p / 2 := by
      rw [div_le_iff₀ hε] at hQp
      linarith
    linarith
  have := (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card hsub)
  linarith

end Erdos269
