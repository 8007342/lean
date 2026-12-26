import Mathlib

-- zero-no-prime-factors
example : (0 : ℕ).primeFactors = ∅ ∧ ∀ p : ℕ, p.Prime → p ∣ 0 := by simp

-- range-stops-before
example : Finset.range 3 = {0, 1, 2} := by decide

-- filter-keeps
example : ({1, 2, 3} : Finset ℕ).filter (fun x => x < 3) = {1, 2} := by decide

-- sum-before-divides
example (p n i : ℕ) : (¬ p ∣ n + i) = ¬ (p ∣ (n + i)) := rfl

-- for-all-in-nothing
example (P : ℕ → Prop) : ∀ i ∈ Finset.range 0, P i := by simp

-- sup-without-bound
example : (⨆ k : ℕ, k) = 0 ∧ (⨆ k : ℕ, (k : ℕ∞)) = ⊤ := by
  refine ⟨?_, by simpa using ENat.iSup_natCast⟩
  rw [iSup, Nat.sSup_of_not_bddAbove]; simpa using not_bddAbove_univ (α := ℕ)

-- naturals-from-zero
example : (0 : ℕ) + 1 = 1 ∧ ∀ n : ℕ, 0 ≤ n := by simp

-- infinity-is-more
example (m : ℕ) : (m : ℕ∞) < ⊤ := by simp

-- arrow-one-way
example : (False → False) ∧ (False → True) := by decide

-- natural-subtraction-stops-at-zero
example : (5 : ℕ) - 7 = 0 := by decide

-- natural-division-by-zero
example : (7 : ℕ) / 0 = 0 := by decide

-- nonsummable-series-is-zero
example : (∑' n : ℕ, (1 : ℝ)) = 0 := by simp

-- derivative-when-none-is-zero
example : deriv (|·|) (0 : ℝ) = 0 := by exact deriv_abs_zero

-- unbounded-real-supremum-is-zero
example : sSup (Set.univ : Set ℝ) = 0 := by simp

-- zero-to-zero-power
example : (0 : ℕ) ^ 0 = 1 := by simp
