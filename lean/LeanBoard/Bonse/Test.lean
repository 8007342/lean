import LeanBoard.Bonse.Inequality

/-!
# Tests for Bonse's inequality and the number 30

* `fails_one`, `fails_two`, `fails_three`: for `n = 1, 2, 3` the square is larger: 9 and 2, 25 and 6, 49 and 30.
* `holds_four`, `holds_five`: 210 and 121, 2310 and 169, computed and not taken from the theorem.
* `all_of_the_kind`: the positive numbers with the property are 1, 2, 3, 4, 6, 8, 12, 18, 24, 30.
* `zero_of_the_kind`: 0 has it too, for an empty reason (found by Codex).
* `thirty_numbers`: for 30 the numbers are 7, 11, 13, 17, 19, 23, 29.
* `sixty_fails`: 60 has the same prime factors as 30, but 49 is smaller than 60, has no common factor with it, and is
  not a prime.
-/

namespace LeanBoard.Bonse.Test

theorem fails_one : P 1 ^ 2 = 9 ∧ ∏ i ∈ Finset.range 1, P i = 2 := by
  simp [P, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]

theorem fails_two : P 2 ^ 2 = 25 ∧ ∏ i ∈ Finset.range 2, P i = 6 := by
  simp [P, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]

theorem fails_three : P 3 ^ 2 = 49 ∧ ∏ i ∈ Finset.range 3, P i = 30 := by
  simp [P, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
    Nat.nth_prime_three_eq_seven]

theorem holds_four : P 4 ^ 2 = 121 ∧ ∏ i ∈ Finset.range 4, P i = 210 := ⟨by rw [P4]; norm_num, prod_four⟩

theorem holds_five : P 5 ^ 2 = 169 ∧ ∏ i ∈ Finset.range 5, P i = 2310 :=
  ⟨by rw [P5]; norm_num, by rw [Finset.prod_range_succ, prod_four, P4]; norm_num⟩

theorem all_of_the_kind {n : ℕ} (hn : 1 ≤ n) : (∀ m, 1 < m → m < n → Nat.Coprime m n → m.Prime) ↔
    n ∈ ({1, 2, 3, 4, 6, 8, 12, 18, 24, 30} : Finset ℕ) := by
  have key : ∀ n ≤ 30, 1 ≤ n → ((∀ m < n, 1 < m → Nat.Coprime m n → m.Prime) ↔
      n ∈ ({1, 2, 3, 4, 6, 8, 12, 18, 24, 30} : Finset ℕ)) := by decide +kernel
  constructor
  · exact fun h => (key n (le_thirty h) hn).1 fun m h1 h2 => h m h2 h1
  · intro h m h1 h2
    have h30 : n ≤ 30 := by
      revert h
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (key n h30 hn).2 h m h2 h1

theorem zero_of_the_kind : ∀ m, 1 < m → m < 0 → Nat.Coprime m 0 → m.Prime := fun _ _ h => absurd h (Nat.not_lt_zero _)

theorem thirty_numbers : (Finset.range 30).filter (fun m => 1 < m ∧ Nat.Coprime m 30) =
    {7, 11, 13, 17, 19, 23, 29} := by
  decide

theorem sixty_fails : 49 < 60 ∧ Nat.Coprime 49 60 ∧ ¬ Nat.Prime 49 := by norm_num

end LeanBoard.Bonse.Test
