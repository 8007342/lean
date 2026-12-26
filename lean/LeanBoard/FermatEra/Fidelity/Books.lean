import LeanBoard.FermatEra.Library.Books
import LeanBoard.FermatEra.Calibration.Four

/-!
# Fidelity checks for the Fermat-era library

Does each statement of `LeanBoard.FermatEra.Library` say what its book says? Lean cannot read the book, and an
equivalence with a Mathlib twin says nothing about a proved statement (any two true statements are equivalent). Three
checks do carry information, one namespace each:

- `nonvacuous`: the hypotheses can all hold at once, so the statement is not true for want of cases.
- `needed`: dropping one hypothesis makes the statement false, shown by a counterexample, as the book needs it too.
- `book`: the book's own example, or a classic one, follows from our statement.

What is left is for a person and the model judges (`plan/fermat-margin.md`): whether the statement is too weak, or
says something the book does not. `scripts/fidelity.lua` runs this file and prints a table.
-/

namespace LeanBoard.FermatEra.Fidelity

open LeanBoard.FermatEra.Library

/-! ## Infinite descent -/

namespace nonvacuous
theorem descent : ∃ P : ℕ → Prop, ∀ n, 0 < n → P n → ∃ m, 0 < m ∧ m < n ∧ P m := ⟨fun _ => False, by simp⟩
end nonvacuous

namespace needed
/-- Without `0 < n`: `P n := n = 0` descends vacuously, yet `P 0` holds. -/
theorem descent_pos : ¬ ∀ P : ℕ → Prop, (∀ n, 0 < n → P n → ∃ m, 0 < m ∧ m < n ∧ P m) → ∀ n, ¬ P n :=
  fun h => h (fun n => n = 0) (fun _ hn hP => by omega) 0 rfl
/-- Without `0 < m` in the step: every `n` descends to `0`, and `P := True` holds everywhere. -/
theorem descent_step_pos : ¬ ∀ P : ℕ → Prop, (∀ n, 0 < n → P n → ∃ m, m < n ∧ P m) → ∀ n, 0 < n → ¬ P n :=
  fun h => h (fun _ => True) (fun _ hn _ => ⟨0, hn, trivial⟩) 1 one_pos trivial
end needed

namespace book
/-- Fermat's own use, Observation XLV: no x⁴ − y⁴ is a square, by descent (`Calibration/Four.lean`). -/
theorem descent {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) : x ^ 4 - y ^ 4 ≠ z ^ 2 :=
  LeanBoard.FermatEra.Calibration.Four.not_fourth_sub_fourth_eq_sq hx hy hz
end book

/-! ## Euclid VII -/

namespace nonvacuous
theorem euclid_VII_30 : ∃ p a b : ℤ, Prime p ∧ p ∣ a * b := ⟨2, 2, 1, Int.prime_two, by decide⟩
theorem euclid_VII_31 : ∃ a : ℕ, a ≠ 1 := ⟨6, by decide⟩
theorem euclid_VII_2_reduce : ∃ a : ℤ, a ≠ 0 := ⟨1, one_ne_zero⟩
theorem euclid_VII_2_measure : ∃ a : ℤ, a ≠ 0 := ⟨1, one_ne_zero⟩
theorem euclid_VII_27 : ∃ a b : ℤ, Int.gcd a b = 1 := ⟨2, 3, by decide⟩
theorem coprime_mul_eq_sq : ∃ a b c : ℤ, Int.gcd a b = 1 ∧ a * b = c ^ 2 := ⟨4, 9, 6, by decide, by norm_num⟩
end nonvacuous

namespace needed
/-- Without `Prime p`: 4 measures 2 · 2 and neither 2. -/
theorem euclid_VII_30_prime : ¬ ∀ p a b : ℤ, p ∣ a * b → p ∣ a ∨ p ∣ b :=
  fun h => by rcases h 4 2 2 (by decide) with h | h <;> revert h <;> decide
/-- Without `p ∣ a · b`: 2 measures neither 1 nor 1. -/
theorem euclid_VII_30_dvd : ¬ ∀ p a b : ℤ, Prime p → p ∣ a ∨ p ∣ b :=
  fun h => by rcases h 2 1 1 Int.prime_two with h | h <;> revert h <;> decide
/-- Without `a ≠ 1`: 1 has no prime measure. -/
theorem euclid_VII_31_ne_one : ¬ ∀ a : ℕ, ∃ p, p.Prime ∧ p ∣ a :=
  fun h => by obtain ⟨p, hp, hd⟩ := h 1; exact hp.one_lt.ne' (Nat.dvd_one.mp hd)
/-- Without `a ≠ 0`: 0 and 0 cannot be divided into two numbers prime to one another. -/
theorem euclid_VII_2_reduce_ne_zero :
    ¬ ∀ a b : ℤ, ∃ g a' b', 0 < g ∧ a = g * a' ∧ b = g * b' ∧ Int.gcd a' b' = 1 := by
  intro h
  obtain ⟨g, a', b', hg, ha, hb, hc⟩ := h 0 0
  have h1 : a' = 0 := by rcases mul_eq_zero.mp ha.symm with h | h <;> [omega; exact h]
  have h2 : b' = 0 := by rcases mul_eq_zero.mp hb.symm with h | h <;> [omega; exact h]
  subst h1 h2; simp at hc
/-- Without `a ≠ 0`: 0 and 0 have no measure leaving two numbers prime to one another. -/
theorem euclid_VII_2_measure_ne_zero :
    ¬ ∀ a b : ℤ, ∃ (g : ℕ) (a' b' : ℤ), 0 < g ∧ Int.gcd a' b' = 1 ∧ a = a' * g ∧ b = b' * g := by
  intro h
  obtain ⟨g, a', b', hg, hc, ha, hb⟩ := h 0 0
  have hg' : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have h1 : a' = 0 := by rcases mul_eq_zero.mp ha.symm with h | h <;> [exact h; exact absurd h hg']
  have h2 : b' = 0 := by rcases mul_eq_zero.mp hb.symm with h | h <;> [exact h; exact absurd h hg']
  subst h1 h2; simp at hc
/-- Without `gcd a b = 1`: 2 and 2 are not prime to one another. -/
theorem euclid_VII_27_coprime : ¬ ∀ a b : ℤ, ∀ m n : ℕ, Int.gcd (a ^ m) (b ^ n) = 1 :=
  fun h => absurd (h 2 2 1 1) (by decide)
/-- Without `gcd a b = 1`: 2 · 8 = 4², and 2 is no square, nor minus one. -/
theorem coprime_mul_eq_sq_coprime : ¬ ∀ a b c : ℤ, a * b = c ^ 2 → ∃ d, a = d ^ 2 ∨ a = -d ^ 2 := by
  intro h
  obtain ⟨d, hd | hd⟩ := h 2 8 4 (by norm_num)
  · have : d.natAbs ^ 2 = 2 := by have := congrArg Int.natAbs hd; simp [Int.natAbs_pow] at this; omega
    have h3 : d.natAbs ≤ 1 := by nlinarith
    interval_cases d.natAbs <;> simp_all
  · nlinarith [sq_nonneg d]
/-- Without `a · b = c²`: 2 and 3 are prime to one another, and 2 is no square, nor minus one. -/
theorem coprime_mul_eq_sq_square : ¬ ∀ a b : ℤ, Int.gcd a b = 1 → ∃ d, a = d ^ 2 ∨ a = -d ^ 2 := by
  intro h
  obtain ⟨d, hd | hd⟩ := h 2 3 (by decide)
  · have : d.natAbs ^ 2 = 2 := by have := congrArg Int.natAbs hd; simp [Int.natAbs_pow] at this; omega
    have h3 : d.natAbs ≤ 1 := by nlinarith
    interval_cases d.natAbs <;> simp_all
  · nlinarith [sq_nonneg d]
end needed

namespace book
/-- VII.30 on the numbers: 3 measures 6 · 5 = 30, and so measures 6. -/
theorem euclid_VII_30 : (3 : ℤ) ∣ 6 ∨ (3 : ℤ) ∣ 5 := Library.euclid_VII_30 Int.prime_three (by decide)
/-- VII.2 on 12 and 18: measure 6, leaving 2 and 3. -/
theorem euclid_VII_2_reduce : ∃ g a' b' : ℤ, 0 < g ∧ (12 : ℤ) = g * a' ∧ (18 : ℤ) = g * b' ∧ Int.gcd a' b' = 1 :=
  Library.euclid_VII_2_reduce (by norm_num)
/-- VII.2 on 12 and 18 again, the measure as a whole number: 6, leaving 2 and 3. -/
theorem euclid_VII_2_measure : ∃ (g : ℕ) (a' b' : ℤ), 0 < g ∧ Int.gcd a' b' = 1 ∧ (12 : ℤ) = a' * g ∧ (18 : ℤ) = b' * g :=
  Library.euclid_VII_2_measure (by norm_num)
/-- VII.31 on 91: some prime measures it (7). -/
theorem euclid_VII_31 : ∃ p, p.Prime ∧ p ∣ 91 := Library.euclid_VII_31 (by norm_num)
/-- VII.27 on 2 and 3: their square and cube, 4 and 27, are prime to one another. -/
theorem euclid_VII_27 : Int.gcd ((2 : ℤ) ^ 2) ((3 : ℤ) ^ 3) = 1 := Library.euclid_VII_27 2 3 (by decide)
/-- The square 36 = 4 · 9 of numbers prime to one another: 4 is a square. -/
theorem coprime_mul_eq_sq : ∃ d : ℤ, (4 : ℤ) = d ^ 2 ∨ (4 : ℤ) = -d ^ 2 :=
  Library.coprime_mul_eq_sq (by decide) (by norm_num : (4 : ℤ) * 9 = 6 ^ 2)
end book

/-! ## Euclid IX -/

namespace book
/-- IX.20: a prime beyond 100. -/
theorem euclid_IX_20 : ∃ p, 100 ≤ p ∧ p.Prime := Library.euclid_IX_20 100
theorem even_or_odd : (7 : ℤ) % 2 = 0 ∨ (7 : ℤ) % 2 = 1 := Library.even_or_odd 7
end book

/-! ## Right triangles -/

namespace book
/-- Euclid X, lemma 1 before 29, from 2 and 1: the triangle 3, 4, 5. -/
theorem euclid_X_29_lemma : ∃ m n : ℤ, (3 : ℤ) = m ^ 2 - n ^ 2 ∧ (4 : ℤ) = 2 * m * n ∧ (5 : ℤ) = m ^ 2 + n ^ 2 ∧
    (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 :=
  ⟨2, 1, by norm_num, by norm_num, by norm_num, Library.euclid_X_29_lemma 2 1⟩
/-- The triangle 5, 12, 13 comes from two numbers (they are 3 and 2). -/
theorem right_triangle_from_two_numbers : ∃ m n : ℤ, (5 : ℤ) = m ^ 2 - n ^ 2 ∧ (12 : ℤ) = 2 * m * n ∧ (13 : ℤ) = m ^ 2 + n ^ 2 := by
  obtain ⟨m, n, h1, h2, h3, -⟩ := Library.right_triangle_from_two_numbers (x := 5) (y := 12) (z := 13)
    (by norm_num) (by decide) (by decide) (by norm_num)
  exact ⟨m, n, h1, h2, h3⟩
end book

namespace nonvacuous
theorem right_triangle_from_two_numbers :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 = z ^ 2 ∧ Int.gcd x y = 1 ∧ x % 2 = 1 ∧ 0 < z := ⟨3, 4, 5, by norm_num, by decide, by decide, by norm_num⟩
end nonvacuous

namespace needed
/-- The conclusion, as a proposition, to drop hypotheses from. -/
def FromTwo (x y z : ℤ) : Prop := ∃ m n, x = m ^ 2 - n ^ 2 ∧ y = 2 * m * n ∧ z = m ^ 2 + n ^ 2

/-- Without `gcd x y = 1`: 9, 12, 15 is a right triangle and does not come from two numbers (2mn = 12 and
m² + n² = 15 give (m + n)² = 27). -/
theorem right_triangle_from_two_numbers_coprime : ¬ ∀ x y z : ℤ, x ^ 2 + y ^ 2 = z ^ 2 → x % 2 = 1 → 0 < z → FromTwo x y z := by
  intro h
  obtain ⟨m, n, -, h2, h3⟩ := h 9 12 15 (by norm_num) (by decide) (by norm_num)
  have hs : (m + n) ^ 2 = 27 := by nlinarith
  have hb : (m + n).natAbs ^ 2 = 27 := by have := congrArg Int.natAbs hs; simp [Int.natAbs_pow] at this; omega
  have : (m + n).natAbs ≤ 6 := by nlinarith
  interval_cases (m + n).natAbs <;> omega
/-- Without `x` odd: 4, 3, 5 has 2mn = 3, which is odd. -/
theorem right_triangle_from_two_numbers_odd : ¬ ∀ x y z : ℤ, x ^ 2 + y ^ 2 = z ^ 2 → Int.gcd x y = 1 → 0 < z → FromTwo x y z := by
  intro h
  obtain ⟨m, n, -, h2, -⟩ := h 4 3 5 (by norm_num) (by decide) (by norm_num)
  have : (3 : ℤ) = 2 * (m * n) := by rw [h2]; ring
  omega
/-- Without `0 < z`: 3, 4, −5, and m² + n² is never negative. -/
theorem right_triangle_from_two_numbers_pos : ¬ ∀ x y z : ℤ, x ^ 2 + y ^ 2 = z ^ 2 → Int.gcd x y = 1 → x % 2 = 1 → FromTwo x y z := by
  intro h
  obtain ⟨m, n, -, -, h3⟩ := h 3 4 (-5) (by norm_num) (by decide) (by decide)
  nlinarith [sq_nonneg m, sq_nonneg n]
/-- Without `x² + y² = z²`: 3, 4, 1 would need 2mn = 4 and m² + n² = 1, but m² + n² ≥ 2|mn| = 4. -/
theorem right_triangle_from_two_numbers_pyth :
    ¬ ∀ x y z : ℤ, Int.gcd x y = 1 → x % 2 = 1 → 0 < z → FromTwo x y z := by
  intro h
  obtain ⟨m, n, -, h2, h3⟩ := h 3 4 1 (by decide) (by decide) (by norm_num)
  nlinarith [sq_nonneg (m - n)]
end needed

/-! ### Euclid's prime, division with remainder, odd powers (added for trial 2) -/

/-- 2 is no cube: the cubes near it are -1, 0, 1 and 8. -/
theorem two_ne_cube (d : ℤ) : (2 : ℤ) ≠ d ^ 3 := by
  intro h
  have h1 : d ≤ 1 := by nlinarith [sq_nonneg (d - 1), sq_nonneg (d + 1), sq_nonneg d]
  have h2 : 1 ≤ d := by nlinarith [sq_nonneg (d - 1), sq_nonneg (d + 1), sq_nonneg d]
  have : d = 1 := le_antisymm h1 h2
  subst this; norm_num at h

namespace nonvacuous
theorem euclid_VII_30_e : ∃ (p : ℕ) (a b : ℤ), Library.EPrime p ∧ (p : ℤ) ∣ a * b :=
  ⟨2, 2, 1, (Library.ePrime_iff 2).mpr Nat.prime_two, by decide⟩
theorem euclid_VII_31_e : ∃ a : ℕ, a ≠ 1 := ⟨91, by decide⟩
theorem euclid_VII_1_division : ∃ b : ℤ, 0 < b := ⟨5, by decide⟩
theorem coprime_mul_eq_pow_odd : ∃ (a b c : ℤ) (k : ℕ), Int.gcd a b = 1 ∧ Odd k ∧ a * b = c ^ k :=
  ⟨8, 27, 6, 3, by decide, by decide, by norm_num⟩
end nonvacuous

namespace needed
/-- Without the prime: 6 measures 2 · 3 and neither. -/
theorem euclid_VII_30_e_prime : ¬ ∀ (p : ℕ) (a b : ℤ), (p : ℤ) ∣ a * b → (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  intro h
  have := h 6 2 3 (by decide)
  revert this; decide
/-- Without the measuring: 2 measures neither 1 nor 1. -/
theorem euclid_VII_30_e_dvd : ¬ ∀ (p : ℕ) (a b : ℤ), Library.EPrime p → (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  intro h
  have := h 2 1 1 ((Library.ePrime_iff 2).mpr Nat.prime_two)
  revert this; decide
/-- Without `a ≠ 1`: no prime measures the unit. -/
theorem euclid_VII_31_e_ne : ¬ ∀ a : ℕ, ∃ p, Library.EPrime p ∧ p ∣ a := by
  intro h
  obtain ⟨p, ⟨h1, -⟩, hd⟩ := h 1
  have := Nat.le_of_dvd one_pos hd
  omega
/-- Without a positive divisor: dividing by 0 leaves no remainder below 0. -/
theorem euclid_VII_1_division_pos : ¬ ∀ a b : ℤ, ∃ q r, a = b * q + r ∧ 0 ≤ r ∧ r < b := by
  intro h
  obtain ⟨q, r, -, h1, h2⟩ := h 1 0
  omega
/-- Without coprimality: 2 · 4 = 2³, and 2 is no cube. -/
theorem coprime_mul_eq_pow_odd_gcd :
    ¬ ∀ (a b c : ℤ) (k : ℕ), Odd k → a * b = c ^ k → ∃ d, a = d ^ k := by
  intro h
  obtain ⟨d, hd⟩ := h 2 4 2 3 (by decide) (by norm_num)
  exact two_ne_cube d hd
/-- Without the odd power: (-1)(-1) = 1², and -1 is no square. -/
theorem coprime_mul_eq_pow_odd_odd :
    ¬ ∀ (a b c : ℤ) (k : ℕ), Int.gcd a b = 1 → a * b = c ^ k → ∃ d, a = d ^ k := by
  intro h
  obtain ⟨d, hd⟩ := h (-1) (-1) 1 2 (by decide) (by norm_num)
  nlinarith [sq_nonneg d]
/-- Without the product being a power: 2 and 1 are prime to one another, and 2 is no cube. -/
theorem coprime_mul_eq_pow_odd_eq :
    ¬ ∀ (a b c : ℤ) (k : ℕ), Int.gcd a b = 1 → Odd k → ∃ d, a = d ^ k := by
  intro h
  obtain ⟨d, hd⟩ := h 2 1 0 3 (by decide) (by decide)
  exact two_ne_cube d hd
end needed

namespace book
/-- Euclid's prime is Mathlib's: 7 is one. -/
theorem ePrime_iff : Library.EPrime 7 := (Library.ePrime_iff 7).mpr (by norm_num)
/-- VII.30 with Euclid's prime: 3 measures 6 · 5, and so 6 or 5. -/
theorem euclid_VII_30_e : ((3 : ℕ) : ℤ) ∣ 6 ∨ ((3 : ℕ) : ℤ) ∣ 5 :=
  Library.euclid_VII_30_e ((Library.ePrime_iff 3).mpr Nat.prime_three) (by decide)
/-- VII.31 with Euclid's prime: some prime measures 91 (it is 7 or 13). -/
theorem euclid_VII_31_e : ∃ p, Library.EPrime p ∧ p ∣ 91 := Library.euclid_VII_31_e (by decide)
/-- IX.20 with Euclid's prime: a prime beyond 100. -/
theorem euclid_IX_20_e : ∃ p, 100 ≤ p ∧ Library.EPrime p := Library.euclid_IX_20_e 100
/-- VII.1: 17 is 5 taken 3 times, and 2 left. -/
theorem euclid_VII_1_division : ∃ q r : ℤ, 17 = 5 * q + r ∧ 0 ≤ r ∧ r < 5 :=
  Library.euclid_VII_1_division 17 (by norm_num)
/-- 8 · 27 = 6³ with 8 and 27 prime to one another, so 8 is a cube. -/
theorem coprime_mul_eq_pow_odd : ∃ d : ℤ, 8 = d ^ 3 :=
  Library.coprime_mul_eq_pow_odd (by decide) (by decide) (show (8 : ℤ) * 27 = 6 ^ 3 by norm_num)
end book

/-! ## Fermat's own claims (trial 3) -/

namespace nonvacuous
theorem fermat_1640_little : ∃ (q : ℕ) (a : ℤ), Library.EPrime q ∧ ¬ (q : ℤ) ∣ a :=
  ⟨3, 2, (Library.ePrime_iff 3).mpr Nat.prime_three, by decide⟩
theorem fermat_1654_square_and_triple : ∃ q : ℕ, Library.EPrime q ∧ q % 3 = 1 :=
  ⟨7, (Library.ePrime_iff 7).mpr (by norm_num), by decide⟩
end nonvacuous

namespace needed
/-- Without the prime: 4 does not measure 2, nor 2³ − 1 = 7. -/
theorem fermat_1640_little_prime : ¬ ∀ (q : ℕ) (a : ℤ), ¬ (q : ℤ) ∣ a → (q : ℤ) ∣ a ^ (q - 1) - 1 := by
  intro h
  have := h 4 2 (by decide)
  revert this; decide
/-- Without `q ∤ a`: 2 does not measure 2¹ − 1 = 1. -/
theorem fermat_1640_little_dvd : ¬ ∀ (q : ℕ) (a : ℤ), Library.EPrime q → (q : ℤ) ∣ a ^ (q - 1) - 1 := by
  intro h
  have := h 2 2 ((Library.ePrime_iff 2).mpr Nat.prime_two)
  revert this; decide
/-- Without the prime: 10 = 3 · 3 + 1 is no square and triple of a square. -/
theorem fermat_1654_square_and_triple_prime : ¬ ∀ q : ℕ, q % 3 = 1 → ∃ c d : ℤ, (q : ℤ) = c ^ 2 + 3 * d ^ 2 := by
  intro h
  obtain ⟨c, d, hcd⟩ := h 10 (by decide)
  push_cast at hcd
  have h1 : c ≤ 3 := by nlinarith [sq_nonneg d]
  have h2 : -3 ≤ c := by nlinarith [sq_nonneg d]
  have h3 : d ≤ 1 := by nlinarith [sq_nonneg c]
  have h4 : -1 ≤ d := by nlinarith [sq_nonneg c]
  interval_cases c <;> interval_cases d <;> norm_num at hcd
/-- Without `q % 3 = 1`: the prime 2 is no square and triple of a square. -/
theorem fermat_1654_square_and_triple_mod :
    ¬ ∀ q : ℕ, Library.EPrime q → ∃ c d : ℤ, (q : ℤ) = c ^ 2 + 3 * d ^ 2 := by
  intro h
  obtain ⟨c, d, hcd⟩ := h 2 ((Library.ePrime_iff 2).mpr Nat.prime_two)
  push_cast at hcd
  have h1 : c ≤ 1 := by nlinarith [sq_nonneg d]
  have h2 : -1 ≤ c := by nlinarith [sq_nonneg d]
  have h3 : d ≤ 0 := by nlinarith [sq_nonneg c]
  have h4 : 0 ≤ d := by nlinarith [sq_nonneg c]
  interval_cases c <;> interval_cases d <;> norm_num at hcd
end needed

namespace book
/-- 13 measures 2¹² − 1 = 4095. -/
theorem fermat_1640_little : ((13 : ℕ) : ℤ) ∣ 2 ^ 12 - 1 :=
  Library.fermat_1640_little ((Library.ePrime_iff 13).mpr (by norm_num)) (by decide)
/-- 37 is a square and the triple of a square (25 + 3 · 4). -/
theorem fermat_1654_square_and_triple : ∃ c d : ℤ, ((37 : ℕ) : ℤ) = c ^ 2 + 3 * d ^ 2 :=
  Library.fermat_1654_square_and_triple ((Library.ePrime_iff 37).mpr (by norm_num)) (by decide)
end book

end LeanBoard.FermatEra.Fidelity
