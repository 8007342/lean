import Mathlib

/-!
# The Fermat-era library: what the books of 1637 say about whole numbers

Each theorem below is a statement that Fermat could read, written in Lean as close to the book as Lean allows, with its
source. A proof under the allowlist (`lean/FermatEra/allowlist.txt`, `leaf LeanBoard.FermatEra.Library.`) may use these
statements; the checker (`lua scripts/era_check.lua`) does not look inside them. **So the trust is in the statements**:
a person reads each against its source (`research/lean/fermat-era-library.md`). The proofs here use any of Mathlib.

Numbers are integers (`ℤ`), as in the rest of the project; a book's "number" is a positive integer, and each statement
says so where it matters. Plan: `plan/fermat-margin.md`, part 2.
-/

namespace LeanBoard.FermatEra.Library

/-! ## Infinite descent -/

/-- **Descent** (Fermat, Observation XLV, Œuvres I pp. 340–341: "non possunt dari infiniti in integris illo
minores"; the method of Euclid VII.31, stated nowhere before 1637 as a principle): if every positive whole
number with a property gives a smaller positive whole number with it, no positive whole number has it. -/
theorem descent (P : ℕ → Prop) (h : ∀ n, 0 < n → P n → ∃ m, 0 < m ∧ m < n ∧ P m) : ∀ n, 0 < n → ¬ P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hP
    obtain ⟨m, hm0, hmn, hm⟩ := h n hn hP
    exact ih m hmn hm0 hm

/-! ## Euclid, book VII: primes and numbers prime to one another -/

/-- **Euclid VII.30**: if a prime measures the product of two numbers, it measures one of them. -/
theorem euclid_VII_30 {p a b : ℤ} (hp : Prime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  hp.dvd_or_dvd h

/-- **Euclid VII.31**: every number greater than one is measured by some prime. -/
theorem euclid_VII_31 {a : ℕ} (ha : a ≠ 1) : ∃ p, p.Prime ∧ p ∣ a :=
  Nat.exists_prime_and_dvd ha

/-- Common measure (**Euclid VII.2**, with the greatest common measure written `Int.gcd`): dividing two numbers, not
both zero, by their greatest common measure leaves two numbers prime to one another. -/
theorem euclid_VII_2_reduce {a b : ℤ} (h : a ≠ 0) :
    ∃ g a' b', 0 < g ∧ a = g * a' ∧ b = g * b' ∧ Int.gcd a' b' = 1 := by
  obtain ⟨g, a', b', hg, hc, ha, hb⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left b h)
  exact ⟨g, a', b', by exact_mod_cast hg, ha.trans (mul_comm _ _), hb.trans (mul_comm _ _), hc⟩

/-- **Euclid VII.2**, the measure as a whole number: two numbers, the first not zero, have a greatest common measure
`g > 0`, and dividing both by it leaves two numbers prime to one another. -/
theorem euclid_VII_2_measure {a b : ℤ} (h : a ≠ 0) :
    ∃ (g : ℕ) (a' b' : ℤ), 0 < g ∧ Int.gcd a' b' = 1 ∧ a = a' * g ∧ b = b' * g :=
  Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left b h)

/-- **Euclid VII.27** (squares and cubes of numbers prime to one another are prime to one another), for every
power by the same argument (VII.24 to VII.26). -/
theorem euclid_VII_27 {a b : ℤ} (m n : ℕ) (h : Int.gcd a b = 1) : Int.gcd (a ^ m) (b ^ n) = 1 :=
  Int.isCoprime_iff_gcd_eq_one.mp ((Int.isCoprime_iff_gcd_eq_one.mpr h).pow)

/-- If two numbers prime to one another multiply to a square, each is a square, up to sign. **Not a proposition of
Euclid**: it follows from IX.2 (they are similar plane numbers), VIII.1 and the Porism to VIII.2. -/
theorem coprime_mul_eq_sq {a b c : ℤ} (h : Int.gcd a b = 1) (heq : a * b = c ^ 2) :
    ∃ d, a = d ^ 2 ∨ a = -d ^ 2 :=
  Int.sq_of_gcd_eq_one h heq

/-! ## Euclid, book IX: even and odd -/

/-- Every number is even or odd (Euclid VII, definitions 6 and 7; the rules for them are IX.21 to IX.34). -/
theorem even_or_odd (a : ℤ) : a % 2 = 0 ∨ a % 2 = 1 := Int.emod_two_eq_zero_or_one a

/-- **Euclid IX.20**: there are more primes than any given multitude of primes. -/
theorem euclid_IX_20 (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime := Nat.exists_infinite_primes n

/-! ## Right triangles in numbers -/

/-- **Euclid X, lemma 1 before proposition 29** (and Diophantus II.8): from two numbers, a right triangle. -/
theorem euclid_X_29_lemma (m n : ℤ) : (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by ring

/-- **Every primitive right triangle comes from two numbers** (the converse of the lemma above; Fermat uses it in his
Observation XLV; **not found as a statement before 1637**, so a reviewer decides whether it stays): if `x² + y² = z²` with `x`, `y` prime to one another, `x` odd and `z` positive,
then `x = m² − n²`, `y = 2mn`, `z = m² + n²` for some `m ≥ 0`, `n` prime to one another, one even and one odd. -/
theorem right_triangle_from_two_numbers {x y z : ℤ} (h : x ^ 2 + y ^ 2 = z ^ 2) (hc : Int.gcd x y = 1)
    (hx : x % 2 = 1) (hz : 0 < z) :
    ∃ m n, x = m ^ 2 - n ^ 2 ∧ y = 2 * m * n ∧ z = m ^ 2 + n ^ 2 ∧ Int.gcd m n = 1 ∧
      (m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0) ∧ 0 ≤ m :=
  PythagoreanTriple.coprime_classification' (by unfold PythagoreanTriple; linear_combination h) hc hx hz

end LeanBoard.FermatEra.Library
