import Mathlib
import LeanBoard.FermatEra.Support.Form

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

/-! ## Euclid's own prime (added for trial 2, 2026-12-25)

Trial 1 found that the statements above that use Mathlib's `Nat.Prime` cannot be used in a checked proof, because the era
list refuses `Nat.Prime`. These say the same with Euclid's definition. -/

/-- **Euclid VII, definition 11**: a prime number is one measured by the unit alone. -/
def EPrime (p : ℕ) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem ePrime_iff (p : ℕ) : EPrime p ↔ p.Prime := by
  rw [Nat.prime_def]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- **Euclid VII.30**, with Euclid's prime. -/
theorem euclid_VII_30_e {p : ℕ} {a b : ℤ} (hp : EPrime p) (h : (p : ℤ) ∣ a * b) : (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b :=
  (Nat.prime_iff_prime_int.mp ((ePrime_iff p).mp hp)).dvd_or_dvd h

/-- **Euclid VII.31**, with Euclid's prime: every number other than one is measured by some prime. -/
theorem euclid_VII_31_e {a : ℕ} (ha : a ≠ 1) : ∃ p, EPrime p ∧ p ∣ a := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd ha
  exact ⟨p, (ePrime_iff p).mpr hp, hd⟩

/-- **Euclid IX.20**, with Euclid's prime. -/
theorem euclid_IX_20_e (n : ℕ) : ∃ p, n ≤ p ∧ EPrime p := by
  obtain ⟨p, hn, hp⟩ := Nat.exists_infinite_primes n
  exact ⟨p, hn, (ePrime_iff p).mpr hp⟩

/-- **Euclid VII.1**, as it works: a number divided by a positive number leaves a remainder smaller than the divisor
(the repeated subtraction of VII.1 and VII.2 stops there). -/
theorem euclid_VII_1_division (a : ℤ) {b : ℤ} (hb : 0 < b) : ∃ q r, a = b * q + r ∧ 0 ≤ r ∧ r < b :=
  ⟨a / b, a % b, (Int.mul_ediv_add_emod a b).symm, Int.emod_nonneg a hb.ne', Int.emod_lt_of_pos a hb⟩

/-- If two numbers prime to one another multiply to an odd power, each is that power of a number. **Not a proposition of
Euclid**: it follows from unique factorisation (Euclid IX.14, that a number is measured by no prime other than those that
make it), as the square case above does; Fermat and Euler use it. -/
theorem coprime_mul_eq_pow_odd {a b c : ℤ} (h : Int.gcd a b = 1) {k : ℕ} (hk : Odd k) (heq : a * b = c ^ k) :
    ∃ d, a = d ^ k :=
  Int.eq_pow_of_mul_eq_pow_odd_left (Int.isCoprime_iff_gcd_eq_one.mpr h) hk heq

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

/-! ## Fermat's own claims (added for trial 3, 2026-12-26)

Fermat stated these in letters without a proof; the first proofs we know of are Euler's. A trial that uses them shows what
follows from what Fermat said he had, not from what the books of 1637 prove. -/

/-- **Fermat's little theorem** (to Frénicle, 18 October 1640, Œuvres II p. 209; Euler's proof was published in 1741): a prime
measures `a^(q−1) − 1` when it does not measure `a`. -/
theorem fermat_1640_little {q : ℕ} {a : ℤ} (hq : EPrime q) (ha : ¬ (q : ℤ) ∣ a) : (q : ℤ) ∣ a ^ (q - 1) - 1 := by
  have hp := (ePrime_iff q).mp hq
  have hc : IsCoprime a q := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha).symm
  exact (Int.ModEq.pow_card_sub_one_eq_one hp hc).symm.dvd

/-- **Primes one more than a multiple of three** (to Pascal, 25 September 1654, Œuvres II p. 313; Euler's proof was published in
1763): each is a square and the triple of a square. -/
theorem fermat_1654_square_and_triple {q : ℕ} (hq : EPrime q) (h1 : q % 3 = 1) :
    ∃ c d : ℤ, (q : ℤ) = c ^ 2 + 3 * d ^ 2 :=
  Support.prime_eq_sq_add_three_sq ((ePrime_iff q).mp hq) h1

end LeanBoard.FermatEra.Library
