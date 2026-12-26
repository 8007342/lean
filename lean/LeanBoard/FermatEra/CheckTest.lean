import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two tiny theorems for `scripts/era_check.lua --self-test`

`LeanBoard.FermatEra.CheckTest.Ok` uses only primes and gcd, which Fermat had; `LeanBoard.FermatEra.CheckTest.Bad`
uses `Real.sqrt`, which he did not. With `lean/FermatEra/test-allowlist.txt` the first passes and the second is
refused. Not part of the library and not a problem of the board.
-/

namespace LeanBoard.FermatEra.CheckTest

namespace Ok

/-- A prime that does not divide `a` is coprime to it (Euclid VII.29). -/
theorem prime_coprime {p a : ℕ} (hp : p.Prime) (h : ¬ p ∣ a) : Nat.gcd p a = 1 :=
  (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)).symm

/-- Our own lemma, used below, so the walk goes through it. -/
theorem gcd_self_mul (a b : ℕ) : Nat.gcd a (a * b) = a := by
  simp

theorem two_prime_gcd (a : ℕ) (h : ¬ 2 ∣ a) : Nat.gcd 2 a = 1 ∧ Nat.gcd 2 (2 * a) = 2 := by
  exact ⟨prime_coprime Nat.prime_two h, gcd_self_mul 2 a⟩

theorem small : 2 + 3 = 5 ∧ (7 : ℕ) % 2 = 1 := by
  constructor <;> omega

/-- `ring`, `norm_num` and `decide` leave their helper lemmas in the term; the base list allows them. -/
theorem tactics (a b : ℕ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 ∧ Nat.gcd 12 18 = 6 ∧ (17 : ℕ) % 5 = 2 := by
  refine ⟨by ring, by norm_num, by decide⟩

end Ok

-- True is allowed. Reject the local assumption even through another declaration.
axiom planted : True
theorem usesPlanted : True := planted

namespace Bad

theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end Bad

end LeanBoard.FermatEra.CheckTest
