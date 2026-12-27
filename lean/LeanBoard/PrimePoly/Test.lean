import LeanBoard.PrimePoly.Composite

/-!
# Tests for "no polynomial gives only primes"

* `euler_primes`, `euler_forty`: Euler's `n² + n + 41` gives primes for `n = 0` to `39`, and `41 · 41` at `n = 40`.
* `euler_every_41`: at `n = 41, 82, 123, …` it is a multiple of 41 again. This is the echo that the proof uses.
* `euler_composite`: the theorem speaks about Euler's polynomial, with the coefficients `41, 1, 1`.
* `constant_fails`: for the constant polynomial `2` the claim is false. So "not constant" is needed.
* `zero_not_composite`, `one_not_composite`, `prime_not_composite`: "a product of two numbers larger than 1 in size"
  does not hold for `0`, `±1`, `±p`.
* `triangular_composite`: `n (n + 1) / 2` has fractions as coefficients and whole values. The theorem holds for it too.
* `positive_only_at_zeros`: why polynomials in several variables are no contradiction. A value `u (1 - M²)` with `u > 0`
  is positive only if `M = 0`, and then it is `u`. In this way a polynomial in several variables can have exactly the
  primes as its *positive* values. It has other values as well, and they are not positive.
-/

open Polynomial

namespace LeanBoard.PrimePoly.Test

theorem euler_primes : ∀ n < 40, Nat.Prime (n ^ 2 + n + 41) := by
  intro n hn
  interval_cases n <;> norm_num

theorem euler_forty : 40 ^ 2 + 40 + 41 = 41 * 41 := by norm_num

theorem euler_every_41 (k : ℕ) : (41 * k) ^ 2 + 41 * k + 41 = 41 * (41 * k ^ 2 + k + 1) := by ring

/-- The coefficients of `n² + n + 41`. -/
def euler : ℕ → ℤ
  | 0 => 41
  | 1 => 1
  | 2 => 1
  | _ => 0

lemma euler_value (n : ℕ) : ∑ i ∈ Finset.range (2 + 1), euler i * (n : ℤ) ^ i = ((n ^ 2 + n + 41 : ℕ) : ℤ) := by
  simp [Finset.sum_range_succ, euler]
  ring

theorem euler_composite (N : ℕ) : ∃ n ≥ N, ¬ Nat.Prime (n ^ 2 + n + 41) := by
  obtain ⟨n, hn, b, c, hb, hc, h⟩ := sum_composite (d := 2) (by norm_num) (a := euler) (by simp [euler]) N
  have := not_prime_of_composite hb hc h
  rw [euler_value, Int.natAbs_natCast] at this
  exact ⟨n, hn, this⟩

theorem prime_not_composite {v : ℤ} (hv : Nat.Prime v.natAbs) : ¬ ∃ b c : ℤ, 1 < |b| ∧ 1 < |c| ∧ v = b * c :=
  fun ⟨_, _, hb, hc, h⟩ => not_prime_of_composite hb hc h hv

theorem zero_not_composite : ¬ ∃ b c : ℤ, 1 < |b| ∧ 1 < |c| ∧ 0 = b * c := by
  rintro ⟨b, c, hb, hc, h⟩
  rcases mul_eq_zero.1 h.symm with rfl | rfl <;> simp at hb hc

theorem one_not_composite {v : ℤ} (hv : |v| = 1) : ¬ ∃ b c : ℤ, 1 < |b| ∧ 1 < |c| ∧ v = b * c := by
  rintro ⟨b, c, hb, hc, rfl⟩
  rw [abs_mul] at hv
  nlinarith

/-- The constant polynomial `2`, written with a coefficient 0 in front of `n`, gives the prime 2 at every place. -/
theorem constant_fails : let a : ℕ → ℤ := fun i => if i = 0 then 2 else 0
    ¬ ∃ n ≥ 0, ∃ b c : ℤ, 1 < |b| ∧ 1 < |c| ∧ ∑ i ∈ Finset.range (1 + 1), a i * ((n : ℕ) : ℤ) ^ i = b * c := by
  rintro a ⟨n, -, h⟩
  have e : ∑ i ∈ Finset.range (1 + 1), a i * ((n : ℕ) : ℤ) ^ i = 2 := by simp [a]
  rw [e] at h
  exact prime_not_composite (by norm_num) h

/-- `1, 3, 6, 10, 15, …`: the coefficients are `1/2`, and the values are whole. -/
theorem triangular_composite (m N : ℕ) : ∃ n ≥ N, m ≤ (n * (n + 1) / 2).primeFactors.card := by
  have hdeg : (X ^ 2 + X : ℤ[X]).natDegree = 2 := by compute_degree!
  obtain ⟨n, hn, -, h⟩ := many_prime_factors (F := X ^ 2 + X) (by rw [hdeg]; norm_num) two_ne_zero
    (g := fun n => ((n * (n + 1) / 2 : ℕ) : ℤ)) (fun n => by
      have h : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
      have h' : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = n * (n + 1) := by exact_mod_cast h
      rw [h']
      simp
      ring) m N
  exact ⟨n, hn, by simpa only [Int.natAbs_natCast] using h⟩

theorem positive_only_at_zeros {u M : ℤ} (hu : 0 < u) (h : 0 < u * (1 - M ^ 2)) : M = 0 ∧ u * (1 - M ^ 2) = u := by
  have h1 : 0 < 1 - M ^ 2 := (mul_pos_iff_of_pos_left hu).1 h
  have h2 : M = 0 := by
    by_contra h0
    have := Int.one_le_abs h0
    nlinarith [sq_abs M]
  exact ⟨h2, by rw [h2]; ring⟩

end LeanBoard.PrimePoly.Test
