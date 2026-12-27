import Mathlib

/-!
# No polynomial gives only primes

Let `f` be a polynomial with whole-number coefficients that is not constant. Goldbach saw that its values cannot all be
primes. We prove more: from every place on there are values with as many different prime factors as one likes.

The idea: let `v = f(n)` be a value that is not zero. Go on from `n` in steps of `v²`. All values that one meets are
`v (1 + v s)` with some whole number `s`. Far out they are larger than `v`, so the second factor has a prime factor `p`.
And `p` does not divide `v`, because it would divide 1 then. So the new value has all primes of `v`, and one more.

* `many_prime_factors`: this, also for polynomials divided by a whole number `D`, if all values are whole. An example is
  `n (n + 1) / 2`.
* `exists_composite`: the value is a product of two whole numbers that are both larger than 1 in size.
* `polynomial_not_prime`: the form with Mathlib's polynomials.
* `sum_composite`: the form with written-out coefficients.
-/

open Polynomial

namespace LeanBoard.PrimePoly

/-- Far out, the values of a polynomial that is not constant are large in size. -/
lemma eventually_large {F : ℤ[X]} (hF : 0 < F.natDegree) (B : ℤ) : ∃ L : ℤ, ∀ x, L < x → B < |F.eval x| := by
  have hfin : {x : ℤ | |F.eval x| ≤ B}.Finite := by
    refine ((Set.finite_Icc (-B) B).biUnion (t := fun c => {x | IsRoot (F - C c) x}) fun c _ =>
      finite_setOfPred_isRoot fun h => ?_).subset fun x hx => ?_
    · rw [sub_eq_zero.1 h, natDegree_C] at hF
      exact lt_irrefl 0 hF
    · exact Set.mem_biUnion (abs_le.1 hx) (by simp [IsRoot])
  obtain ⟨L, hL⟩ := hfin.bddAbove
  exact ⟨L, fun x hx => not_le.1 fun h => absurd (hL h) (not_le.2 hx)⟩

/-- **From every place on there are values with at least `m` different prime factors.** Here `g(n) = F(n) / D`, and all
these values are whole. For `D = 1` this is a polynomial with whole-number coefficients. -/
theorem many_prime_factors {F : ℤ[X]} (hF : 0 < F.natDegree) {D : ℤ} (hD : D ≠ 0) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, D * g n = F.eval (n : ℤ)) (m N : ℕ) :
    ∃ n ≥ N, g n ≠ 0 ∧ m ≤ (g n).natAbs.primeFactors.card := by
  induction m with
  | zero =>
      obtain ⟨L, hL⟩ := eventually_large hF 0
      refine ⟨N + L.toNat + 1, by omega, fun h => ?_, Nat.zero_le _⟩
      have h1 := hL ((N + L.toNat + 1 : ℕ) : ℤ) (by omega)
      rw [← hg, h, mul_zero, abs_zero] at h1
      exact lt_irrefl 0 h1
  | succ m ih =>
      obtain ⟨n, hn, hv, hm⟩ := ih
      set v := g n with hv'
      obtain ⟨L, hL⟩ := eventually_large hF (|D| * |v|)
      -- the step `D v²`, taken `L + 1` times
      let k : ℕ := L.toNat + 1
      let t : ℕ := (D * (v * v)).natAbs
      have ht : 0 < t := Int.natAbs_pos.2 (mul_ne_zero hD (mul_ne_zero hv hv))
      have hkt : k ≤ k * t := Nat.le_mul_of_pos_right k ht
      have hbig := hL ((n + k * t : ℕ) : ℤ) (by push_cast; omega)
      rw [← hg, abs_mul] at hbig
      have hbig' : |v| < |g (n + k * t)| := lt_of_mul_lt_mul_left hbig (abs_nonneg D)
      have hdvd : D * (v * v) ∣ D * (g (n + k * t) - v) := by
        have h1 := sub_dvd_eval_sub ((n + k * t : ℕ) : ℤ) (n : ℤ) F
        rw [← hg, ← hg, ← mul_sub] at h1
        refine Dvd.dvd.trans ?_ h1
        have h2 : ((n + k * t : ℕ) : ℤ) - n = k * (t : ℤ) := by push_cast; ring
        rw [h2]
        exact Dvd.dvd.mul_left (Int.dvd_natAbs.2 dvd_rfl) _
      obtain ⟨s, hs⟩ := (mul_dvd_mul_iff_left hD).1 hdvd
      have hw : g (n + k * t) = v * (1 + v * s) := by linear_combination hs
      set u := 1 + v * s with hu
      have hu1 : u.natAbs ≠ 1 := fun h => by
        rw [hw, abs_mul, Int.abs_eq_natAbs u, h] at hbig'
        simp at hbig'
      have hw0 : g (n + k * t) ≠ 0 := fun h => by
        rw [h, abs_zero] at hbig'
        exact absurd hbig' (not_lt.2 (abs_nonneg v))
      obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu1
      have hpv : ¬ p ∣ v.natAbs := fun h => by
        have h1 : (p : ℤ) ∣ v := Int.natCast_dvd.2 h
        have h2 : (p : ℤ) ∣ u := Int.natCast_dvd.2 hpu
        have h3 : (p : ℤ) ∣ 1 := (dvd_add_left (h1.mul_right s)).1 h2
        exact hp.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h3))
      refine ⟨n + k * t, by omega, hw0, ?_⟩
      have hsub : insert p v.natAbs.primeFactors ⊆ (g (n + k * t)).natAbs.primeFactors := by
        intro q hq
        rw [Nat.mem_primeFactors, hw, Int.natAbs_mul]
        have h0 : v.natAbs * u.natAbs ≠ 0 := by rwa [← Int.natAbs_mul, ← hw, Int.natAbs_ne_zero]
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact ⟨hp, hpu.mul_left _, h0⟩
        · exact ⟨(Nat.mem_primeFactors.1 hq).1, (Nat.mem_primeFactors.1 hq).2.1.mul_right _, h0⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem fun h => hpv (Nat.mem_primeFactors.1 h).2.1] at this
      omega

/-- A number that is not zero and has two different prime factors is a product of two numbers larger than 1 in size. -/
lemma composite_of_two {v : ℤ} (hv : v ≠ 0) (h : 2 ≤ v.natAbs.primeFactors.card) :
    ∃ b c : ℤ, 1 < |b| ∧ 1 < |c| ∧ v = b * c := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h
  rw [Nat.mem_primeFactors] at hp hq
  obtain ⟨c, hc⟩ := Int.natCast_dvd.2 hp.2.1
  refine ⟨p, c, ?_, ?_, hc⟩
  · rw [Nat.abs_cast]
    exact_mod_cast hp.1.one_lt
  · rw [Int.abs_eq_natAbs]
    have h0 : c.natAbs ≠ 0 := Int.natAbs_ne_zero.2 fun h0 => hv (by rw [hc, h0, mul_zero])
    have h1 : c.natAbs ≠ 1 := fun h1 => by
      have h2 := hq.2.1
      rw [hc, Int.natAbs_mul, h1, mul_one, Int.natAbs_natCast] at h2
      exact hpq ((Nat.prime_dvd_prime_iff_eq hq.1 hp.1).1 h2).symm
    omega

/-- **From every place on there is a composite value.** Also for `g(n) = F(n) / D`, if all these values are whole. -/
theorem exists_composite {F : ℤ[X]} (hF : 0 < F.natDegree) {D : ℤ} (hD : D ≠ 0) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, D * g n = F.eval (n : ℤ)) (N : ℕ) : ∃ n ≥ N, ∃ b c : ℤ, 1 < |b| ∧ 1 < |c| ∧ g n = b * c := by
  obtain ⟨n, hn, h0, h2⟩ := many_prime_factors hF hD hg 2 N
  exact ⟨n, hn, composite_of_two h0 h2⟩

/-- A product of two numbers larger than 1 in size is not a prime, and not minus a prime. -/
lemma not_prime_of_composite {v b c : ℤ} (hb : 1 < |b|) (hc : 1 < |c|) (h : v = b * c) : ¬ Nat.Prime v.natAbs := by
  rw [h, Int.natAbs_mul]
  rw [Int.abs_eq_natAbs] at hb hc
  exact Nat.not_prime_mul (by omega) (by omega)

/-- **Goldbach's theorem**, with Mathlib's polynomials: from every place on there is a value that is not a prime, and
not minus a prime. -/
theorem polynomial_not_prime {F : ℤ[X]} (hF : 0 < F.natDegree) (N : ℕ) :
    ∃ n ≥ N, ¬ Nat.Prime (F.eval (n : ℤ)).natAbs := by
  obtain ⟨n, hn, b, c, hb, hc, h⟩ :=
    exists_composite hF one_ne_zero (g := fun n => F.eval (n : ℤ)) (fun n => one_mul _) N
  exact ⟨n, hn, not_prime_of_composite hb hc h⟩

/-- There are infinitely many places with a composite value. -/
theorem infinite_composite {F : ℤ[X]} (hF : 0 < F.natDegree) :
    {n : ℕ | ∃ b c : ℤ, 1 < |b| ∧ 1 < |c| ∧ F.eval (n : ℤ) = b * c}.Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ => ?_
  obtain ⟨n, hn, h⟩ := exists_composite hF one_ne_zero (g := fun n => F.eval (n : ℤ)) (fun n => one_mul _) (M + 1)
  have := hM h
  omega

/-- The polynomial with the coefficients `a 0`, …, `a d`. -/
noncomputable def ofCoeffs (d : ℕ) (a : ℕ → ℤ) : ℤ[X] := ∑ i ∈ Finset.range (d + 1), C (a i) * X ^ i

lemma eval_ofCoeffs (d : ℕ) (a : ℕ → ℤ) (x : ℤ) :
    (ofCoeffs d a).eval x = ∑ i ∈ Finset.range (d + 1), a i * x ^ i := by
  simp [ofCoeffs, eval_finsetSum]

lemma natDegree_ofCoeffs_pos {d : ℕ} (hd : 1 ≤ d) {a : ℕ → ℤ} (ha : a d ≠ 0) : 0 < (ofCoeffs d a).natDegree := by
  refine lt_of_lt_of_le hd (le_natDegree_of_ne_zero ?_)
  simpa [ofCoeffs, finsetSum_coeff, coeff_X_pow] using ha

/-- The form with written-out coefficients `a 0 + a 1 n + … + a d n^d`. -/
theorem sum_composite {d : ℕ} (hd : 1 ≤ d) {a : ℕ → ℤ} (ha : a d ≠ 0) (N : ℕ) :
    ∃ n ≥ N, ∃ b c : ℤ, 1 < |b| ∧ 1 < |c| ∧ ∑ i ∈ Finset.range (d + 1), a i * (n : ℤ) ^ i = b * c :=
  exists_composite (natDegree_ofCoeffs_pos hd ha) one_ne_zero (fun n => by rw [one_mul, eval_ofCoeffs]) N

end LeanBoard.PrimePoly
