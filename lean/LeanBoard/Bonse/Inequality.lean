import Mathlib

/-!
# Bonse's inequality, and why 30 is the last number of its kind

Primes are counted from 0 here: `P 0 = 2`, `P 1 = 3`, `P 2 = 5`, `P 3 = 7`, `P 4 = 11`. So `P 0 ⋯ P (n - 1)` is the
product of the first `n` primes, and `P n` is the next prime.

* `bonse`: for `n ≥ 4` the product of the first `n` primes is larger than the square of the next prime. The proof is by
  pigeonholes. Let `A` be the product of the first `k` primes, where `k` is a little less than half of `n`. Look at the
  numbers `A - 1`, `2 A - 1`, `3 A - 1`, …, `(P k - 1) A - 1`. None has one of the first `k` primes as a factor. Each of
  the primes from `P k` to `P (n - 1)` is a factor of at most one of them. There are more numbers than such primes. So
  one of the numbers has only prime factors from `P n` on, and `P n` is smaller than `A · P k`, the product of the first
  `k + 1` primes. The other primes before `P n` are larger and at least as many, so `P n` is smaller than their product
  too.
* `bonse_by_bertrand`: a second proof. By Bertrand's postulate, which is in Mathlib, the next prime is at most twice as
  large. So from one `n` to the next the square grows at most four times, and the product at least eleven times.
* `le_thirty`: if every number between 1 and `n` with no common factor with `n` is a prime, then `n ≤ 30`.
-/

namespace LeanBoard.Bonse

/-- The primes, counted from 0. -/
noncomputable abbrev P (n : ℕ) : ℕ := Nat.nth Nat.Prime n

lemma P_prime (n : ℕ) : (P n).Prime := Nat.prime_nth_prime n

lemma P_mono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma P4 : P 4 = 11 := Nat.nth_prime_four_eq_eleven
lemma P5 : P 5 = 13 := Nat.nth_count (p := Nat.Prime) (n := 13) (by norm_num)
lemma P6 : P 6 = 17 := Nat.nth_count (p := Nat.Prime) (n := 17) (by norm_num)
lemma P7 : P 7 = 19 := Nat.nth_count (p := Nat.Prime) (n := 19) (by norm_num)
lemma P8 : P 8 = 23 := Nat.nth_count (p := Nat.Prime) (n := 23) (by norm_num)
lemma P9 : P 9 = 29 := Nat.nth_count (p := Nat.Prime) (n := 29) (by norm_num)

lemma prod_four : ∏ i ∈ Finset.range 4, P i = 210 := by
  simp [Finset.prod_range_succ, P, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
    Nat.nth_prime_three_eq_seven]

/-- A prime smaller than `P k` is one of the first `k` primes, so it divides their product. -/
lemma dvd_prod {q k : ℕ} (hq : q.Prime) (h : q < P k) : q ∣ ∏ i ∈ Finset.range k, P i := by
  have e : P (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  rw [← e] at h
  have h1 := Finset.dvd_prod_of_mem P (Finset.mem_range.2 (P_mono.lt_iff_lt.1 h))
  rwa [e] at h1

/-- The pigeonhole step: if `n - k + 1 < P k`, then `P n` is smaller than the product of the first `k + 1` primes. -/
lemma next_prime_lt {n k : ℕ} (hk : 4 ≤ k) (hn : n - k + 1 < P k) :
    P n < ∏ i ∈ Finset.range (k + 1), P i := by
  rw [Finset.prod_range_succ]
  set A := ∏ i ∈ Finset.range k, P i with hA
  have hA0 : 0 < A := Finset.prod_pos fun i _ => (P_prime i).pos
  have hA7 : 7 ≤ A := Nat.le_of_dvd hA0 (dvd_prod (by norm_num) (by
    have := P_mono.monotone hk
    rw [P4] at this
    omega))
  -- a common factor of `A` and `j A - 1` would divide 1
  have cop : ∀ {q x j : ℕ}, q.Prime → x + 1 = j * A → q ∣ x → ¬ q ∣ A := fun hq hx h1 h2 =>
    hq.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h1).1 (hx ▸ h2.mul_left _)))
  have hx : ∀ j ∈ Finset.Ico 1 (P k), j * A - 1 + 1 = j * A ∧ j * A - 1 ≠ 1 := fun j hj => by
    have := Nat.le_mul_of_pos_left A (Finset.mem_Ico.1 hj).1
    omega
  obtain ⟨j, hj, hjn⟩ : ∃ j ∈ Finset.Ico 1 (P k), P n ≤ (j * A - 1).minFac := by
    by_contra! H
    obtain ⟨a, ha, b, hb, hab, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.Ico 1 (P k))
      (t := Finset.Ico k n) (f := fun j => Nat.count Nat.Prime (j * A - 1).minFac)
      (by rw [Nat.card_Ico, Nat.card_Ico]; omega) (fun j hj => by
        have hq := Nat.minFac_prime (hx j hj).2
        have e : P (Nat.count Nat.Prime (j * A - 1).minFac) = _ := Nat.nth_count hq
        refine Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨?_, P_mono.lt_iff_lt.1 (by rw [e]; exact H j hj)⟩)
        refine P_mono.le_iff_le.1 (not_lt.1 fun h => ?_)
        rw [e] at h
        exact cop hq (hx j hj).1 (Nat.minFac_dvd _) (dvd_prod hq h))
    -- two of the numbers with the same smallest prime factor
    have key : ∀ a ∈ Finset.Ico 1 (P k), ∀ b ∈ Finset.Ico 1 (P k), a < b →
        (a * A - 1).minFac = (b * A - 1).minFac → False := fun a ha b hb hlt e => by
      have hq := Nat.minFac_prime (hx a ha).2
      have h1 := Nat.minFac_dvd (a * A - 1)
      have h2 := Nat.minFac_dvd (b * A - 1)
      rw [← e] at h2
      set q := (a * A - 1).minFac
      have hqA := cop hq (hx a ha).1 h1
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have h3 : (a + d + 1) * A - 1 = (a * A - 1) + (d + 1) * A := by
        have h4 := (hx a ha).1
        have h5 : (a + d + 1) * A = a * A + (d + 1) * A := by ring
        omega
      rw [h3] at h2
      rcases hq.dvd_mul.1 ((Nat.dvd_add_right h1).1 h2) with h | h
      · have h4 := Nat.le_of_dvd (Nat.succ_pos d) h
        have h5 := (Finset.mem_Ico.1 hb).2
        exact hqA (dvd_prod hq (by omega))
      · exact hqA h
    have he' : (a * A - 1).minFac = (b * A - 1).minFac := by
      have h1 := congrArg P he
      simp only [P] at h1
      rwa [Nat.nth_count (Nat.minFac_prime (hx a ha).2), Nat.nth_count (Nat.minFac_prime (hx b hb).2)] at h1
    rcases lt_or_gt_of_ne hab with h | h
    · exact key a ha b hb h he'
    · exact key b hb a ha h he'.symm
  have h1 := hx j hj
  have h2 : (j * A - 1).minFac ≤ j * A - 1 := Nat.minFac_le (by
    have := Nat.le_mul_of_pos_left A (Finset.mem_Ico.1 hj).1
    omega)
  have h3 : j * A ≤ P k * A := Nat.mul_le_mul_right A (Finset.mem_Ico.1 hj).2.le
  rw [mul_comm A]
  omega

/-- **Bonse's inequality**: from `n = 4` on, the product of the first `n` primes is larger than the square of the next
prime. -/
theorem bonse {n : ℕ} (hn : 4 ≤ n) : P n ^ 2 < ∏ i ∈ Finset.range n, P i := by
  rcases lt_or_ge n 10 with h | h
  · interval_cases n <;> simp only [Finset.prod_range_succ _ 8, Finset.prod_range_succ _ 7, Finset.prod_range_succ _ 6,
      Finset.prod_range_succ _ 5, Finset.prod_range_succ _ 4, prod_four, P4, P5, P6, P7, P8, P9] <;> norm_num
  · obtain ⟨k, hk, h1, h2⟩ : ∃ k, 4 ≤ k ∧ 2 * k + 2 ≤ n ∧ n ≤ 2 * k + 3 := ⟨(n - 2) / 2, by omega, by omega, by omega⟩
    -- `P 4 = 11`, and each further prime is larger by at least 1
    have hPk : k + 7 ≤ P k := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      have := P_mono.add_le_nat d 4
      rw [P4, add_comm d 4] at this
      omega
    have h3 := next_prime_lt (n := n) hk (by omega)
    have h4 : ∏ i ∈ Finset.range (k + 1), P i ≤ ∏ i ∈ Finset.Ico (k + 1) n, P i := by
      rw [Finset.prod_Ico_eq_prod_range]
      refine (Finset.prod_le_prod fun i _ => P_mono.monotone (Nat.le_add_left i (k + 1))).trans ?_
      exact Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono (by omega)) fun i _ _ => (P_prime _).one_lt.le
    rw [← Finset.prod_range_mul_prod_Ico P (by omega : k + 1 ≤ n), sq]
    exact Nat.mul_lt_mul_of_lt_of_le h3 (h3.le.trans h4) (Nat.zero_lt_of_lt (h3.trans_le h4))

/-- By Bertrand's postulate the next prime is at most twice as large. -/
lemma P_succ_le (n : ℕ) : P (n + 1) ≤ 2 * P n := by
  obtain ⟨q, hq, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (P n) (P_prime n).ne_zero
  refine le_trans (not_lt.1 fun h => ?_) h2
  exact absurd (Nat.le_nth_of_lt_nth_succ h hq) (not_le.2 h1)

/-- **Bonse's inequality, a second proof**, by Bertrand's postulate. -/
theorem bonse_by_bertrand {n : ℕ} (hn : 4 ≤ n) : P n ^ 2 < ∏ i ∈ Finset.range n, P i := by
  induction n, hn using Nat.le_induction with
  | base => rw [prod_four, P4]; norm_num
  | succ n hn ih =>
      rw [Finset.prod_range_succ]
      have h1 := P_succ_le n
      have h2 : 11 ≤ P n := P4 ▸ P_mono.monotone hn
      calc P (n + 1) ^ 2 ≤ (2 * P n) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = P n ^ 2 * 4 := by ring
        _ ≤ P n ^ 2 * P n := Nat.mul_le_mul_left _ (by omega)
        _ < _ := Nat.mul_lt_mul_of_pos_right ih (P_prime n).pos

/-- If the first `k` primes all divide `n`, then their product divides `n`. -/
lemma prod_dvd {n k : ℕ} (h : ∀ i < k, P i ∣ n) : ∏ i ∈ Finset.range k, P i ∣ n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ]
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.prod_left fun i hi => ?_)
        (ih fun i hi => h i (by omega)) (h k (by omega))
      exact (Nat.coprime_primes (P_prime i) (P_prime k)).2 (P_mono.injective.ne (Finset.mem_range.1 hi).ne)

/-- **30 is the last**: if every number between 1 and `n` with no common factor with `n` is a prime, then `n ≤ 30`. Let
`p` be the first prime that does not divide `n`. Then `p²` has no common factor with `n` and is not a prime, so
`n ≤ p²`. But `n` is a multiple of the product of all primes before `p`, and by Bonse this is larger than `p²` from
`p = 11` on. -/
theorem le_thirty {n : ℕ} (h : ∀ m, 1 < m → m < n → Nat.Coprime m n → m.Prime) : n ≤ 30 := by
  by_contra! hn
  have hex : ∃ k, ¬ P k ∣ n := ⟨n, fun hd => by
    have h1 := Nat.le_of_dvd (by omega) hd
    have h2 : n + 2 ≤ P n := Nat.add_two_le_nth_prime n
    omega⟩
  classical
  obtain ⟨k, hk, hmin⟩ : ∃ k, ¬ P k ∣ n ∧ ∀ i < k, P i ∣ n :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.1 (Nat.find_min hex hi)⟩
  have hsq : n ≤ P k ^ 2 := by
    by_contra! hlt
    exact Nat.Prime.not_prime_pow le_rfl (h _ (Nat.one_lt_pow two_ne_zero (P_prime k).one_lt) hlt
      (Nat.Coprime.pow_left 2 ((P_prime k).coprime_iff_not_dvd.2 hk)))
  have hd := prod_dvd hmin
  rcases lt_or_ge k 4 with hk4 | hk4
  · interval_cases k
    · rw [P, Nat.nth_prime_zero_eq_two] at hsq
      omega
    · rw [P, Nat.nth_prime_one_eq_three] at hsq
      omega
    · rw [P, Nat.nth_prime_two_eq_five] at hsq
      omega
    · rw [P, Nat.nth_prime_three_eq_seven] at hsq
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, P, Nat.nth_prime_zero_eq_two,
        Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five] at hd
      omega
  · have h1 := bonse hk4
    have h2 := Nat.le_of_dvd (by omega) hd
    omega

/-- 30 is of this kind: the numbers are 7, 11, 13, 17, 19, 23 and 29. -/
theorem thirty_ok : ∀ m, 1 < m → m < 30 → Nat.Coprime m 30 → m.Prime := by
  intro m h1 h2 h3
  interval_cases m <;> revert h3 <;> decide

end LeanBoard.Bonse
