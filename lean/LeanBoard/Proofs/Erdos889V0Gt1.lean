import LeanBoard.Defs.Erdos889
import LeanBoard.Proofs.Erdos889V0Gt1.Bridge
import LeanBoard.Proofs.Erdos889V0Gt1.EvenExponent
import LeanBoard.Proofs.Erdos889V0Gt1.OtherPrime
import LeanBoard.Proofs.Erdos889V0Gt1.Split

/-!
# Erdős 889, the lower bound v₀(n) > 1

One of `n`, `n + 1` is even. If it is not a power of two it has two prime factors, and `k = 0` or
`k = 1` works. Otherwise:
* `n = 2 ^ a`, `a` odd: 3 and another odd prime divide `n + 1 = 2 ^ a + 1` (`k = 1`);
* `n = 2 ^ a`, `a` even: the same for `n + 2 = 2 * (2 ^ (a - 1) + 1)` (`k = 2`);
* `n + 1 = 2 ^ a`, `a` odd: the same for `n + 2 = 2 ^ a + 1` (`k = 2`);
* `n + 1 = 2 ^ a`, `a` even: `n = 2 ^ a - 1` has two prime factors (`k = 0`).
The small exponents give exactly the excluded `n`.
-/

namespace Erdos889

private theorem three_dvd_two_pow_add_one {m : ℕ} (hm : Odd m) : 3 ∣ 2 ^ m + 1 := by
  simpa using Odd.nat_add_dvd_pow_add_pow 2 1 hm

/-- If `2 ^ m + 1 ∣ n + k` with `m ≥ 5` odd and `k ≤ 2`, then 3 and another prime do the job. -/
private theorem one_lt_v₀_of_dvd {n k m : ℕ} (hk : k ≤ 2) (h0 : n + k ≠ 0) (hm : 5 ≤ m)
    (hodd : Odd m) (h : 2 ^ m + 1 ∣ n + k) : 1 < v₀ n := by
  obtain ⟨q, hq, hq2, hq3, hqd⟩ := exists_prime_dvd_two_pow_add_one hm
  have := hq.two_le
  exact one_lt_v₀_of_two_primes h0 Nat.prime_three hq (Ne.symm hq3) (by omega) (by omega)
    ((three_dvd_two_pow_add_one hodd).trans h) (hqd.trans h)

/-- $v_0(n) > 1$ for all $n$ except $n$ = 0, 1, 2, 3, 4, 7, 8, 16 -/
theorem erdos_889.variants.v0_gt_1 :
    ∀ n : ℕ, n ∉ ({0, 1, 2, 3, 4, 7, 8, 16} : Finset ℕ) → 1 < v₀ n := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  rcases Nat.even_or_odd' n with ⟨b, hb | hb⟩
  · rcases eq_two_pow_or_two_primes_of_even (x := n) ⟨b, hb⟩ with
      ⟨a, ha⟩ | ⟨p, q, hp, hq, hpq, hpn, hqn⟩
    · have ha5 : 5 ≤ a := by
        by_contra hlt
        have : a < 5 := by omega
        interval_cases a <;> omega
      rcases Nat.even_or_odd a with he | ho
      · obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
        have hmo : Odd m := by
          rcases Nat.even_or_odd m with h | h
          · exact absurd he (Nat.not_even_iff_odd.mpr h.add_one)
          · exact h
        have hm5 : 5 ≤ m := by
          rcases hmo with ⟨c, hc⟩
          omega
        exact one_lt_v₀_of_dvd (k := 2) le_rfl (by omega) hm5 hmo
          ⟨2, by rw [ha, pow_succ]; ring⟩
      · exact one_lt_v₀_of_dvd (k := 1) (by omega) (by omega) ha5 ho (by rw [ha])
    · exact one_lt_v₀_of_two_primes (k := 0) (by omega) hp hq hpq hp.pos hq.pos hpn hqn
  · rcases eq_two_pow_or_two_primes_of_even (x := n + 1) ⟨b + 1, by omega⟩ with
      ⟨a, ha⟩ | ⟨p, q, hp, hq, hpq, hpn, hqn⟩
    · have ha4 : 4 ≤ a := by
        by_contra hlt
        have : a < 4 := by omega
        interval_cases a <;> omega
      rcases Nat.even_or_odd' a with ⟨t, rfl | rfl⟩
      · obtain ⟨p, q, hp, hq, hpq, hpn, hqn⟩ :=
          exists_two_primes_dvd_two_pow_even_sub_one (t := t) (by omega)
        have hn' : 2 ^ (2 * t) - 1 = n := by omega
        rw [hn'] at hpn hqn
        exact one_lt_v₀_of_two_primes (k := 0) (by omega) hp hq hpq hp.pos hq.pos hpn hqn
      · exact one_lt_v₀_of_dvd (k := 2) le_rfl (by omega) (by omega) ⟨t, rfl⟩
          (by rw [← ha])
    · exact one_lt_v₀_of_two_primes (k := 1) (by omega) hp hq hpq hp.one_lt hq.one_lt hpn hqn

end Erdos889
