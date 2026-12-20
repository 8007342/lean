import LeanBoard.Defs.Erdos889

/-!
# Bridge: two prime divisors of `n + k` larger than `k` give `1 < v₀ n`

Paper proof. Let `p > k` be a prime dividing `n + k`. If `p ∣ n + i` with `i < k`, then
`p ∣ (n + k) - (n + i) = k - i`, and `0 < k - i ≤ k < p`, a contradiction. So `p` is counted by
`v n k`; the same holds for `q`. Hence `1 < v n k ≤ v₀ n`.

`n + k ≠ 0` is needed: `Nat.primeFactors 0 = ∅`.

Confirmed names: `Finset.one_lt_card`, `Nat.mem_primeFactors`, `Nat.dvd_sub`, `Nat.le_of_dvd`,
`le_iSup`.
-/

namespace Erdos889

theorem one_lt_v₀_of_two_primes {n k p q : ℕ} (h0 : n + k ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hkp : k < p) (hkq : k < q)
    (hpn : p ∣ n + k) (hqn : q ∣ n + k) : 1 < v₀ n := by
  sorry

end Erdos889
