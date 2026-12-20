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
  have key : ∀ r : ℕ, r.Prime → k < r → r ∣ n + k →
      r ∈ (n + k).primeFactors.filter (fun p => ∀ i ∈ Finset.range k, ¬ p ∣ n + i) := by
    intro r hr hkr hrn
    refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hr, hrn, h0⟩, fun i hi hd => ?_⟩
    have hi := Finset.mem_range.1 hi
    have h := Nat.le_of_dvd (by omega) (Nat.dvd_sub hrn hd)
    omega
  have h1 : 1 < v n k := Finset.one_lt_card.2 ⟨p, key p hp hkp hpn, q, key q hq hkq hqn, hpq⟩
  exact lt_of_lt_of_le (by exact_mod_cast h1) (le_iSup (fun k => (v n k : ℕ∞)) k)

end Erdos889
