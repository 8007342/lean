import LeanBoard.Defs.Erdos269

/-!
Irrationality criterion for `∑ 1 / L n` along a divisibility chain. No primes here.

Paper proof. Suppose the sum is `A / B` with `B ≥ 1`. Take `N` from `hsmall` with `ε = 1 / B`. Then
`B * L N * ∑' n, 1 / L n = A * L N` is an integer, and so is `B * L N * ∑ n ∈ range (N+1), 1 / L n`,
because `L n ∣ L N` for `n ≤ N`. Their difference `B * (L N * ∑' j, 1 / L (N+1+j))` is an integer,
positive (a convergent series of positive terms), and less than `1`: contradiction.

Mathlib: `Summable.sum_add_tsum_nat_add`, `Summable.tsum_pos`, `summable_nat_add_iff`,
`Rat.num_div_den`, `Nat.cast_div`, `Int.cast_lt`; `Irrational x` is `x ∉ Set.range Rat.cast`.
The library lemma puts the shift as `j + (N + 1)`.
-/

namespace Erdos269

theorem irrational_of_small_tails (L : ℕ → ℕ) (hpos : ∀ n, 0 < L n)
    (hdvd : ∀ m n, m ≤ n → L m ∣ L n) (hsum : Summable fun n => (1 : ℝ) / L n)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ N, (L N : ℝ) * ∑' j, (1 : ℝ) / L (N + 1 + j) < ε) :
    Irrational (∑' n, (1 : ℝ) / L n) := by
  sorry

end Erdos269
