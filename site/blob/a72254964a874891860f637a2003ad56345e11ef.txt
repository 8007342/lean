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
  rintro ⟨q, hq⟩
  have hB : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  obtain ⟨N, hN⟩ := hsmall (1 / q.den) (by positivity)
  have hshift : Summable fun j : ℕ => (1 : ℝ) / L (N + 1 + j) := by
    have := (summable_nat_add_iff (N + 1)).2 hsum
    simpa [add_comm] using this
  have hsplit : ∑' n, (1 : ℝ) / L n =
      ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / L n + ∑' j, (1 : ℝ) / L (N + 1 + j) := by
    have := hsum.sum_add_tsum_nat_add (N + 1)
    rw [← this]
    simp [add_comm]
  -- the difference `d = B * L N * tail` is an integer, positive, and less than 1
  have hint : ∃ z : ℤ, (z : ℝ) = q.den * (L N * ∑' j, (1 : ℝ) / L (N + 1 + j)) := by
    have hLN0 : (L N : ℝ) ≠ 0 := by exact_mod_cast (hpos N).ne'
    have hM : (L N : ℝ) * ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / L n =
        ((∑ n ∈ Finset.range (N + 1), L N / L n : ℕ) : ℝ) := by
      rw [Finset.mul_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ N := by have := Finset.mem_range.1 hn; omega
      have hLn : (L n : ℝ) ≠ 0 := by exact_mod_cast (hpos n).ne'
      rw [Nat.cast_div (hdvd n N hn') hLn]
      field_simp
    generalize hMdef : (∑ n ∈ Finset.range (N + 1), L N / L n : ℕ) = M at hM
    refine ⟨q.num * L N - q.den * (M : ℤ), ?_⟩
    have hqr : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
    have hts : ∑' j, (1 : ℝ) / L (N + 1 + j) = q - ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / L n := by
      rw [← hq] at hsplit
      linarith
    rw [hts]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    have : (q.den : ℝ) * (L N * (q - ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / L n)) =
        q.den * L N * q - q.den * (L N * ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / L n) := by ring
    rw [this, hM, hqr]
    field_simp
  have htailpos : 0 < ∑' j, (1 : ℝ) / L (N + 1 + j) := by
    refine hshift.tsum_pos (fun j => ?_) 0 ?_
    · have := hpos (N + 1 + j); positivity
    · have := hpos (N + 1 + 0); positivity
  obtain ⟨z, hz⟩ := hint
  have hLN : (0 : ℝ) < L N := by exact_mod_cast hpos N
  have hz0 : (0 : ℝ) < z := by rw [hz]; positivity
  have hz1 : (z : ℝ) < 1 := by
    rw [hz]
    calc (q.den : ℝ) * (L N * ∑' j, (1 : ℝ) / L (N + 1 + j)) < q.den * (1 / q.den) := by gcongr
      _ = 1 := by field_simp
  have : (0 : ℤ) < z := by exact_mod_cast hz0
  have : z < 1 := by exact_mod_cast hz1
  omega

end Erdos269
