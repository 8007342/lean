import LeanBoard.Defs.Erdos269

/-!
Sieve by a finite set `F` of primes outside `P`: at most `x * ∏ (1 - 1/q) + ∏ q` smooth numbers
lie below `x`.

Paper proof. Let `Q = ∏ q ∈ F, q`, squarefree with prime factors exactly `F`. A smooth `m` is coprime
to `Q`, as a common prime factor would lie in both `P` and `F`. So the count is at most the number of
`m ∈ Ico 0 x` coprime to `Q`, at most `φ(Q) * (x / Q + 1)` by the library, which is at most
`x * φ(Q) / Q + Q`; and `φ(Q) / Q = ∏ (1 - 1/q)`.

Mathlib: `Nat.Ico_filter_coprime_le`, `Nat.totient_eq_mul_prod_factors` (over `ℚ`),
`Nat.primeFactors_prod`, `Nat.totient_le`, `Nat.cast_div_le`, `Nat.Coprime`, `Prime.exists_mem_finset_dvd`.
-/

namespace Erdos269

open scoped Classical in

theorem smooth_count_le (P : Set ℕ) (F : Finset ℕ) (hF : ∀ q ∈ F, q.Prime ∧ q ∉ P) (x : ℕ) :
    (((Finset.range x).filter (HasPrimeFactorsIn P)).card : ℝ) ≤
      x * ∏ q ∈ F, (1 - 1 / (q : ℝ)) + ∏ q ∈ F, (q : ℝ) := by
  set Q : ℕ := ∏ q ∈ F, q with hQ
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => (hF q hq).1.ne_zero
  have hQpf : Q.primeFactors = F := Nat.primeFactors_prod (fun q hq => (hF q hq).1)
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero hQ0
  -- smooth numbers are coprime to `Q`
  have hsub : (Finset.range x).filter (HasPrimeFactorsIn P) ⊆
      (Finset.Ico 0 (0 + x)).filter (fun m => Q.Coprime m) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
    apply Nat.coprime_of_dvd
    intro k hk hkQ hkm
    have hkF : k ∈ F := by rw [← hQpf]; exact Nat.mem_primeFactors.2 ⟨hk, hkQ, hQ0⟩
    exact (hF k hkF).2 (hm.2.2 k hk hkm)
  have hcard : ((Finset.range x).filter (HasPrimeFactorsIn P)).card ≤ Nat.totient Q * (x / Q + 1) :=
    (Finset.card_le_card hsub).trans (Nat.Ico_filter_coprime_le 0 x hQ0)
  -- `Nat.totient Q = Q * ∏ (1 - 1/q)` in `ℝ`
  have hphi : (Nat.totient Q : ℝ) = Q * ∏ q ∈ F, (1 - 1 / (q : ℝ)) := by
    have h := Nat.totient_eq_mul_prod_factors Q
    rw [hQpf] at h
    have h2 := congrArg (Rat.cast : ℚ → ℝ) h
    push_cast at h2
    simpa [one_div] using h2
  have hphiQ : (Nat.totient Q : ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
  have hdiv : ((x / Q : ℕ) : ℝ) ≤ (x : ℝ) / Q := Nat.cast_div_le
  calc (((Finset.range x).filter (HasPrimeFactorsIn P)).card : ℝ)
      ≤ ((Nat.totient Q * (x / Q + 1) : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (Nat.totient Q : ℝ) * ((x / Q : ℕ) : ℝ) + Nat.totient Q := by push_cast; ring
    _ ≤ (Nat.totient Q : ℝ) * ((x : ℝ) / Q) + Q := by
        have : (0 : ℝ) ≤ Nat.totient Q := Nat.cast_nonneg _
        gcongr
    _ = x * ∏ q ∈ F, (1 - 1 / (q : ℝ)) + ∏ q ∈ F, (q : ℝ) := by
        have h1 : (Q : ℝ) * ((x : ℝ) / Q) = x := by field_simp
        have h2 : (Q : ℝ) = ∏ q ∈ F, (q : ℝ) := by rw [hQ, Nat.cast_prod]
        rw [hphi, ← h2]
        calc _ = (Q : ℝ) * ((x : ℝ) / Q) * ∏ q ∈ F, (1 - 1 / (q : ℝ)) + Q := by ring
          _ = _ := by rw [h1, h2]

end Erdos269
