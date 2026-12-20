import LeanBoard.Defs.Erdos269
import LeanBoard.Proofs.Erdos269Infinite.Enum
import LeanBoard.Proofs.Erdos269Infinite.PartialLcm

/-!
For `q ∈ P`, the exponent of `q` in `lcm(a₀, ..., a_n)` is `⌊log_q a_n⌋`.

Paper proof. Let `e = Nat.log q (a P n)`. Then `q ^ e ≤ a P n` and `q ^ e` is smooth, so it is some
`a P i`, with `i ≤ n` by monotonicity; hence `q ^ e ∣ lcm`. Conversely, if `q ^ (e + 1)` divided the
lcm, it would divide some `a P i` with `i ≤ n` (a prime power dividing a finite lcm divides one of
its members: induct over the finset, using the factorization of a binary lcm), so
`q ^ (e + 1) ≤ a P i ≤ a P n`, against the definition of `e`.

Mathlib: `Nat.pow_log_le_self`, `Nat.lt_pow_succ_log_self`, `Finset.dvd_lcm`, `Finset.lcm_insert`,
`Nat.factorization_lcm`, `Nat.Prime.pow_dvd_iff_le_factorization`, `Nat.Prime.dvd_of_dvd_pow`.
-/

namespace Erdos269

theorem lcm_factorization_le (f : ℕ → ℕ) (s : Finset ℕ) (hf : ∀ i ∈ s, f i ≠ 0) (q e : ℕ)
    (h : ∀ i ∈ s, (f i).factorization q ≤ e) : (s.lcm f).factorization q ≤ e := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.lcm_insert]
    have h1 : f i ≠ 0 := hf i (Finset.mem_insert_self _ _)
    have h2 : s.lcm f ≠ 0 := by
      rw [Ne, Finset.lcm_eq_zero_iff]
      simp only [not_exists, not_and]
      intro x hx hx0
      exact hf x (Finset.mem_insert_of_mem hx) hx0
    have h3 : (GCDMonoid.lcm (f i) (s.lcm f)) = Nat.lcm (f i) (s.lcm f) := rfl
    rw [h3, Nat.factorization_lcm h1 h2]
    simp only [Finsupp.sup_apply]
    exact max_le (h i (Finset.mem_insert_self _ _))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)) (fun x hx => h x (Finset.mem_insert_of_mem hx)))


theorem factorization_partialLcm (P : Set ℕ) (h : ∀ p ∈ P, p.Prime) (h_inf : P.Infinite)
    {q : ℕ} (hq : q ∈ P) (n : ℕ) :
    (partialLcm P (n + 1)).factorization q = Nat.log q (a P n) := by
  obtain ⟨hmono, hmem, hall⟩ := a_enum P h h_inf
  obtain ⟨hpos, -⟩ := partialLcm_pos_and_dvd P h h_inf
  have hqp : q.Prime := h q hq
  have hq1 : 1 < q := hqp.one_lt
  have hLne : partialLcm P (n + 1) ≠ 0 := (hpos (n + 1)).ne'
  have han : a P n ≠ 0 := (hmem n).1.ne'
  apply le_antisymm
  · -- every member of the lcm has q-exponent at most `Nat.log q (a P n)`
    unfold partialLcm
    apply lcm_factorization_le
    · intro i hi
      exact (hmem i).1.ne'
    · intro i hi
      have hin : i ≤ n := by
        have := Finset.mem_range.1 hi
        omega
      have hai : a P i ≤ a P n := hmono.monotone hin
      have hne : a P i ≠ 0 := (hmem i).1.ne'
      have hdvd : q ^ (a P i).factorization q ∣ a P i := Nat.ordProj_dvd _ _
      have hle : q ^ (a P i).factorization q ≤ a P i := Nat.le_of_dvd (hmem i).1 hdvd
      exact Nat.le_log_of_pow_le hq1 (hle.trans hai)
  · -- `q ^ e` is smooth, so it is some `a P i` with `i ≤ n`, which divides the lcm
    set e := Nat.log q (a P n) with he
    have hle : q ^ e ≤ a P n := Nat.pow_log_le_self q han
    have hsm : HasPrimeFactorsIn P (q ^ e) := by
      refine ⟨pow_pos hqp.pos e, ?_⟩
      intro r hr hrd
      have := (Nat.prime_dvd_prime_iff_eq hr hqp).1 (hr.dvd_of_dvd_pow hrd)
      rw [this]; exact hq
    obtain ⟨i, hi⟩ := hall _ hsm
    have hin : i ≤ n := by
      by_contra hc
      have := hmono (not_le.1 hc)
      omega
    have hdvd : q ^ e ∣ partialLcm P (n + 1) := by
      rw [← hi]
      exact Finset.dvd_lcm (Finset.mem_range.2 (by omega))
    exact (hqp.pow_dvd_iff_le_factorization hLne).1 hdvd

end Erdos269
