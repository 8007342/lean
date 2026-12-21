import LeanBoard.Defs.Erdos269
import LeanBoard.Proofs.Erdos269Infinite.Enum
import LeanBoard.Proofs.Erdos269Infinite.PartialLcm
import LeanBoard.Proofs.Erdos269Infinite.FactorizationLcm

/-!
When the prime `p = a_N` arrives, the lcm gains the factor `p`, and once a larger `p' ∈ P` has
arrived too, it has gained `p * p'`.

Paper proof. `N ≠ 0`, because `a_0 = 1` is not prime (`1` is smooth and is the least smooth number).
Write `N = n + 1`; then `a_n < p < p'`, so by `factorization_partialLcm` the exponents of `p` and `p'`
in `L_N` are `Nat.log _ (a_n) = 0`, i.e. neither prime divides `L_N`. But `L_N ∣ L_{N+1+j}`, and
`p = a_N` divides `L_{N+1+j}`; if `p' ≤ a_{N+j}` then `p'` is some `a_i` with `i ≤ N + j`, so it
divides too. Pairwise coprime divisors multiply.

Mathlib: `Nat.Coprime.mul_dvd_of_dvd_of_dvd`, `Nat.Prime.coprime_iff_not_dvd`, `Nat.coprime_primes`,
`Nat.Prime.dvd_iff_one_le_factorization`, `Nat.log_of_lt`, `Finset.dvd_lcm`.
-/

namespace Erdos269


theorem tail_lcm_one (P : Set ℕ) (h : ∀ p ∈ P, p.Prime) (h_inf : P.Infinite)
    {p N : ℕ} (hp : p ∈ P) (hN : a P N = p) (j : ℕ) :
    p * partialLcm P N ∣ partialLcm P (N + 1 + j) ∧
      ∀ p' ∈ P, p < p' → p' ≤ a P (N + j) →
        p * p' * partialLcm P N ∣ partialLcm P (N + 1 + j) := by
  obtain ⟨hmono, hmem, hall⟩ := a_enum P h h_inf
  obtain ⟨hpos, hdvd⟩ := partialLcm_pos_and_dvd P h h_inf
  have hpp : p.Prime := h p hp
  -- `p` does not divide `L_N`, and a larger `p' ∈ P` neither
  have hnd : ∀ r ∈ P, p ≤ r → ¬ r ∣ partialLcm P N := by
    intro r hr hpr hdr
    have hrp : r.Prime := h r hr
    rcases N with _ | n
    · have h1 : partialLcm P 0 = 1 := by simp [partialLcm]
      rw [h1] at hdr
      exact hrp.one_lt.ne' (Nat.dvd_one.1 hdr)
    · have hf := factorization_partialLcm P h h_inf hr n
      have hlt : a P n < r := by
        have h1 : a P n < a P (n + 1) := hmono (Nat.lt_succ_self n)
        have hN' : a P (n + 1) = p := hN
        omega
      rw [Nat.log_of_lt hlt] at hf
      have hne : partialLcm P (n + 1) ≠ 0 := (hpos _).ne'
      have := (hrp.dvd_iff_one_le_factorization hne).1 hdr
      omega
  have hp_dvd : p ∣ partialLcm P (N + 1 + j) := by
    rw [← hN]
    exact Finset.dvd_lcm (Finset.mem_range.2 (by omega))
  have hL : partialLcm P N ∣ partialLcm P (N + 1 + j) := hdvd _ _ (by omega)
  have h1 : p * partialLcm P N ∣ partialLcm P (N + 1 + j) := by
    have hc : Nat.Coprime p (partialLcm P N) :=
      (Nat.Prime.coprime_iff_not_dvd hpp).2 (hnd p hp le_rfl)
    exact hc.mul_dvd_of_dvd_of_dvd hp_dvd hL
  refine ⟨h1, ?_⟩
  intro p' hp' hlt hle
  have hp'p : p'.Prime := h p' hp'
  have hp'_dvd : p' ∣ partialLcm P (N + 1 + j) := by
    obtain ⟨i, hi⟩ := hall p' ⟨hp'p.pos, fun r hr hrd => by
      rw [(Nat.prime_dvd_prime_iff_eq hr hp'p).1 hrd]; exact hp'⟩
    have hiN : i ≤ N + j := by
      by_contra hc
      have := hmono (not_le.1 hc)
      omega
    rw [← hi]
    exact Finset.dvd_lcm (Finset.mem_range.2 (by omega))
  have hcop : Nat.Coprime p' (p * partialLcm P N) := by
    apply Nat.Coprime.mul_right
    · exact (Nat.coprime_primes hp'p hpp).2 (by omega)
    · exact (Nat.Prime.coprime_iff_not_dvd hp'p).2 (hnd p' hp' hlt.le)
  have : p' * (p * partialLcm P N) ∣ partialLcm P (N + 1 + j) :=
    hcop.mul_dvd_of_dvd_of_dvd hp'_dvd h1
  calc p * p' * partialLcm P N = p' * (p * partialLcm P N) := by ring
    _ ∣ _ := this

end Erdos269
