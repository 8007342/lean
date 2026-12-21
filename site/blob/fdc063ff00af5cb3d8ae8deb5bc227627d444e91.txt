import LeanBoard.Defs.Erdos269
import LeanBoard.Proofs.Erdos269Infinite.Enum
import LeanBoard.Proofs.Erdos269Infinite.PartialLcm
import LeanBoard.Proofs.Erdos269Infinite.FactorizationLcm

/-!
Two fixed primes `r ≠ s` of `P` make the lcm grow quadratically after `p = a_N`.

Paper proof. As in `tail_lcm_one`, `N = n + 1` with `a_n < p`. Let `m = a_{N+j} ≥ p` and
`D = L_{N+1+j} / L_N`, an integer. By `factorization_partialLcm` the exponent of `r` in `D` is
`I - i`, where `I = Nat.log r m` and `i = Nat.log r a_n ≤ I`; likewise `J - k` for `s`; and the
exponent of `p` in `D` is at least `1`. As `r, s, p` are distinct primes,
`r ^ (I - i) * s ^ (J - k) * p ∣ D`. Now `m < r ^ (I + 1) = r ^ (I - i) * r * r ^ i` and
`r ^ i ≤ a_n < p`, so `m ≤ r ^ (I - i) * r * p`; likewise `m ≤ s ^ (J - k) * s * p`. Multiply:
`m ^ 2 ≤ r ^ (I - i) * s ^ (J - k) * r * s * p ^ 2 ≤ D * (r * s * p)`. Multiply by `L_N`.

Mathlib: `Nat.lt_pow_succ_log_self`, `Nat.pow_log_le_self`, `Nat.log_mono_right`,
`Nat.factorization_div`, `Nat.Prime.pow_dvd_iff_le_factorization`, `Nat.coprime_primes`,
`Nat.Coprime.pow`, `Nat.Coprime.mul_dvd_of_dvd_of_dvd`, `Nat.le_of_dvd`.
-/

namespace Erdos269

theorem tail_lcm_two (P : Set ℕ) (h : ∀ p ∈ P, p.Prime) (h_inf : P.Infinite)
    {r s p N : ℕ} (hr : r ∈ P) (hs : s ∈ P) (hp : p ∈ P) (hrs : r ≠ s) (hrp : r < p) (hsp : s < p)
    (hN : a P N = p) (j : ℕ) :
    partialLcm P N * a P (N + j) ^ 2 ≤ r * s * p * partialLcm P (N + 1 + j) := by
  obtain ⟨hmono, -, hsurj⟩ := a_enum P h h_inf
  obtain ⟨hpos, hdvd⟩ := partialLcm_pos_and_dvd P h h_inf
  have hrP := h r hr
  have hsP := h s hs
  have hpP := h p hp
  obtain ⟨k, hk⟩ := hsurj r ⟨hrP.pos, fun q hq hqr => by
    rwa [(Nat.prime_dvd_prime_iff_eq hq hrP).1 hqr]⟩
  have hkN : k < N := hmono.lt_iff_lt.1 (by rw [hk, hN]; exact hrp)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hnp : a P n < p := hN ▸ hmono (Nat.lt_succ_self n)
  have hpm : p ≤ a P (n + 1 + j) := hN ▸ hmono.monotone (Nat.le_add_right _ _)
  rw [show n + 1 + 1 + j = (n + 1 + j) + 1 by ring]
  obtain ⟨D, hD⟩ := hdvd (n + 1) (n + 1 + j + 1) (by omega)
  have hD0 : D ≠ 0 := by
    rintro rfl
    have := hpos (n + 1 + j + 1)
    simp [hD] at this
  have hfac : ∀ q ∈ P, Nat.log q (a P (n + 1 + j)) = Nat.log q (a P n) + D.factorization q := by
    intro q hq
    rw [← factorization_partialLcm P h h_inf hq, ← factorization_partialLcm P h h_inf hq, hD,
      Nat.factorization_mul (hpos _).ne' hD0, Finsupp.add_apply]
  have hbound : ∀ q ∈ P, q < p →
      a P (n + 1 + j) ≤ q ^ D.factorization q * (q * p) := by
    intro q hq hqp
    have h1 := Nat.lt_pow_succ_log_self (h q hq).one_lt (a P (n + 1 + j))
    have h2 : q ^ Nat.log q (a P n) ≤ p := by
      rcases Nat.eq_zero_or_pos (a P n) with h0 | h0
      · simpa [h0] using hpP.one_lt.le
      · exact (Nat.pow_log_le_self q h0.ne').trans hnp.le
    rw [hfac q hq] at h1
    calc a P (n + 1 + j) ≤ q ^ D.factorization q * (q * q ^ Nat.log q (a P n)) := by
          refine h1.le.trans (le_of_eq ?_)
          rw [Nat.succ_eq_add_one]; ring
      _ ≤ _ := by gcongr
  have hpD : p ∣ D := by
    have h1 := hfac p hp
    rw [Nat.log_of_lt hnp, zero_add] at h1
    have h2 : 0 < Nat.log p (a P (n + 1 + j)) := Nat.log_pos hpP.one_lt hpm
    exact Nat.dvd_of_factorization_pos (by omega)
  have hle : r ^ D.factorization r * s ^ D.factorization s * p ≤ D := by
    refine Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) ?_
    have crs := (Nat.coprime_primes hrP hsP).2 hrs
    have crp := (Nat.coprime_primes hrP hpP).2 hrp.ne
    have csp := (Nat.coprime_primes hsP hpP).2 hsp.ne
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (Nat.Coprime.mul_left (crp.pow_left _) (csp.pow_left _))
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow _ _ crs)
        (Nat.ordProj_dvd D r) (Nat.ordProj_dvd D s)) hpD
  rw [hD]
  calc partialLcm P (n + 1) * a P (n + 1 + j) ^ 2
      ≤ partialLcm P (n + 1) * ((r ^ D.factorization r * (r * p)) *
          (s ^ D.factorization s * (s * p))) := by
        rw [sq]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hbound r hr hrp) (hbound s hs hsp))
    _ = r * s * p * (partialLcm P (n + 1) *
          (r ^ D.factorization r * s ^ D.factorization s * p)) := by ring
    _ ≤ _ := by gcongr

end Erdos269
