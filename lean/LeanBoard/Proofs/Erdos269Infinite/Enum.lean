import LeanBoard.Defs.Erdos269

/-!
`a P` enumerates the `P`-smooth numbers: increasing, only smooth values, all smooth values.

Paper proof. `1` and every `p ∈ P` are smooth (the only prime factor of a prime `p` is `p`), so the
set of smooth numbers contains the infinite set `P` and is infinite. The rest is `Nat.nth`.

Mathlib: `Set.Infinite.mono`, `Nat.prime_dvd_prime_iff_eq`, `Nat.nth_strictMono`,
`Nat.nth_mem_of_infinite`, `Nat.nth_count` (needs `DecidablePred`; use `classical`). The infinitude
hypothesis of the `nth` lemmas is written `(Set.ofPred p).Infinite`.
-/

namespace Erdos269


theorem a_enum (P : Set ℕ) (h : ∀ p ∈ P, p.Prime) (h_inf : P.Infinite) :
    StrictMono (a P) ∧ (∀ n, HasPrimeFactorsIn P (a P n)) ∧
      ∀ m, HasPrimeFactorsIn P m → ∃ n, a P n = m := by
  classical
  have hinf : (Set.ofPred (HasPrimeFactorsIn P)).Infinite := by
    refine Set.Infinite.mono ?_ h_inf
    intro p hp
    refine ⟨(h p hp).pos, ?_⟩
    intro q hq hqp
    have : q = p := (Nat.prime_dvd_prime_iff_eq hq (h p hp)).1 hqp
    rw [this]; exact hp
  refine ⟨Nat.nth_strictMono hinf, fun n => Nat.nth_mem_of_infinite hinf n, ?_⟩
  intro m hm
  exact ⟨Nat.count (HasPrimeFactorsIn P) m, Nat.nth_count hm⟩

end Erdos269
