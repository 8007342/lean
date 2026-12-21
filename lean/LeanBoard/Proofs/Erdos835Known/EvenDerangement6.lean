import Mathlib

/-!
Paper proof. The cycle type of a fixed-point-free permutation of 6 points is 6, 4+2, 3+3 or 2+2+2,
with signs -1, 1, 1, -1. So an even one has type 3+3 or 4+2, and permutations of equal cycle type
are conjugate.
Mathlib: `Equiv.Perm.isConj_iff_cycleType_eq`, `Equiv.Perm.sign_of_cycleType`,
`Equiv.Perm.sum_cycleType`, `Equiv.Perm.two_le_of_mem_cycleType`, `isConj_iff`.
Deciding the statement directly is 720 * 720 cases: avoid it.
-/

namespace Erdos835

theorem conj_of_cycleType6 (σ ρ : Equiv.Perm (Fin 6)) (h : ρ.cycleType = σ.cycleType) :
    ∃ τ : Equiv.Perm (Fin 6), ∀ i, ρ (τ i) = τ (σ i) := by
  obtain ⟨τ, hτ⟩ := isConj_iff.1 (Equiv.Perm.isConj_iff_cycleType_eq.2 h.symm)
  refine ⟨τ, fun i => ?_⟩
  have := congrArg (fun p => p (τ i)) hτ
  simpa using this.symm


theorem evenDerangement6 (ρ : Equiv.Perm (Fin 6)) (h : ∀ i, ρ i ≠ i)
    (hs : Equiv.Perm.sign ρ = 1) :
    (∃ τ : Equiv.Perm (Fin 6), ∀ i, ρ (τ i) = τ ((![1, 2, 0, 4, 5, 3] : Fin 6 → Fin 6) i)) ∨
    (∃ τ : Equiv.Perm (Fin 6), ∀ i, ρ (τ i) = τ ((![1, 2, 3, 0, 5, 4] : Fin 6 → Fin 6) i)) := by
  let σ₁ : Equiv.Perm (Fin 6) := ⟨![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4], by decide, by decide⟩
  let σ₂ : Equiv.Perm (Fin 6) := ⟨![1, 2, 3, 0, 5, 4], ![3, 0, 1, 2, 5, 4], by decide, by decide⟩
  have c₁ : σ₁.cycleType = {3, 3} := by decide +kernel
  have c₂ : σ₂.cycleType = {4, 2} := by decide +kernel
  have hsum : ρ.cycleType.sum = 6 := by
    rw [Equiv.Perm.sum_cycleType]
    have : ρ.supportFinset = Finset.univ := by
      ext i; simp [Equiv.Perm.mem_supportFinset_iff, h i]
    simp [this]
  have hge : ∀ n ∈ ρ.cycleType, 2 ≤ n := fun n hn => Equiv.Perm.two_le_of_mem_cycleType hn
  have hsign : Even (ρ.cycleType.sum + Multiset.card ρ.cycleType) := by
    rw [Equiv.Perm.sign_of_cycleType] at hs
    exact (neg_one_pow_eq_one_iff_even (by decide)).1 hs
  have hcard : Multiset.card ρ.cycleType = 2 := by
    have h1 : 2 * Multiset.card ρ.cycleType ≤ 6 := by
      have := Multiset.card_nsmul_le_sum hge
      simp only [smul_eq_mul] at this
      omega
    rw [hsum] at hsign
    obtain ⟨m, hm⟩ := hsign
    have h0 : Multiset.card ρ.cycleType ≠ 0 := by
      intro h0; rw [Multiset.card_eq_zero] at h0; rw [h0] at hsum; simp at hsum
    omega
  have key : ρ.cycleType = {3, 3} ∨ ρ.cycleType = {4, 2} := by
    obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.1 hcard
    rw [hab] at hsum hge ⊢
    have ha := hge a (by simp)
    have hb := hge b (by simp)
    simp at hsum
    have : a ≤ 4 := by omega
    interval_cases a
    · have : b = 4 := by omega
      subst this; right; exact Multiset.pair_comm _ _
    · have : b = 3 := by omega
      subst this; left; rfl
    · have : b = 2 := by omega
      subst this; right; rfl
  rcases key with k | k
  · exact Or.inl (conj_of_cycleType6 σ₁ ρ (by rw [k, c₁]))
  · exact Or.inr (conj_of_cycleType6 σ₂ ρ (by rw [k, c₂]))

end Erdos835
