import LeanBoard.Proofs.Erdos835Known.ExactCover
import LeanBoard.Proofs.Erdos835Known.Divisibility
import LeanBoard.Proofs.Erdos835Known.ExchangePerm
import LeanBoard.Proofs.Erdos835Known.Relabel
import LeanBoard.Proofs.Erdos835Known.EvenDerangement4
import LeanBoard.Proofs.Erdos835Known.EvenDerangement6
import LeanBoard.Proofs.Erdos835Known.CoreK4
import LeanBoard.Proofs.Erdos835Known.CoreK6Type33
import LeanBoard.Proofs.Erdos835Known.CoreK6Type42

/-!
# Erdős 835, the known cases 3 ≤ k ≤ 8

A colouring with `k + 1` colours splits the `k`-sets into `k + 1` Steiner systems `S(k-1, k, 2k)`.
For `k = 3, 5, 7, 8` one such system already fails a divisibility condition. For `k = 4, 6` a sign
argument shows that three pairwise disjoint systems cannot all avoid the same `k`-set.
-/

open Finset SimpleGraph

namespace Erdos835

/-- The sign argument: if two colour classes always exchange the left half by an odd relative
permutation, three classes that all avoid the left half are impossible. -/
theorem sign_argument {k : ℕ} (hk : 3 ≤ k) (f : Finset (Fin (k + k)) → Fin (k + 1))
    (hf : IsLarge (k + k) k f)
    (odd : ∀ (c d : Fin (k + 1)), c ≠ d → ∀ φ ψ : Equiv.Perm (Fin k),
      (∀ i, f (exch k i (φ i)) = c) → (∀ i, f (exch k i (ψ i)) = d) →
      Equiv.Perm.sign (φ⁻¹ * ψ) ≠ 1) : False := by
  have h3 : 2 < #((univ : Finset (Fin (k + 1))).erase (f (leftHalf k))) := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 h3
  have hp : ∀ x ∈ (univ : Finset (Fin (k + 1))).erase (f (leftHalf k)),
      ∃ φ : Equiv.Perm (Fin k), ∀ i, f (exch k i (φ i)) = x := fun x hx => by
    obtain ⟨φ, hφ⟩ := (hf x).exists_perm (ne_of_mem_erase hx).symm
    exact ⟨φ, fun i => (hφ i _).2 rfl⟩
  obtain ⟨φ, hφ⟩ := hp a ha
  obtain ⟨ψ, hψ⟩ := hp b hb
  obtain ⟨χ, hχ⟩ := hp c hc
  have h1 := odd a b hab φ ψ hφ hψ
  have h2 := odd a c hac φ χ hφ hχ
  have h4 := odd b c hbc ψ χ hψ hχ
  simp only [map_mul, map_inv] at h1 h2 h4
  rcases Int.units_eq_one_or (Equiv.Perm.sign φ) with e1 | e1 <;>
  rcases Int.units_eq_one_or (Equiv.Perm.sign ψ) with e2 | e2 <;>
  rcases Int.units_eq_one_or (Equiv.Perm.sign χ) with e3 | e3 <;>
  simp [e1, e2, e3] at h1 h2 h4

/-- The relative permutation of two different classes has no fixed point. -/
theorem rel_ne {k : ℕ} {f : Finset (Fin (k + k)) → Fin (k + 1)} {c d : Fin (k + 1)} (hcd : c ≠ d)
    {φ ψ : Equiv.Perm (Fin k)} (hφ : ∀ i, f (exch k i (φ i)) = c)
    (hψ : ∀ i, f (exch k i (ψ i)) = d) (i : Fin k) : (φ⁻¹ * ψ) i ≠ i := by
  intro h
  have h' : ψ i = φ i := by
    have := congrArg φ h
    simpa using this
  exact hcd ((hφ i).symm.trans (h' ▸ hψ i))

/-- Move a relative permutation to a standard form `π`. -/
theorem standardise {k : ℕ} {f : Finset (Fin (k + k)) → Fin (k + 1)} (hf : IsLarge (k + k) k f)
    {c d : Fin (k + 1)} {φ ψ τ : Equiv.Perm (Fin k)} (hφ : ∀ i, f (exch k i (φ i)) = c)
    (hψ : ∀ i, f (exch k i (ψ i)) = d) {π : Fin k → Fin k}
    (hτ : ∀ i, (φ⁻¹ * ψ) (τ i) = τ (π i)) :
    ∃ g : Finset (Fin (k + k)) → Fin (k + 1), IsLarge (k + k) k g ∧
      (∀ i, g (exch k i i) = c) ∧ ∀ i, g (exch k i (π i)) = d := by
  obtain ⟨g, hg, h⟩ := hf.relabel τ (φ * τ)
  refine ⟨g, hg, fun i => ?_, fun i => ?_⟩
  · rw [h]; exact hφ (τ i)
  · have e : (φ * τ) (π i) = ψ (τ i) := by
      rw [Equiv.Perm.mul_apply, ← hτ i]; simp
    rw [h, e]; exact hψ (τ i)

theorem no_large4 (f : Finset (Fin (4 + 4)) → Fin (4 + 1)) (hf : IsLarge (4 + 4) 4 f) : False := by
  refine sign_argument (by norm_num) f hf fun c d hcd φ ψ hφ hψ hs => ?_
  obtain ⟨τ, hτ⟩ := evenDerangement4 _ (rel_ne hcd hφ hψ) hs
  obtain ⟨g, hg, h1, h2⟩ := standardise hf hφ hψ hτ
  exact no_type22 (hg c) (hg d) (fun B h h' => hcd (h.symm.trans h')) h1 h2

theorem no_large6 (f : Finset (Fin (6 + 6)) → Fin (6 + 1)) (hf : IsLarge (6 + 6) 6 f) : False := by
  refine sign_argument (by norm_num) f hf fun c d hcd φ ψ hφ hψ hs => ?_
  rcases evenDerangement6 _ (rel_ne hcd hφ hψ) hs with ⟨τ, hτ⟩ | ⟨τ, hτ⟩
  · obtain ⟨g, hg, h1, h2⟩ := standardise hf hφ hψ hτ
    exact no_type33 (hg c) (hg d) (fun B h h' => hcd (h.symm.trans h')) h1 h2
  · obtain ⟨g, hg, h1, h2⟩ := standardise hf hφ hψ hτ
    exact no_type42 (hg c) (hg d) (fun B h h' => hcd (h.symm.trans h')) h1 h2

/-- For $3 \leq k \leq 8$, the chromatic number of $J(2k, k)$ is greater than $k+1$. -/
theorem johnsonGraph_2k_k_chromaticNumber_known_cases (k : ℕ) (hk : 3 ≤ k) (hk' : k ≤ 8) :
    J(2 * k, k).chromaticNumber > k + 1 := by
  by_contra hcon
  have hcol : (J(2 * k, k)).Colorable (k + 1) := by
    rw [← chromaticNumber_le_iff_colorable]
    push_cast
    exact not_lt.1 hcon
  obtain ⟨f, hf⟩ := exists_isLarge k (by omega) hcol
  have hdvd := (hf 0).dvd_choose (by omega)
  interval_cases k
  · exact absurd (hdvd 1 (by norm_num)) (by decide)
  · exact no_large4 f hf
  · exact absurd (hdvd 3 (by norm_num)) (by decide)
  · exact no_large6 f hf
  · exact absurd (hdvd 5 (by norm_num)) (by decide)
  · exact absurd (hdvd 5 (by norm_num)) (by decide)

end Erdos835
