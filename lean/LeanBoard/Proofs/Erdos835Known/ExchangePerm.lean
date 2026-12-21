import LeanBoard.Proofs.Erdos835Known.Basic

/-!
Paper proof. Let `H = leftHalf k`, not in `D`. For `i`, the set `H.erase i` has `k - 1` points, so
there is exactly one `x` outside it with `D (insert x (H.erase i))`. `x = i` would give `D H`, so
`x` is in the right half: `x = natAdd k (φ i)`, and `φ i` is the only `j` with `D (exch k i j)`.
`φ` is injective: if `φ i = φ i' = j` with `i ≠ i'`, then `T = insert j (H \ {i, i'})` has `k - 1`
points and extends to `D`-sets by both `i'` and `i`. Injective on `Fin k` implies bijective.
Mathlib: `Equiv.ofBijective`, `Finite.injective_iff_bijective`, `Fin.addCases`, `Finset.insert_erase`.
-/

open Finset

namespace Erdos835


theorem IsDesign.exists_perm {k : ℕ} {D : Finset (Fin (k + k)) → Prop} (hD : IsDesign (k + k) k D)
    (h : ¬ D (leftHalf k)) : ∃ φ : Equiv.Perm (Fin k), ∀ i j, D (exch k i j) ↔ j = φ i := by
  have hcard : #(leftHalf k) = k := by
    simp [leftHalf, Finset.card_image_of_injective _ (Fin.castAdd_injective k k)]
  have hmemL : ∀ a, Fin.castAdd k a ∈ leftHalf k := fun a => by simp [leftHalf]
  have hnatL : ∀ j, Fin.natAdd k j ∉ leftHalf k := by
    intro j hj
    simp only [leftHalf, Finset.mem_image, Finset.mem_univ, true_and] at hj
    obtain ⟨a, ha⟩ := hj
    have := congrArg Fin.val ha
    simp at this
    omega
  have hTcard : ∀ i, #((leftHalf k).erase (Fin.castAdd k i)) + 1 = k := by
    intro i
    rw [Finset.card_erase_of_mem (hmemL i), hcard]
    have := i.2
    omega
  -- uniqueness of the right point for a fixed left point
  have huniq : ∀ i j j', D (exch k i j) → D (exch k i j') → j = j' := by
    intro i j j' h1 h2
    obtain ⟨x, _, hx⟩ := hD _ (hTcard i)
    have e1 := hx _ ⟨fun hm => hnatL j (Finset.mem_of_mem_erase hm), h1⟩
    have e2 := hx _ ⟨fun hm => hnatL j' (Finset.mem_of_mem_erase hm), h2⟩
    have := e1.trans e2.symm
    simpa [Fin.ext_iff] using this
  -- existence of a right point for each left point
  have hex : ∀ i, ∃ j, D (exch k i j) := by
    intro i
    obtain ⟨x, ⟨hx1, hx2⟩, _⟩ := hD _ (hTcard i)
    induction x using Fin.addCases with
    | left a =>
      have ha : a = i := by
        by_contra hne
        exact hx1 (Finset.mem_erase.2 ⟨fun e => hne (Fin.castAdd_injective _ _ e), hmemL a⟩)
      subst ha
      rw [Finset.insert_erase (hmemL a)] at hx2
      exact absurd hx2 h
    | right j => exact ⟨j, hx2⟩
  -- different left points have different right partners
  have hinj : ∀ i i' j, D (exch k i j) → D (exch k i' j) → i = i' := by
    intro i i' j h1 h2
    by_contra hne
    have hne' : Fin.castAdd k i' ≠ Fin.castAdd k i := fun e => hne (Fin.castAdd_injective _ _ e).symm
    have hne'' : Fin.castAdd k i ≠ Fin.castAdd k i' := fun e => hne (Fin.castAdd_injective _ _ e)
    set T : Finset (Fin (k + k)) :=
      insert (Fin.natAdd k j) (((leftHalf k).erase (Fin.castAdd k i)).erase (Fin.castAdd k i')) with hT
    have hi' : Fin.castAdd k i' ∈ (leftHalf k).erase (Fin.castAdd k i) :=
      Finset.mem_erase.2 ⟨hne', hmemL i'⟩
    have hi : Fin.castAdd k i ∈ (leftHalf k).erase (Fin.castAdd k i') :=
      Finset.mem_erase.2 ⟨hne'', hmemL i⟩
    have hTc : #T + 1 = k := by
      rw [hT, Finset.card_insert_of_notMem, Finset.card_erase_of_mem hi']
      · have := hTcard i
        have := Finset.card_pos.2 ⟨_, hi'⟩
        omega
      · exact fun hm => hnatL j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
    obtain ⟨x, _, hx⟩ := hD T hTc
    have e1 : Fin.castAdd k i' = x := by
      apply hx
      refine ⟨?_, ?_⟩
      · intro hm
        rw [hT, Finset.mem_insert] at hm
        rcases hm with hm | hm
        · exact hnatL j (hm ▸ hmemL i')
        · simp at hm
      · convert h1 using 1
        rw [hT, exch, Finset.insert_comm, Finset.insert_erase hi']
    have e2 : Fin.castAdd k i = x := by
      apply hx
      refine ⟨?_, ?_⟩
      · intro hm
        rw [hT, Finset.mem_insert] at hm
        rcases hm with hm | hm
        · exact hnatL j (hm ▸ hmemL i)
        · exact (Finset.mem_erase.1 (Finset.mem_of_mem_erase hm)).1 rfl
      · convert h2 using 1
        rw [hT, exch, Finset.erase_right_comm, Finset.insert_comm, Finset.insert_erase hi]
    exact hne'' (e2.trans e1.symm)
  choose φ hφ using hex
  have hφinj : Function.Injective φ := fun i i' e => hinj i i' (φ i) (hφ i) (e ▸ hφ i')
  refine ⟨Equiv.ofBijective φ (Finite.injective_iff_bijective.1 hφinj), fun i j => ⟨fun hij => ?_, fun hij => ?_⟩⟩
  · exact huniq i j (φ i) hij (hφ i)
  · subst hij; exact hφ i

end Erdos835
