import LeanBoard.Proofs.Erdos835Known.Basic

/-!
Paper proof. Let `p` permute the points, acting as `α` on the left half and `β` on the right half
(`p = finSumFinEquiv.symm.trans ((Equiv.sumCongr α β).trans finSumFinEquiv)`), and take
`g B = f (B.map p)`. `g` is large: extensions of `T` by `x` correspond to extensions of `T.map p`
by `p x`. And `(exch k i j).map p = exch k (α i) (β j)`, because `p` fixes the left half as a set.
Mathlib: `finSumFinEquiv`, `Equiv.sumCongr`, `Finset.map_insert`, `Finset.map_erase`,
`Finset.card_map`, `Equiv.existsUnique_congr`.
-/

open Finset

namespace Erdos835


theorem IsLarge.relabel {k : ℕ} {f : Finset (Fin (k + k)) → Fin (k + 1)}
    (hf : IsLarge (k + k) k f) (α β : Equiv.Perm (Fin k)) :
    ∃ g : Finset (Fin (k + k)) → Fin (k + 1), IsLarge (k + k) k g ∧
      ∀ i j, g (exch k i j) = f (exch k (α i) (β j)) := by
  let p : Equiv.Perm (Fin (k + k)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr α β).trans finSumFinEquiv)
  have hl : ∀ i, p (Fin.castAdd k i) = Fin.castAdd k (α i) := by
    intro i
    simp only [p, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
  have hr : ∀ j, p (Fin.natAdd k j) = Fin.natAdd k (β j) := by
    intro j
    simp only [p, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
  refine ⟨fun B => f (B.map p.toEmbedding), ?_, ?_⟩
  · intro c T hT
    have h1 := hf c (T.map p.toEmbedding) (by simpa using hT)
    obtain ⟨y, ⟨hy1, hy2⟩, hu⟩ := h1
    refine ⟨p.symm y, ⟨?_, ?_⟩, ?_⟩
    · intro hx; apply hy1; simpa using Finset.mem_map_of_mem p.toEmbedding hx
    · simpa [Finset.map_insert] using hy2
    · rintro x ⟨hx1, hx2⟩
      have := hu (p x) ⟨?_, ?_⟩
      · simp [← this]
      · simpa using hx1
      · simpa [Finset.map_insert] using hx2
  · intro i j
    have : (exch k i j).map p.toEmbedding = exch k (α i) (β j) := by
      have hH : (leftHalf k).map p.toEmbedding = leftHalf k := by
        ext x
        simp only [leftHalf, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and,
          Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨α a, (hl a).symm⟩
        · rintro ⟨a, rfl⟩; exact ⟨_, ⟨α.symm a, rfl⟩, by simp [hl]⟩
      rw [exch, exch, Finset.map_insert, Finset.map_erase, hH]
      simp only [Equiv.coe_toEmbedding, hl, hr]
    simp only [this]

end Erdos835
