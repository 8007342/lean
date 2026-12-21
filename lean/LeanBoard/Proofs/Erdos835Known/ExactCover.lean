import LeanBoard.Proofs.Erdos835Known.Basic

/-!
Paper proof. Let `C` be the colouring and put `f B = C ⟨B, _⟩` if `#B = k`, anything otherwise.
Fix `T` with `#T = k - 1`. The `k + 1` sets `T ∪ {x}`, `x ∉ T`, are `k`-sets, and two different ones
meet exactly in `T`, so they are adjacent and get different colours. Thus `x ↦ f (T ∪ {x})` is an
injection from the `k + 1` points of `Tᶜ` to `Fin (k + 1)`, hence a bijection: every colour `c`
occurs for exactly one `x`.
Mathlib: `SimpleGraph.Coloring.valid`, `Finset.card_compl`, `Fintype.bijective_iff_injective_and_card`,
`Finset.card_insert_of_notMem`.
-/

open Finset SimpleGraph

namespace Erdos835


theorem exists_isLarge (k : ℕ) (hk : 1 ≤ k) (h : (J(2 * k, k)).Colorable (k + 1)) :
    ∃ f : Finset (Fin (2 * k)) → Fin (k + 1), IsLarge (2 * k) k f := by
  obtain ⟨C⟩ := h
  classical
  let f : Finset (Fin (2 * k)) → Fin (k + 1) := fun B => if hB : #B = k then C ⟨B, hB⟩ else 0
  have hf : ∀ B (hB : #B = k), f B = C ⟨B, hB⟩ := fun B hB => by simp [f, hB]
  refine ⟨f, fun c T hT => ?_⟩
  -- the extension of T by x is a k-set
  have hcardx : ∀ x, x ∉ T → #(insert x T) = k := fun x hx => by
    rw [Finset.card_insert_of_notMem hx]; omega
  -- two different extensions meet exactly in T
  have hinter : ∀ x y, x ∉ T → y ∉ T → x ≠ y → #(insert x T ∩ insert y T) + 1 = k := by
    intro x y hx hy hxy
    have : insert x T ∩ insert y T = T := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exact absurd (h1.symm.trans h2) hxy
        · exact h2
        · exact h1
        · exact h1
      · intro hz
        exact ⟨Or.inr hz, Or.inr hz⟩
    rw [this]; exact hT
  -- distinct extensions get distinct colours
  have hinj : Function.Injective (fun x : {x // x ∉ T} => f (insert x.1 T)) := by
    intro x y hxy
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun e => hne (Subtype.ext e)
    have hadj : (J(2 * k, k)).Adj ⟨insert x.1 T, hcardx _ x.2⟩ ⟨insert y.1 T, hcardx _ y.2⟩ :=
      hinter x.1 y.1 x.2 y.2 hne'
    apply C.valid hadj
    simp only at hxy
    rwa [hf _ (hcardx _ x.2), hf _ (hcardx _ y.2)] at hxy
  have hcard : Fintype.card {x // x ∉ T} = k + 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    omega
  have hbij : Function.Bijective (fun x : {x // x ∉ T} => f (insert x.1 T)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp [hcard]⟩
  obtain ⟨⟨x, hx⟩, hxc⟩ := hbij.2 c
  refine ⟨x, ⟨hx, hxc⟩, fun y ⟨hy, hyc⟩ => ?_⟩
  exact congrArg Subtype.val (hbij.1 (a₁ := ⟨y, hy⟩) (a₂ := ⟨x, hx⟩) (hyc.trans hxc.symm))

end Erdos835
