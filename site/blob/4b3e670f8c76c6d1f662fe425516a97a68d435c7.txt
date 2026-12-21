import LeanBoard.Proofs.Erdos835Known.Basic

/-!
Paper proof. Fix `S` with `#S = i` (possible as `i < k ≤ n`). Count pairs `(T, B)` with
`S ⊆ T ⊆ B`, `#T = k - 1`, `#B = k`, `D B`. Each of the `(n-i).choose (k-1-i)` sets `T` lies in
exactly one such `B` (`IsDesign`); each `B ⊇ S` contains `k - i` such `T`, namely `B.erase x` for
`x ∈ B \ S`. So `(n-i).choose (k-1-i) = (k-i) * #{B | S ⊆ B, #B = k, D B}`.
Mathlib: `Finset.card_powersetCard`, `Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow`,
`Finset.card_eq_sum_card_fiberwise`, `Finset.exists_subset_card_eq`.
-/

open Finset

namespace Erdos835


theorem IsDesign.dvd_choose {n k : ℕ} {D : Finset (Fin n) → Prop} (hD : IsDesign n k D)
    (hkn : k ≤ n) (i : ℕ) (hi : i < k) : (k - i) ∣ (n - i).choose (k - 1 - i) := by
  classical
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (n := i) (by simp; omega)
  let 𝓣 : Finset (Finset (Fin n)) := (univ.powersetCard (k - 1)).filter (S ⊆ ·)
  let 𝓑 : Finset (Finset (Fin n)) := ((univ.powersetCard k).filter (S ⊆ ·)).filter D
  have hT : #𝓣 = (n - i).choose (k - 1 - i) := by
    rw [Finset.card_filter_powersetCard_subset S univ (k - 1) (Finset.subset_univ _) (by omega)]
    simp [hS]
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun T B : Finset (Fin n) => T ⊆ B) (s := 𝓣) (t := 𝓑)
  -- every T in 𝓣 lies in exactly one B of 𝓑 (this is `IsDesign`)
  have hleft : ∀ T ∈ 𝓣, #(𝓑.bipartiteAbove (fun T B : Finset (Fin n) => T ⊆ B) T) = 1 := by
    intro T hTm
    simp only [𝓣, Finset.mem_filter, Finset.mem_powersetCard] at hTm
    obtain ⟨⟨-, hTc⟩, hST⟩ := hTm
    have hTc' : #T + 1 = k := by omega
    obtain ⟨x, ⟨hx1, hx2⟩, -⟩ := hD T hTc'
    rw [Finset.card_eq_one]
    refine ⟨insert x T, ?_⟩
    ext B
    simp only [Finset.bipartiteAbove, 𝓑, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨⟨-, hBc⟩, hSB⟩, hDB⟩, hTB⟩
      obtain ⟨y, hy, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hTB, by omega⟩
      obtain ⟨z, -, hz⟩ := hD T hTc'
      rw [hz y ⟨hy, hDB⟩, hz x ⟨hx1, hx2⟩]
    · rintro rfl
      refine ⟨⟨⟨⟨Finset.subset_univ _, ?_⟩, hST.trans (Finset.subset_insert _ _)⟩, hx2⟩,
        Finset.subset_insert _ _⟩
      rw [Finset.card_insert_of_notMem hx1]; omega
  -- every B in 𝓑 contains exactly `k - i` sets of 𝓣, namely `B.erase x` for `x ∈ B \ S`
  have hright : ∀ B ∈ 𝓑, #(𝓣.bipartiteBelow (fun T B : Finset (Fin n) => T ⊆ B) B) = k - i := by
    intro B hBm
    simp only [𝓑, Finset.mem_filter, Finset.mem_powersetCard] at hBm
    obtain ⟨⟨⟨-, hBc⟩, hSB⟩, -⟩ := hBm
    have : 𝓣.bipartiteBelow (fun T B : Finset (Fin n) => T ⊆ B) B =
        (B \ S).image (fun x => B.erase x) := by
      ext T
      simp only [Finset.bipartiteBelow, 𝓣, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨⟨-, hTc⟩, hST⟩, hTB⟩
        obtain ⟨x, hx, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hTB, by omega⟩
        refine ⟨x, ⟨Finset.mem_insert_self _ _, fun hxS => hx (hST hxS)⟩, ?_⟩
        exact Finset.erase_insert hx
      · rintro ⟨x, ⟨hxB, hxS⟩, rfl⟩
        refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, Finset.erase_subset _ _⟩
        · rw [Finset.card_erase_of_mem hxB]; omega
        · intro y hy
          exact Finset.mem_erase.2 ⟨fun e => hxS (e ▸ hy), hSB hy⟩
    rw [this, Finset.card_image_of_injOn, Finset.card_sdiff_of_subset hSB]
    · omega
    · intro x hx y hy hxy
      have hx' := (Finset.mem_sdiff.1 hx).1
      have hy' := (Finset.mem_sdiff.1 hy).1
      by_contra hne
      have h1 : y ∈ B.erase x := Finset.mem_erase.2 ⟨fun e => hne e.symm, hy'⟩
      have h2 : B.erase x = B.erase y := hxy
      rw [h2] at h1
      exact (Finset.mem_erase.1 h1).1 rfl
  rw [Finset.sum_congr rfl hleft, Finset.sum_congr rfl hright] at key
  simp at key
  exact ⟨#𝓑, by rw [← hT, key]; ring⟩

end Erdos835
