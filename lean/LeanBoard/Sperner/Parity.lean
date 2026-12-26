import Mathlib

open Finset

namespace LeanBoard.Sperner

private lemma card_u {n : ℕ} : (Finset.univ.erase (Fin.last n) : Finset (Fin (n + 1))).card = n := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private lemma image_insert_erase {α β : Type*} [DecidableEq α] [DecidableEq β]
    (t : Finset α) (c : α → β) {x : α} (hx : x ∈ t) :
    t.image c = insert (c x) ((t.erase x).image c) := by
  calc
    t.image c = (insert x (t.erase x)).image c :=
      congrArg (fun s => s.image c) (Finset.insert_erase hx).symm
    _ = insert (c x) ((t.erase x).image c) := Finset.image_insert c x (t.erase x)

private lemma local_parity {α : Type*} [DecidableEq α] {n : ℕ} (t : Finset α)
    (ht : t.card = n + 1) (c : α → Fin (n + 1)) :
    ((#{r ∈ t.powersetCard n | r.image c = Finset.univ.erase (Fin.last n)} : ℕ) : ZMod 2) =
      if t.image c = Finset.univ then 1 else 0 := by
  let u : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)
  let S₁ : Finset (Finset α) := (t.powersetCard n).filter (fun r => r.image c = u)
  let S₂ : Finset α := t.filter (fun x => (t.erase x).image c = u)
  have hcardS : S₁.card = S₂.card := by
    symm
    refine Finset.card_bij (fun x _ => t.erase x) ?_ ?_ ?_
    · intro x hx
      have hxS := Finset.mem_filter.mp hx
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.erase_subset x t, by rw [Finset.card_erase_of_mem hxS.1, ht]; omega⟩, hxS.2⟩
    · intro x₁ hx₁ x₂ hx₂ h
      exact (Finset.erase_inj t (Finset.mem_filter.mp hx₁).1).mp h
    · intro r hr
      have hrS := Finset.mem_filter.mp hr
      have hrp := Finset.mem_powersetCard.mp hrS.1
      have hdiff : (t \ r).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hrp.1, ht, hrp.2]
        omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
      have hxmem : x ∈ t \ r := by rw [hx]; simp
      have hxt : x ∈ t := (Finset.mem_sdiff.mp hxmem).1
      have hser : t.erase x = r := by
        ext y
        simp only [Finset.mem_erase]
        constructor
        · rintro ⟨hyx, hyt⟩
          by_contra hyr
          have : y ∈ t \ r := Finset.mem_sdiff.mpr ⟨hyt, hyr⟩
          rw [hx] at this
          simp at this
          exact hyx this
        · intro hyr
          exact ⟨fun hyx => by subst hyx; exact (Finset.mem_sdiff.mp hxmem).2 hyr,
            hrp.1 hyr⟩
      refine ⟨x, ?_, hser⟩
      rw [Finset.mem_filter]
      exact ⟨hxt, hser ▸ hrS.2⟩
  change (S₁.card : ZMod 2) = if t.image c = Finset.univ then 1 else 0
  rw [hcardS]
  by_cases hfull : t.image c = Finset.univ
  · rw [if_pos hfull]
    have hinj : Set.InjOn c (t : Set α) := by
      apply Finset.card_image_iff.mp
      rw [hfull, Finset.card_univ, Fintype.card_fin, ht]
    have hS2 : S₂ = t.filter (fun x => c x = Fin.last n) := by
      ext x
      simp only [S₂, Finset.mem_filter]
      constructor
      · rintro ⟨hxt, himg⟩
        refine ⟨hxt, ?_⟩
        have hnot : c x ∉ u := by
          intro hmem
          rw [← himg] at hmem
          obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp hmem
          have hxy : x = y := hinj hxt (Finset.mem_of_mem_erase hy) hyc.symm
          exact (Finset.notMem_erase x t) (hxy ▸ hy)
        simpa [u] using hnot
      · rintro ⟨hxt, hcx⟩
        refine ⟨hxt, ?_⟩
        have hnot : Fin.last n ∉ (t.erase x).image c := by
          intro hmem
          obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp hmem
          have hxy : x = y := hinj hxt (Finset.mem_of_mem_erase hy) (hcx.trans hyc.symm)
          exact (Finset.notMem_erase x t) (hxy ▸ hy)
        have huniv : insert (Fin.last n) ((t.erase x).image c) = (Finset.univ : Finset (Fin (n + 1))) := by
          rw [← hcx, ← image_insert_erase t c hxt, hfull]
        calc
          (t.erase x).image c = (insert (Fin.last n) ((t.erase x).image c)).erase (Fin.last n) :=
            (Finset.erase_insert hnot).symm
          _ = u := by rw [huniv]
    rw [hS2]
    have hex : ∃ x ∈ t, c x = Fin.last n := by
      have : Fin.last n ∈ t.image c := by rw [hfull]; simp
      simpa using (Finset.mem_image.mp this)
    obtain ⟨x₀, hx₀t, hx₀c⟩ := hex
    have hsingle : t.filter (fun x => c x = Fin.last n) = {x₀} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxt, hxc⟩
        exact hinj hxt hx₀t (hxc.trans hx₀c.symm)
      · rintro rfl
        exact ⟨hx₀t, hx₀c⟩
    rw [hsingle, Finset.card_singleton]
    norm_num
  · rw [if_neg hfull]
    have hpar : (S₂.card : ZMod 2) = 0 := by
      have hinjx : ∀ x ∈ S₂, Set.InjOn c ((t.erase x) : Set α) := by
        intro x hx
        apply Finset.injOn_of_card_image_eq
        have hxS := Finset.mem_filter.mp hx
        rw [hxS.2, card_u (n := n), Finset.card_erase_of_mem hxS.1, ht]
        omega
      have himage_eq_u : ∀ x ∈ S₂, t.image c = u := by
        intro x hx
        have hxS := Finset.mem_filter.mp hx
        have hsub : u ⊆ t.image c := by
          rw [← hxS.2]
          exact Finset.image_subset_image (Finset.erase_subset x t)
        have hcu : u.card = n := card_u (n := n)
        have hcard_ge : n ≤ (t.image c).card := by
          simpa [hcu] using Finset.card_le_card hsub
        have hcard_le : (t.image c).card ≤ n + 1 := by
          have h : (t.image c).card ≤ t.card := Finset.card_image_le
          rw [ht] at h
          exact h
        have hcard_ne : (t.image c).card ≠ n + 1 := by
          intro h
          exact hfull (Finset.eq_univ_of_card (t.image c) (by simpa [Fintype.card_fin] using h))
        have hcard_eq : (t.image c).card = n := by omega
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_u, hcard_eq])).symm
      have hpartner : ∀ x ∈ S₂, ∃ y ∈ t.erase x, c y = c x := by
        intro x hx
        have hxS := Finset.mem_filter.mp hx
        have hcxu : c x ∈ u := by
          rw [← himage_eq_u x hx, image_insert_erase t c hxS.1]
          simp
        rw [← hxS.2] at hcxu
        exact Finset.mem_image.mp hcxu
      let g : (x : α) → x ∈ S₂ → α := fun x hx => Classical.choose (hpartner x hx)
      have hg_spec : ∀ x (hx : x ∈ S₂), g x hx ∈ t.erase x ∧ c (g x hx) = c x := by
        intro x hx
        exact Classical.choose_spec (hpartner x hx)
      have hg_mem : ∀ x (hx : x ∈ S₂), g x hx ∈ S₂ := by
        intro x hx
        have hxS := Finset.mem_filter.mp hx
        have hgx := hg_spec x hx
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_of_mem_erase hgx.1, ?_⟩
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hzu
          have hzimg : z ∈ (t.erase x).image c := by
            rw [hxS.2]
            exact hzu
          obtain ⟨w, hw, hwc⟩ := Finset.mem_image.mp hzimg
          have hwxe : w ∈ t.erase x := hw
          by_cases hwy : w = g x hx
          · subst hwy
            exact Finset.mem_image.mpr ⟨x,
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwxe).1.symm, hxS.1⟩,
              hgx.2 ▸ hwc⟩
          · exact Finset.mem_image.mpr ⟨w,
              Finset.mem_erase.mpr ⟨hwy, Finset.mem_of_mem_erase hwxe⟩, hwc⟩
        · have hle : ((t.erase (g x hx)).image c).card ≤ (t.erase (g x hx)).card :=
            Finset.card_image_le
          rw [Finset.card_erase_of_mem (Finset.mem_of_mem_erase hgx.1), ht] at hle
          rw [card_u (n := n)]
          omega
      have hg_ne : ∀ x (hx : x ∈ S₂), g x hx ≠ x := by
        intro x hx
        exact (Finset.mem_erase.mp (hg_spec x hx).1).1
      have hg_inv : ∀ x (hx : x ∈ S₂), g (g x hx) (hg_mem x hx) = x := by
        intro x hx
        have hxS := Finset.mem_filter.mp hx
        have hgx := hg_spec x hx
        have hinjy := hinjx (g x hx) (hg_mem x hx)
        have hx_in : x ∈ t.erase (g x hx) :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hgx.1).1.symm, hxS.1⟩
        have hgg_in : g (g x hx) (hg_mem x hx) ∈ t.erase (g x hx) :=
          (hg_spec (g x hx) (hg_mem x hx)).1
        have hcg : c (g (g x hx) (hg_mem x hx)) = c (g x hx) := (hg_spec (g x hx) (hg_mem x hx)).2
        exact (hinjy hx_in hgg_in (hcg.trans hgx.2).symm).symm
      have hsum := Finset.sum_involution (s := S₂) (f := fun _ => (1 : ZMod 2)) g
        (by intro x hx; decide) (by intro x hx _; exact hg_ne x hx) hg_mem hg_inv
      simpa using hsum
    exact hpar

/-- Statement B of `plan/sperner.md`: the parity of panchromatic cells equals the parity of
boundary doors, for a finite family of (n+1)-sets in which each n-set lies in at most two. -/
theorem sperner_parity {α : Type*} [DecidableEq α] {n : ℕ} (T : Finset (Finset α))
    (hcard : ∀ t ∈ T, #t = n + 1)
    (hridge : ∀ r : Finset α, #r = n → #{t ∈ T | r ⊆ t} ≤ 2)
    (c : α → Fin (n + 1)) :
    #{t ∈ T | t.image c = univ} ≡
      #{r ∈ T.biUnion (powersetCard n) |
        #{t ∈ T | r ⊆ t} = 1 ∧ r.image c = univ.erase (Fin.last n)} [MOD 2] := by
  classical
  let u : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)
  let R : Finset (Finset α) := T.biUnion (fun t => t.powersetCard n)
  let rel (t r : Finset α) : Prop := r ⊆ t ∧ r.image c = u
  have hdouble : (∑ t ∈ T, (Finset.bipartiteAbove rel R t).card) =
      ∑ r ∈ R, (Finset.bipartiteBelow rel T r).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T) (t := R) rel
  have hdoubleZ : (∑ t ∈ T, ((Finset.bipartiteAbove rel R t).card : ZMod 2)) =
      ∑ r ∈ R, ((Finset.bipartiteBelow rel T r).card : ZMod 2) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, hdouble]
  have hlhs : ∀ t ∈ T, (Finset.bipartiteAbove rel R t).card =
      #{r ∈ t.powersetCard n | r.image c = u} := by
    intro t htT
    congr 1
    ext r
    simp only [Finset.mem_bipartiteAbove, rel, R, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨t', ht'T, hrp⟩, hrsub, hrimg⟩
      exact ⟨⟨hrsub, hrp.2⟩, hrimg⟩
    · rintro ⟨⟨hrsub, hrcard⟩, hrimg⟩
      exact ⟨⟨t, htT, ⟨hrsub, hrcard⟩⟩, hrsub, hrimg⟩
  have hr_card : ∀ r ∈ R, r.card = n := by
    intro r hrR
    obtain ⟨t, htT, hrp⟩ := Finset.mem_biUnion.mp hrR
    exact (Finset.mem_powersetCard.mp hrp).2
  have hrhs : ∀ r ∈ R, ((Finset.bipartiteBelow rel T r).card : ZMod 2) =
      (if r.image c = u ∧ #{t ∈ T | r ⊆ t} = 1 then (1 : ZMod 2) else 0) := by
    intro r hrR
    have hrcard : r.card = n := hr_card r hrR
    have hle : #{t ∈ T | r ⊆ t} ≤ 2 := hridge r hrcard
    have hfilter : Finset.bipartiteBelow rel T r =
        (T.filter (fun t => r ⊆ t)).filter (fun t => r.image c = u) := by
      ext t
      simp only [Finset.mem_bipartiteBelow, rel, Finset.mem_filter]
      tauto
    rw [hfilter]
    by_cases himg : r.image c = u
    · have hcard : ((T.filter (fun t => r ⊆ t)).filter (fun t => r.image c = u)).card =
          #{t ∈ T | r ⊆ t} := by
        simp [himg]
      rw [hcard]
      by_cases h1 : #{t ∈ T | r ⊆ t} = 1
      · rw [if_pos ⟨himg, h1⟩, h1]
        norm_num
      · rw [if_neg (by intro h; exact h1 h.2)]
        have h01 : #{t ∈ T | r ⊆ t} = 0 ∨ #{t ∈ T | r ⊆ t} = 2 := by omega
        rcases h01 with h0 | h2
        · rw [h0]; simp
        · rw [h2]; decide
    · have hcard : ((T.filter (fun t => r ⊆ t)).filter (fun t => r.image c = u)).card = 0 := by
        simp [himg]
      rw [hcard]
      rw [if_neg (by intro h; exact himg h.1)]
      simp
  have hL : (∑ t ∈ T, ((Finset.bipartiteAbove rel R t).card : ZMod 2)) =
      ((#{t ∈ T | t.image c = Finset.univ} : ℕ) : ZMod 2) := by
    calc
      (∑ t ∈ T, ((Finset.bipartiteAbove rel R t).card : ZMod 2))
          = ∑ t ∈ T, (if t.image c = Finset.univ then (1 : ZMod 2) else 0) := by
            apply Finset.sum_congr rfl
            intro t htT
            rw [hlhs t htT, local_parity t (hcard t htT) c]
      _ = ((#{t ∈ T | t.image c = Finset.univ} : ℕ) : ZMod 2) := by simp
  have hR : (∑ r ∈ R, ((Finset.bipartiteBelow rel T r).card : ZMod 2)) =
      ((#{r ∈ R | r.image c = u ∧ #{t ∈ T | r ⊆ t} = 1} : ℕ) : ZMod 2) := by
    calc
      (∑ r ∈ R, ((Finset.bipartiteBelow rel T r).card : ZMod 2))
          = ∑ r ∈ R, (if r.image c = u ∧ #{t ∈ T | r ⊆ t} = 1 then (1 : ZMod 2) else 0) := by
            apply Finset.sum_congr rfl
            intro r hrR
            exact hrhs r hrR
      _ = ((#{r ∈ R | r.image c = u ∧ #{t ∈ T | r ⊆ t} = 1} : ℕ) : ZMod 2) := by simp
  have hZ : ((#{t ∈ T | t.image c = Finset.univ} : ℕ) : ZMod 2) =
      ((#{r ∈ R | r.image c = u ∧ #{t ∈ T | r ⊆ t} = 1} : ℕ) : ZMod 2) := by
    rw [← hL, hdoubleZ, hR]
  change #{t ∈ T | t.image c = Finset.univ} ≡
    #{r ∈ R | #{t ∈ T | r ⊆ t} = 1 ∧ r.image c = u} [MOD 2]
  exact (ZMod.natCast_eq_natCast_iff _ _ 2).mp (by
    simpa [and_comm] using hZ)

end LeanBoard.Sperner
