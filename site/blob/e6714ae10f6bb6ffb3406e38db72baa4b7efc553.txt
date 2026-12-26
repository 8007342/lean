import Mathlib
import LeanBoard.Sperner.Parity
import LeanBoard.Sperner.Incidence

/-! Sperner's lemma for any triangulated simplex. Steps C1 to C3 and C7 of `plan/sperner.md`, section 6. -/

namespace LeanBoard.Sperner

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- C1: a face has at most `n + 1` vertices. -/
theorem face_card_le {n : ℕ} (v : Fin (n + 1) → E) (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.space = convexHull ℝ (Set.range v)) {s : Finset E} (hs : s ∈ K.faces) : s.card ≤ n + 1 := by
  classical
  have h : (s : Set E) ⊆ affineSpan ℝ ((Finset.univ.image v : Finset E) : Set E) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact (K.subset_space hs).trans (hK ▸ convexHull_subset_affineSpan _)
  refine ((K.indep hs).card_le_card_of_subset_affineSpan h).trans (Finset.card_image_le.trans ?_)
  simp

/-- Carrying all colours, said with the image of a finite set. -/
theorem surjOn_univ_iff [DecidableEq E] {n : ℕ} (c : E → Fin (n + 1)) (s : Finset E) :
    Set.SurjOn c s Set.univ ↔ s.image c = Finset.univ := by
  rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.SurjOn, Set.univ_subset_iff]

/-- C1: a face with all colours has exactly `n + 1` vertices. -/
theorem face_card_eq {n : ℕ} (v : Fin (n + 1) → E) (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.space = convexHull ℝ (Set.range v)) (c : E → Fin (n + 1)) {s : Finset E} (hs : s ∈ K.faces)
    (h : Set.SurjOn c s Set.univ) : s.card = n + 1 := by
  classical
  refine le_antisymm (face_card_le v K hK hs) ?_
  have h1 := Finset.card_image_le (s := s) (f := c)
  rwa [(surjOn_univ_iff c s).1 h, Finset.card_univ, Fintype.card_fin] at h1

/-- C3: a vertex on the facet opposite `v i` does not have colour `i`. -/
theorem color_ne_of_mem_facet {n : ℕ} (v : Fin (n + 1) → E) (K : Geometry.SimplicialComplex ℝ E)
    (c : E → Fin (n + 1)) (hc : ∀ x ∈ K.vertices, x ∉ convexHull ℝ (v '' {c x}ᶜ)) {s : Finset E}
    (hs : s ∈ K.faces) {i : Fin (n + 1)} (hi : (s : Set E) ⊆ convexHull ℝ (v '' {i}ᶜ)) {x : E} (hx : x ∈ s) :
    c x ≠ i := by
  rintro rfl
  exact hc x (K.down_closed hs (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x)) (hi hx)

/-- The colour lowered to one colour less; the last colour goes to `0`. -/
noncomputable def lowerColor {m : ℕ} (c : E → Fin (m + 1 + 1)) (x : E) : Fin (m + 1) :=
  if h : c x = Fin.last (m + 1) then 0 else (c x).castPred h

theorem castSucc_lowerColor {m : ℕ} (c : E → Fin (m + 1 + 1)) {x : E} (h : c x ≠ Fin.last (m + 1)) :
    (lowerColor c x).castSucc = c x := by
  simp [lowerColor, h]

/-- A set without the last colour has all lowered colours if and only if it has all colours but the last. -/
theorem surjOn_lowerColor_iff [DecidableEq E] {m : ℕ} (c : E → Fin (m + 1 + 1)) (s : Finset E)
    (hs : ∀ x ∈ s, c x ≠ Fin.last (m + 1)) :
    Set.SurjOn (lowerColor c) s Set.univ ↔ s.image c = Finset.univ.erase (Fin.last (m + 1)) := by
  constructor
  · intro h
    ext j
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨?_, fun hj => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact hs x hx
    · obtain ⟨x, hx, hxj⟩ := h (Set.mem_univ (j.castPred hj))
      exact ⟨x, hx, by rw [← castSucc_lowerColor c (hs x hx), hxj, Fin.castSucc_castPred]⟩
  · intro h j _
    have hj : j.castSucc ∈ s.image c := by
      rw [h]
      exact Finset.mem_erase.2 ⟨(Fin.castSucc_lt_last j).ne, Finset.mem_univ _⟩
    obtain ⟨x, hx, hxj⟩ := Finset.mem_image.1 hj
    exact ⟨x, hx, Fin.castSucc_injective _ (by rw [castSucc_lowerColor c (hs x hx), hxj])⟩

/-- The facet opposite the last vertex is the simplex on the other vertices. -/
theorem image_compl_last {m : ℕ} (v : Fin (m + 1 + 1) → E) :
    v '' {Fin.last (m + 1)}ᶜ = Set.range (v ∘ Fin.castSucc) := by
  rw [Set.range_comp, Fin.range_castSucc]
  congr 1
  ext j
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_setOf_eq, Fin.ext_iff, Fin.val_last]
  omega

/-- The case of a single point. -/
theorem sperner_simplex_zero (v : Fin (0 + 1) → E) (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.space = convexHull ℝ (Set.range v)) (c : E → Fin (0 + 1)) :
    Odd {s ∈ K.faces | Set.SurjOn c s Set.univ}.ncard := by
  have hr : Set.range v = {v 0} := by
    ext x
    simp [Fin.exists_fin_one, eq_comm]
  rw [hr, convexHull_singleton] at hK
  have key : ∀ s ∈ K.faces, s = {v 0} := fun s hs =>
    (Finset.Nonempty.subset_singleton_iff (K.nonempty_of_mem_faces hs)).1
      (Finset.coe_subset.1 (by simpa [hK] using K.subset_space hs))
  have h0 : v 0 ∈ K.space := hK ▸ Set.mem_singleton _
  obtain ⟨s, hs, -⟩ := Geometry.SimplicialComplex.mem_space_iff.1 h0
  have h1 : {s ∈ K.faces | Set.SurjOn c s Set.univ} = {{v 0}} := by
    refine Set.Subset.antisymm (fun t ht => key t ht.1) ?_
    rintro _ rfl
    exact ⟨key s hs ▸ hs, fun j _ => ⟨v 0, by simp, by omega⟩⟩
  rw [h1, Set.ncard_singleton]
  exact odd_one

/-- Sperner's lemma: the number of faces that carry all colours is odd. -/
theorem sperner_simplex {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (v : Fin (n + 1) → E)
    (hv : AffineIndependent ℝ v) (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.space = convexHull ℝ (Set.range v)) (hfin : K.faces.Finite) (c : E → Fin (n + 1))
    (hc : ∀ x ∈ K.vertices, x ∉ convexHull ℝ (v '' {c x}ᶜ)) :
    Odd {s ∈ K.faces | Set.SurjOn c s Set.univ}.ncard := by
  classical
  induction n generalizing K with
  | zero => exact sperner_simplex_zero v K hK c
  | succ m ih =>
    obtain ⟨L, hLf, hLs⟩ := exists_facet_complex v hv K hK (Fin.last (m + 1))
    have hLK : ∀ s ∈ L.faces, s ∈ K.faces ∧ (s : Set E) ⊆ convexHull ℝ (v '' {Fin.last (m + 1)}ᶜ) :=
      fun s hs => by rwa [hLf] at hs
    have hLc : ∀ s ∈ L.faces, ∀ x ∈ s, c x ≠ Fin.last (m + 1) := fun s hs x hx =>
      color_ne_of_mem_facet v K c hc (hLK s hs).1 (hLK s hs).2 hx
    have hLs' : L.space = convexHull ℝ (Set.range (v ∘ Fin.castSucc)) := by rw [hLs, image_compl_last]
    have hodd := ih (v ∘ Fin.castSucc) (hv.comp_embedding Fin.castSuccEmb) L hLs'
      (hfin.subset fun s hs => (hLK s hs).1) (lowerColor c) (by
        intro x hx hmem
        have hxc := hLc {x} hx x (Finset.mem_singleton_self x)
        refine hc x (hLK {x} hx).1 (convexHull_mono ?_ hmem)
        rintro _ ⟨j, hj, rfl⟩
        refine ⟨j.castSucc, fun h => hj ?_, rfl⟩
        exact Fin.castSucc_injective _ ((Set.mem_singleton_iff.1 h).trans (castSucc_lowerColor c hxc).symm))
    let T : Finset (Finset E) := {t ∈ hfin.toFinset | t.card = m + 1 + 1}
    have hT : ∀ t, t ∈ T ↔ t ∈ K.faces ∧ t.card = m + 1 + 1 := fun t => by simp [T]
    have hdeg : ∀ r : Finset E, (T.filter fun t => r ⊆ t).card =
        {t ∈ K.faces | t.card = m + 1 + 1 ∧ r ⊆ t}.ncard := by
      intro r
      rw [← Set.ncard_coe_finset]
      congr 1
      ext t
      simp [hT, and_assoc]
    have hpar := sperner_parity T (fun t ht => ((hT t).1 ht).2)
      (fun r hr => (hdeg r).trans_le (ridge_le_two v hv K hK hfin r hr)) c
    have hleft : {s ∈ K.faces | Set.SurjOn c s Set.univ}.ncard =
        (T.filter fun t => t.image c = Finset.univ).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext t
      simp only [Set.mem_setOf_eq, Finset.coe_filter, hT, ← surjOn_univ_iff]
      exact ⟨fun h => ⟨⟨h.1, face_card_eq v K hK c h.1 h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    have hright : {s ∈ L.faces | Set.SurjOn (lowerColor c) s Set.univ}.ncard =
        ((T.biUnion (Finset.powersetCard (m + 1))).filter fun r =>
          (T.filter fun t => r ⊆ t).card = 1 ∧ r.image c = Finset.univ.erase (Fin.last (m + 1))).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext r
      simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_biUnion, Finset.mem_powersetCard, hdeg]
      constructor
      · rintro ⟨hr, hs⟩
        have hcard := face_card_eq _ L hLs' _ hr hs
        have hone := (ridge_eq_one_iff v hv K hK hfin r (hLK r hr).1 hcard).2 ⟨_, (hLK r hr).2⟩
        obtain ⟨t, ht⟩ := Set.ncard_eq_one.1 hone
        have htm : t ∈ {t ∈ K.faces | t.card = m + 1 + 1 ∧ r ⊆ t} := ht ▸ Set.mem_singleton t
        exact ⟨⟨t, (hT t).2 ⟨htm.1, htm.2.1⟩, htm.2.2, hcard⟩, hone, (surjOn_lowerColor_iff c r (hLc r hr)).1 hs⟩
      · rintro ⟨⟨t, ht, hrt, hcard⟩, hone, him⟩
        have hrK : r ∈ K.faces := K.down_closed ((hT t).1 ht).1 hrt (Finset.card_pos.1 (by omega))
        obtain ⟨i, hi⟩ := (ridge_eq_one_iff v hv K hK hfin r hrK hcard).1 hone
        have hil : i = Fin.last (m + 1) := by
          by_contra hne
          have him' : i ∈ r.image c := him ▸ Finset.mem_erase.2 ⟨hne, Finset.mem_univ i⟩
          obtain ⟨x, hx, hxi⟩ := Finset.mem_image.1 him'
          exact color_ne_of_mem_facet v K c hc hrK hi hx hxi
        have hrL : r ∈ L.faces := by
          rw [hLf]
          exact ⟨hrK, hil ▸ hi⟩
        exact ⟨hrL, (surjOn_lowerColor_iff c r (hLc r hrL)).2 him⟩
    rw [hright] at hodd
    rw [hleft, Nat.odd_iff]
    exact Eq.trans hpar (Nat.odd_iff.1 hodd)

end LeanBoard.Sperner
