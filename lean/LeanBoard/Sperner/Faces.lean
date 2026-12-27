import Mathlib

open Finset

namespace LeanBoard.Sperner

theorem face_card_le {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (v : Fin (n + 1) → E) (hv : AffineIndependent ℝ v)
    (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.space = convexHull ℝ (Set.range v))
    {s : Finset E} (hs : s ∈ K.faces) : s.card ≤ n + 1 := by
  classical
  let t : Finset E := Finset.univ.image v
  have ht : (t : Set E) = Set.range v := by simp [t]
  have hsub : (s : Set E) ⊆ affineSpan ℝ (t : Set E) := by
    rw [ht]
    intro x hx
    exact convexHull_subset_affineSpan (Set.range v) (by
      rw [← hK]
      exact K.subset_space hs hx)
  have hle := AffineIndependent.card_le_card_of_subset_affineSpan (K.indep hs) hsub
  have htc : t.card = n + 1 := by
    dsimp [t]
    rw [Finset.card_image_of_injective _ hv.injective]
    simp
  omega

theorem panchromatic_card_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (v : Fin (n + 1) → E) (hv : AffineIndependent ℝ v)
    (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.space = convexHull ℝ (Set.range v))
    {s : Finset E} (hs : s ∈ K.faces) (c : E → Fin (n + 1))
    (hc : Set.SurjOn c s Set.univ) : s.card = n + 1 := by
  have hle := face_card_le v hv K hK hs
  have hge : n + 1 ≤ s.card := by
    have himage : (Finset.univ : Finset (Fin (n + 1))) ⊆ s.image c := by
      intro i hi
      rcases hc (Set.mem_univ i) with ⟨x, hx, rfl⟩
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have h1 : (Finset.univ : Finset (Fin (n + 1))).card ≤ (s.image c).card :=
      Finset.card_le_card himage
    have h2 : (s.image c).card ≤ s.card := Finset.card_image_le
    simpa [Finset.card_univ, Fintype.card_fin] using le_trans h1 h2
  omega

end LeanBoard.Sperner
