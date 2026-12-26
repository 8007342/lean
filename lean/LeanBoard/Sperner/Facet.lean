import Mathlib

/-! The part of a triangulated simplex on one facet is a triangulation of that facet.
Step C6 of `plan/sperner.md`, section 6. -/

namespace LeanBoard.Sperner

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- If a linear map is at most `c` on a finite set and equals `c` at a point of its convex hull,
then that point is in the convex hull of the elements where the map equals `c`. -/
theorem mem_convexHull_filter_eq (g : E →ₗ[ℝ] ℝ) (c : ℝ) (t : Finset E) (ht : ∀ y ∈ t, g y ≤ c) {x : E}
    (hx : x ∈ convexHull ℝ (t : Set E)) (hgx : g x = c) :
    x ∈ convexHull ℝ ((t.filter fun y => g y = c : Finset E) : Set E) := by
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx
  have hsum : ∑ y ∈ t, w y * (c - g y) = 0 := by
    have h : ∑ y ∈ t, w y * g y = c := by
      rw [← hgx, ← hwx, map_sum]
      simp
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, h, one_mul, sub_self]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    fun y hy => mul_nonneg (hw0 y hy) (sub_nonneg.2 (ht y hy))).1 hsum
  have key : ∀ y ∈ t, w y ≠ 0 → g y = c := fun y hy hne =>
    (sub_eq_zero.1 ((mul_eq_zero.1 (hz y hy)).resolve_left hne)).symm
  refine Finset.mem_convexHull'.2 ⟨w, fun y hy => hw0 y (Finset.mem_filter.1 hy).1, ?_, ?_⟩
  · rw [Finset.sum_filter_of_ne key, hw1]
  · rw [Finset.sum_filter_of_ne fun y hy hne => key y hy fun h0 => hne (by rw [h0, zero_smul]), hwx]

/-- A linear map that is constant on the facet opposite `v i` and smaller at `v i`. -/
theorem exists_facet_functional (v : Fin (n + 1) → E) (hv : AffineIndependent ℝ v) (i : Fin (n + 1)) :
    ∃ (g : E →ₗ[ℝ] ℝ) (c : ℝ), g (v i) < c ∧ ∀ j, j ≠ i → g (v j) = c := by
  have hl := (affineIndependent_iff_linearIndependent_vsub ℝ v i).1 hv
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 hl)
  let g : E →ₗ[ℝ] ℝ := (Finsupp.linearCombination ℝ fun _ => (1 : ℝ)).comp r
  refine ⟨g, g (v i) + 1, by linarith, fun j hj => ?_⟩
  have h1 : r (v j - v i) = Finsupp.single ⟨j, hj⟩ 1 := by
    simpa using LinearMap.congr_fun hr (Finsupp.single ⟨j, hj⟩ 1)
  have h2 : g (v j - v i) = 1 := by simp [g, h1]
  rw [map_sub] at h2
  linarith

/-- A point of the simplex is on the facet opposite `v i` if and only if the functional takes its top value there. -/
theorem mem_facet_iff (v : Fin (n + 1) → E) (i : Fin (n + 1)) (g : E →ₗ[ℝ] ℝ) (c : ℝ) (hi : g (v i) < c)
    (hg : ∀ j, j ≠ i → g (v j) = c) {x : E} (hx : x ∈ convexHull ℝ (Set.range v)) :
    x ∈ convexHull ℝ (v '' {i}ᶜ) ↔ g x = c := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine convexHull_min (t := {y | g y = c}) ?_ (convex_hyperplane g.isLinear c) h
    rintro _ ⟨j, hj, rfl⟩
    exact hg j hj
  · have hle : ∀ y ∈ Finset.univ.image v, g y ≤ c := by
      intro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      by_cases hj : j = i
      · exact hj ▸ hi.le
      · exact (hg j hj).le
    refine convexHull_mono ?_ (mem_convexHull_filter_eq g c (Finset.univ.image v) hle (by simpa using hx) h)
    intro y hy
    obtain ⟨hy, hyc⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨j, fun hj => hi.ne (by rwa [Set.mem_singleton_iff.1 hj] at hyc), rfl⟩

/-- C6: the faces inside the facet opposite `v i` form a complex whose space is that facet. -/
theorem exists_facet_complex (v : Fin (n + 1) → E) (hv : AffineIndependent ℝ v) (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.space = convexHull ℝ (Set.range v)) (i : Fin (n + 1)) :
    ∃ L : Geometry.SimplicialComplex ℝ E, L.faces = {s ∈ K.faces | (s : Set E) ⊆ convexHull ℝ (v '' {i}ᶜ)} ∧
      L.space = convexHull ℝ (v '' {i}ᶜ) := by
  classical
  obtain ⟨g, c, hi, hg⟩ := exists_facet_functional v hv i
  let L : Geometry.SimplicialComplex ℝ E :=
    { faces := {s ∈ K.faces | (s : Set E) ⊆ convexHull ℝ (v '' {i}ᶜ)}
      isRelLowerSet_faces := fun s hs => ⟨K.nonempty_of_mem_faces hs.1, fun t hts ht =>
        ⟨K.down_closed hs.1 hts ht, (Finset.coe_subset.2 hts).trans hs.2⟩⟩
      indep := fun hs => K.indep hs.1
      inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 }
  refine ⟨L, rfl, Set.Subset.antisymm (fun x hx => ?_) fun x hx => ?_⟩
  · obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    exact convexHull_min hs.2 (convex_convexHull ℝ _) hxs
  · have hxv : x ∈ convexHull ℝ (Set.range v) := convexHull_mono (Set.image_subset_range _ _) hx
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 (hK ▸ hxv)
    have hsv : ∀ y ∈ s, y ∈ convexHull ℝ (Set.range v) := fun y hy => hK ▸ K.subset_space hs hy
    have hle : ∀ y ∈ s, g y ≤ c := by
      intro y hy
      refine convexHull_min (t := {y | g y ≤ c}) ?_ (convex_halfSpace_le g.isLinear c) (hsv y hy)
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = i
      · exact hj ▸ hi.le
      · exact (hg j hj).le
    have hx' := mem_convexHull_filter_eq g c s hle hxs ((mem_facet_iff v i g c hi hg hxv).1 hx)
    refine Geometry.SimplicialComplex.mem_space_iff.2 ⟨_, ⟨K.down_closed hs (Finset.filter_subset _ s) ?_, ?_⟩, hx'⟩
    · exact Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hx'⟩)
    · intro y hy
      obtain ⟨hys, hyc⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
      exact (mem_facet_iff v i g c hi hg (hsv y hys)).2 hyc

end LeanBoard.Sperner
