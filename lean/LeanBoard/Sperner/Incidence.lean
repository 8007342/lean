import Mathlib
import LeanBoard.Sperner.Facet

/-! How the top cells of a triangulated simplex meet along a ridge. Steps C4 and C5 of `plan/sperner.md`, section 6. -/

namespace LeanBoard.Sperner

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- A point of the affine span of a finite set is a weighted sum of the set. -/
theorem exists_weights_of_mem_affineSpan (r : Finset E) {q : E} (hq : q ∈ affineSpan ℝ (r : Set E)) :
    ∃ w : E → ℝ, ∑ x ∈ r, w x = 1 ∧ ∑ x ∈ r, w x • x = q := by
  have hq' : q ∈ affineSpan ℝ (Set.range ((↑) : r → E)) := by simpa using hq
  obtain ⟨w, hw, h⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hq'
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at h
  have he : ∀ i : r, Function.extend Subtype.val w 0 (i : E) = w i :=
    fun i => Subtype.val_injective.extend_apply w 0 i
  refine ⟨Function.extend Subtype.val w 0, ?_, ?_⟩
  · rw [← Finset.sum_coe_sort]
    simpa [he] using hw
  · rw [← Finset.sum_coe_sort r (fun x => Function.extend Subtype.val w 0 x • x), h]
    simp [he]

/-- The centre of a ridge: it can be moved a little in every direction of the ridge, and it is on no proper face. -/
theorem exists_center (r : Finset E) (hr : r.Nonempty) (hri : AffineIndependent ℝ ((↑) : r → E)) :
    ∃ p ∈ convexHull ℝ (r : Set E),
      (∀ q ∈ affineSpan ℝ (r : Set E), ∃ e > 0, ∀ ε : ℝ, 0 ≤ ε → ε ≤ e → p + ε • (q - p) ∈ convexHull ℝ (r : Set E)) ∧
      ∀ s : Finset E, p ∈ convexHull ℝ ((r : Set E) ∩ s) → r ⊆ s := by
  classical
  have hN : (0 : ℝ) < r.card := by exact_mod_cast hr.card_pos
  set N : ℝ := (r.card : ℝ) with hNdef
  have h1 : ∑ x ∈ r, N⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, ← hNdef, mul_inv_cancel₀ hN.ne']
  refine ⟨∑ x ∈ r, N⁻¹ • x, Finset.mem_convexHull'.2 ⟨fun _ => N⁻¹, fun _ _ => by positivity, h1, rfl⟩, ?_, ?_⟩
  · intro q hq
    obtain ⟨w, hw, rfl⟩ := exists_weights_of_mem_affineSpan r hq
    have hM : 0 ≤ ∑ x ∈ r, |w x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    set M := ∑ x ∈ r, |w x| with hMdef
    refine ⟨(1 + N * M)⁻¹, by positivity, fun ε h0 hε => ?_⟩
    refine Finset.mem_convexHull'.2 ⟨fun x => N⁻¹ + ε * (w x - N⁻¹), fun x hx => ?_, ?_, ?_⟩
    · have hx1 : |w x| ≤ M := Finset.single_le_sum (f := fun x => |w x|) (fun _ _ => abs_nonneg _) hx
      have hx2 : -M ≤ w x := (neg_le_neg hx1).trans (neg_abs_le _)
      have h2 : ε * (1 + N * M) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hε (by positivity : 0 ≤ 1 + N * M)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have h3 : N * N⁻¹ = 1 := mul_inv_cancel₀ hN.ne'
      have h4 : ε * -M ≤ ε * w x := mul_le_mul_of_nonneg_left hx2 h0
      have h5 : 0 ≤ N⁻¹ * (1 - ε * (1 + N * M)) := mul_nonneg (by positivity) (by linarith)
      have h6 : N⁻¹ * (1 - ε * (1 + N * M)) = N⁻¹ - ε * N⁻¹ - ε * M * (N * N⁻¹) := by ring
      rw [h6, h3] at h5
      show 0 ≤ N⁻¹ + ε * (w x - N⁻¹)
      linarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hw, h1]
      ring
    · simp only [add_smul, mul_smul, sub_smul, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib]
  · intro s hs y hy
    by_contra hys
    rw [← Finset.coe_inter] at hs
    obtain ⟨u, -, hu1, hu⟩ := Finset.mem_convexHull'.1 hs
    have e1 : ∑ x ∈ r, (if x ∈ s then u x else 0) = 1 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, hu1]
    have e2 : ∑ x ∈ r, (if x ∈ s then u x else 0) • x = ∑ x ∈ r, N⁻¹ • x := by
      simp only [ite_smul, zero_smul]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, hu]
    have := hri.eq_zero_of_sum_eq_zero_subtype (w := fun x => N⁻¹ - if x ∈ s then u x else 0)
      (by rw [Finset.sum_sub_distrib, h1, e1, sub_self])
      (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [e2, sub_self]) y hy
    simp only [hys, if_false, sub_zero] at this
    exact (inv_pos.2 hN).ne' this

/-- The hull of an affinely independent finite set is closed along a ray: no topology on `E` is needed. -/
theorem mem_convexHull_of_ray (s : Finset E) (hs : AffineIndependent ℝ ((↑) : s → E)) (p d : E) (A : Set ℝ)
    (hA : ∀ δ > 0, ∃ ε ∈ A, 0 < ε ∧ ε < δ) (h : ∀ ε ∈ A, p + ε • d ∈ convexHull ℝ (s : Set E)) :
    p ∈ convexHull ℝ (s : Set E) := by
  obtain ⟨a, haA, ha, -⟩ := hA 1 one_pos
  obtain ⟨b, hbA, hb, hba⟩ := hA a ha
  obtain ⟨u, -, hu1, hu⟩ := Finset.mem_convexHull'.1 (h a haA)
  obtain ⟨w, -, hw1, hw⟩ := Finset.mem_convexHull'.1 (h b hbA)
  have hab : a - b ≠ 0 := (sub_pos.2 hba).ne'
  let β : E → ℝ := fun x => (a - b)⁻¹ * (u x - w x)
  have hβ1 : ∑ x ∈ s, β x = 0 := by
    simp only [β]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hu1, hw1, sub_self, mul_zero]
  have hβ : ∑ x ∈ s, β x • x = d := by
    simp only [β, mul_smul, sub_smul]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, hu, hw, add_sub_add_left_eq_sub, ← sub_smul, smul_smul,
      inv_mul_cancel₀ hab, one_smul]
  have hα1 : ∑ x ∈ s, (u x - a * β x) = 1 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hβ1, hu1, mul_zero, sub_zero]
  have hα : ∑ x ∈ s, (u x - a * β x) • x = p := by
    simp only [sub_smul, mul_smul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hβ, hu, add_sub_cancel_right]
  refine Finset.mem_convexHull'.2 ⟨fun x => u x - a * β x, fun x hx => ?_, hα1, hα⟩
  by_contra! hneg
  have hB : 0 < |β x| + 1 := by positivity
  obtain ⟨ε, hεA, hε, hεδ⟩ := hA (-(u x - a * β x) / (|β x| + 1)) (div_pos (by linarith) hB)
  obtain ⟨z, hz0, hz1, hz⟩ := Finset.mem_convexHull'.1 (h ε hεA)
  have key := hs.eq_zero_of_sum_eq_zero_subtype (w := fun x => z x - ((u x - a * β x) + ε * β x))
    (by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hα1, ← Finset.mul_sum, hβ1, hz1]; ring)
    (by
      simp only [sub_smul _ (_ + _), add_smul, mul_smul ε]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hα, ← Finset.smul_sum, hβ, hz, sub_self]) x hx
  have h1 := hz0 x hx
  rw [lt_div_iff₀ hB] at hεδ
  have h2 : ε * β x ≤ ε * |β x| := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
  nlinarith

/-- In the span of the big simplex, a ridge spans its whole hyperplane. -/
theorem mem_affineSpan_ridge (v : Fin (n + 1) → E) (hv : AffineIndependent ℝ v) (r : Finset E) (hr : r.card = n)
    (hne : r.Nonempty) (hri : AffineIndependent ℝ ((↑) : r → E))
    (hrS : (r : Set E) ⊆ affineSpan ℝ (Set.range v)) (g : E →ₗ[ℝ] ℝ) (c : ℝ) (hg : ∀ x ∈ r, g x = c)
    {a : E} (ha : a ∈ affineSpan ℝ (Set.range v)) (hac : g a ≠ c) {x : E}
    (hx : x ∈ affineSpan ℝ (Set.range v)) (hxc : g x = c) : x ∈ affineSpan ℝ (r : Set E) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hne.card_pos; omega⟩
  obtain ⟨p, hp⟩ := hne
  have hspan : ∀ y ∈ affineSpan ℝ (r : Set E), g y = c := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := exists_weights_of_mem_affineSpan r hy
    rw [map_sum, Finset.sum_congr rfl (fun x hx => by rw [map_smul, hg x hx, smul_eq_mul]), ← Finset.sum_mul, hw,
      one_mul]
  have hpr : p ∈ affineSpan ℝ (r : Set E) := subset_affineSpan ℝ _ hp
  set R := affineSpan ℝ (r : Set E) with hR
  set T := affineSpan ℝ (insert a (R : Set E)) with hT
  have hRT : R < T := by
    refine lt_of_le_of_ne (fun y hy => subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ hy)) fun h => hac (hspan a ?_)
    rw [h]
    exact subset_affineSpan ℝ _ (Set.mem_insert _ _)
  have hTS : T ≤ affineSpan ℝ (Set.range v) :=
    affineSpan_le.2 (Set.insert_subset ha (affineSpan_le.2 hrS))
  have hdS : Module.finrank ℝ (affineSpan ℝ (Set.range v)).direction = m + 1 := by
    rw [direction_affineSpan]
    exact hv.finrank_vectorSpan (by simp)
  have hdR : Module.finrank ℝ R.direction = m := by
    rw [hR, direction_affineSpan]
    have h := hri.finrank_vectorSpan (n := m) (by simpa using hr)
    rwa [show Set.range ((↑) : r → E) = (r : Set E) by ext; simp] at h
  haveI : FiniteDimensional ℝ (affineSpan ℝ (Set.range v)).direction := by
    rw [direction_affineSpan]
    exact finiteDimensional_vectorSpan_of_finite ℝ (Set.finite_range v)
  haveI : FiniteDimensional ℝ T.direction :=
    Submodule.finiteDimensional_of_le (AffineSubspace.direction_le hTS)
  have hlt := Submodule.finrank_lt_finrank_of_lt (AffineSubspace.direction_lt_of_nonempty hRT ⟨p, hpr⟩)
  have hTeq : T = affineSpan ℝ (Set.range v) :=
    AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
      (Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hTS) (by omega)) ⟨p, hRT.le hpr⟩ hTS
  rw [← hTeq, hT, AffineSubspace.mem_affineSpan_insert_iff hpr] at hx
  obtain ⟨t, q, hq, rfl⟩ := hx
  have hqc := hspan q hq
  simp only [vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub, smul_eq_mul, hqc, hg p hp] at hxc
  have ht : t = 0 := (mul_eq_zero.1 (by linarith : t * (g a - c) = 0)).resolve_right (sub_ne_zero.2 hac)
  simpa [ht] using hq

/-- A linear functional that is constant on the ridge and not on the big simplex. -/
theorem exists_ridge_functional (v : Fin (n + 1) → E) (hv : AffineIndependent ℝ v) (r : Finset E) (hr : r.card = n)
    (hne : r.Nonempty) (hri : AffineIndependent ℝ ((↑) : r → E)) :
    ∃ (g : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ x ∈ r, g x = c) ∧ ∃ i, g (v i) ≠ c := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hne.card_pos; omega⟩
  obtain ⟨p, hp⟩ := hne
  have hpr : p ∈ affineSpan ℝ (r : Set E) := subset_affineSpan ℝ _ hp
  obtain ⟨i, hi⟩ : ∃ i, v i ∉ affineSpan ℝ (r : Set E) := by
    by_contra! h
    have hle : affineSpan ℝ (Set.range v) ≤ affineSpan ℝ (r : Set E) :=
      affineSpan_le.2 (Set.range_subset_iff.2 h)
    have h1 := AffineSubspace.direction_le hle
    rw [direction_affineSpan, direction_affineSpan] at h1
    haveI : FiniteDimensional ℝ (vectorSpan ℝ (r : Set E)) :=
      finiteDimensional_vectorSpan_of_finite ℝ r.finite_toSet
    have h2 := Submodule.finrank_mono h1
    have h3 : Module.finrank ℝ (vectorSpan ℝ (r : Set E)) = m := by
      have h := hri.finrank_vectorSpan (n := m) (by simpa using hr)
      rwa [show Set.range ((↑) : r → E) = (r : Set E) by ext; simp] at h
    rw [hv.finrank_vectorSpan (n := m + 1) (by simp), h3] at h2
    omega
  have hnot : v i - p ∉ (affineSpan ℝ (r : Set E)).direction := fun h =>
    hi (by simpa using AffineSubspace.vadd_mem_of_mem_direction h hpr)
  obtain ⟨g, hg, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
  refine ⟨g, g p, fun x hx => ?_, i, fun h => hg (by rw [map_sub, h, sub_self])⟩
  have := hker (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hx) hpr)
  rw [LinearMap.mem_ker, vsub_eq_sub, map_sub] at this
  linarith

/-- At most one top cell on each side of the ridge. -/
theorem cell_unique_of_side (v : Fin (n + 1) → E) (hv : AffineIndependent ℝ v) (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.space = convexHull ℝ (Set.range v)) (r : Finset E) (hr : r.card = n) (hrK : r ∈ K.faces)
    (g : E →ₗ[ℝ] ℝ) (c : ℝ) (hg : ∀ x ∈ r, g x = c) {t u : Finset E} (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (htc : t.card = n + 1) (huc : u.card = n + 1) (hrt : r ⊆ t) (hru : r ⊆ u) {a b : E} (ha : a ∈ t) (hb : b ∈ u)
    (hab : 0 < (g a - c) * (g b - c)) : t = u := by
  classical
  have hS : ∀ {s : Finset E}, s ∈ K.faces → (s : Set E) ⊆ affineSpan ℝ (Set.range v) := fun hs =>
    (K.subset_space hs).trans (hK ▸ convexHull_subset_affineSpan _)
  have hac : g a - c ≠ 0 := left_ne_zero_of_mul hab.ne'
  have hbc : g b - c ≠ 0 := right_ne_zero_of_mul hab.ne'
  have har : a ∉ r := fun h => hac (by rw [hg a h, sub_self])
  have hbr : b ∉ r := fun h => hbc (by rw [hg b h, sub_self])
  have hteq : insert a r = t := Finset.eq_of_subset_of_card_le (Finset.insert_subset ha hrt)
    (by rw [Finset.card_insert_of_notMem har]; omega)
  have hueq : insert b r = u := Finset.eq_of_subset_of_card_le (Finset.insert_subset hb hru)
    (by rw [Finset.card_insert_of_notMem hbr]; omega)
  by_contra hne
  have hne' : a ≠ b := by rintro rfl; exact hne (hteq.symm.trans hueq)
  have hinter : (t : Set E) ∩ u ⊆ r := by
    rintro x ⟨hxt, hxu⟩
    rw [Finset.mem_coe, ← hteq, Finset.mem_insert] at hxt
    rw [Finset.mem_coe, ← hueq, Finset.mem_insert] at hxu
    rcases hxt with rfl | h
    · exact hxu.resolve_left hne'
    · exact h
  have hrne := K.nonempty_of_mem_faces hrK
  obtain ⟨p, hp, hnear, -⟩ := exists_center r hrne (K.indep hrK)
  have hconst : ∀ y ∈ convexHull ℝ (r : Set E), g y = c := fun y hy =>
    convexHull_min (t := {y | g y = c}) hg (convex_hyperplane g.isLinear c) hy
  have hpc := hconst p hp
  have hpS := affineSpan_le.2 (hS hrK) (convexHull_subset_affineSpan _ hp)
  set k : ℝ := (g b - c) / (g a - c) with hk
  have hk0 : 0 < k := by
    have : k = (g a - c) * (g b - c) / (g a - c) ^ 2 := by rw [hk]; field_simp
    rw [this]; positivity
  have hkm : k * (g a - c) = g b - c := div_mul_cancel₀ _ hac
  have hq : b - k • (a - p) ∈ affineSpan ℝ (r : Set E) := by
    refine mem_affineSpan_ridge v hv r hr hrne (K.indep hrK) (hS hrK) g c hg (hS ht ha) (sub_ne_zero.1 hac) ?_ ?_
    · have h1 := AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ (-k)
        (AffineSubspace.vsub_mem_direction (hS ht ha) hpS)) (hS hu hb)
      have h2 : b - k • (a - p) = (-k) • (a -ᵥ p) +ᵥ b := by
        rw [vsub_eq_sub, vadd_eq_add, neg_smul]; abel
      rw [h2]; exact h1
    · rw [map_sub, map_smul, map_sub, smul_eq_mul, hpc, hkm]; ring
  obtain ⟨e, he, hnear⟩ := hnear _ hq
  -- the step along `b - p`
  set ε : ℝ := min (1 / (2 * (k + 1))) (e / 2) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hεk : ε * (2 * (k + 1)) ≤ 1 := by
    have := min_le_left (1 / (2 * (k + 1))) (e / 2)
    rwa [← hε, le_div_iff₀ (by positivity)] at this
  have hεe : ε ≤ e / 2 := min_le_right _ _
  have hδ : 0 < ε * k := mul_pos hε0 hk0
  have hδ2 : (1 : ℝ) / 2 ≤ 1 - ε * k := by nlinarith
  have hδ0 : 0 < 1 - ε * k := by linarith
  have hin := hnear (ε / (1 - ε * k)) (by positivity) (by rw [div_le_iff₀ hδ0]; nlinarith)
  have hzt : p + ε • (b - p) ∈ convexHull ℝ (t : Set E) := by
    have h1 := (convex_convexHull ℝ (t : Set E)) (convexHull_mono (Finset.coe_subset.2 hrt) hin)
      (subset_convexHull ℝ _ ha) hδ0.le hδ.le (by ring)
    convert h1 using 1
    have h2 : (1 - ε * k) * (ε / (1 - ε * k)) = ε := mul_div_cancel₀ _ hδ0.ne'
    rw [smul_add, smul_smul, h2]
    module
  have hzu : p + ε • (b - p) ∈ convexHull ℝ (u : Set E) := by
    have h1 := (convex_convexHull ℝ (u : Set E)) (convexHull_mono (Finset.coe_subset.2 hru) hp)
      (subset_convexHull ℝ _ hb) (by nlinarith : 0 ≤ 1 - ε) hε0.le (by ring)
    convert h1 using 1
    module
  have hz := hconst _ (convexHull_mono hinter (K.inter_subset_convexHull ht hu ⟨hzt, hzu⟩))
  rw [map_add, map_smul, map_sub, hpc, smul_eq_mul] at hz
  exact mul_ne_zero hε0.ne' hbc (by linarith)

/-- At least one top cell on each side of the ridge that meets the big simplex. -/
theorem exists_cell_of_side (v : Fin (n + 1) → E) (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.space = convexHull ℝ (Set.range v)) (hfin : K.faces.Finite) (r : Finset E) (hr : r.card = n)
    (hrK : r ∈ K.faces) (g : E →ₗ[ℝ] ℝ) (c : ℝ) (hg : ∀ x ∈ r, g x = c) {x : E}
    (hx : x ∈ convexHull ℝ (Set.range v)) (hxc : g x ≠ c) :
    ∃ t ∈ K.faces, (t.card = n + 1 ∧ r ⊆ t) ∧ ∃ a ∈ t, 0 < (g a - c) * (g x - c) := by
  classical
  obtain ⟨p, hp, -, hface⟩ := exists_center r (K.nonempty_of_mem_faces hrK) (K.indep hrK)
  have hpc : g p = c := convexHull_min (t := {y | g y = c}) hg (convex_hyperplane g.isLinear c) hp
  have hpK : p ∈ convexHull ℝ (Set.range v) := hK ▸ K.convexHull_subset_space hrK hp
  obtain ⟨s, hs, hfreq⟩ : ∃ s ∈ K.faces, ∃ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      p + ε • (x - p) ∈ convexHull ℝ (s : Set E) := by
    by_contra! h
    have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ s ∈ K.faces, p + ε • (x - p) ∉ convexHull ℝ (s : Set E) :=
      (Filter.eventually_all_finite hfin).2 fun s hs => h s hs
    obtain ⟨ε, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    have h4 : p + ε • (x - p) ∈ K.space := by
      rw [hK]
      convert (convex_convexHull ℝ (Set.range v)) hpK hx (sub_nonneg.2 h3.2.le) h3.1.le (by ring) using 1
      module
    obtain ⟨s, hs, h5⟩ := Geometry.SimplicialComplex.mem_space_iff.1 h4
    exact h2 s hs h5
  have hA : ∀ δ > 0, ∃ ε ∈ {ε : ℝ | p + ε • (x - p) ∈ convexHull ℝ (s : Set E)}, 0 < ε ∧ ε < δ := by
    intro δ hδ
    obtain ⟨ε, h1, h2⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hδ)).exists
    exact ⟨ε, h1, h2.1, h2.2⟩
  have hps := mem_convexHull_of_ray s (K.indep hs) p (x - p) _ hA fun ε h => h
  have hrs : r ⊆ s := hface s (K.inter_subset_convexHull hrK hs ⟨hp, hps⟩)
  obtain ⟨ε, hz, hε, -⟩ := hA 1 one_pos
  obtain ⟨a, has, ha⟩ : ∃ a ∈ s, 0 < (g a - c) * (g x - c) := by
    by_contra! h
    have h1 : convexHull ℝ (s : Set E) ⊆ {y | ((g x - c) • g) y ≤ (g x - c) * c} := by
      refine convexHull_min (fun y hy => ?_) (convex_halfSpace_le ((g x - c) • g).isLinear _)
      have := h y hy
      simp only [Set.mem_setOf_eq, LinearMap.smul_apply, smul_eq_mul]
      linarith
    have h2 := h1 hz
    simp only [Set.mem_setOf_eq, LinearMap.smul_apply, smul_eq_mul, map_add, map_smul, map_sub, hpc] at h2
    have h3 : 0 < ε * (g x - c) ^ 2 := mul_pos hε (by have := sub_ne_zero.2 hxc; positivity)
    linarith
  have har : a ∉ r := fun h => by rw [hg a h, sub_self, zero_mul] at ha; exact ha.false
  exact ⟨insert a r, K.down_closed hs (Finset.insert_subset has hrs) (Finset.insert_nonempty _ _),
    ⟨by rw [Finset.card_insert_of_notMem har, hr], Finset.subset_insert _ _⟩, a, Finset.mem_insert_self _ _, ha⟩

/-- A top cell at the ridge has a vertex off the hyperplane of the ridge. -/
theorem exists_apex (v : Fin (n + 1) → E) (hv : AffineIndependent ℝ v) (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.space = convexHull ℝ (Set.range v)) (r : Finset E) (hr : r.card = n) (hrK : r ∈ K.faces)
    (g : E →ₗ[ℝ] ℝ) (c : ℝ) (hg : ∀ x ∈ r, g x = c) {i : Fin (n + 1)} (hi : g (v i) ≠ c) {t : Finset E}
    (ht : t ∈ K.faces) (htc : t.card = n + 1) (hrt : r ⊆ t) : ∃ a ∈ t, g a ≠ c := by
  have hS : ∀ {s : Finset E}, s ∈ K.faces → (s : Set E) ⊆ affineSpan ℝ (Set.range v) := fun hs =>
    (K.subset_space hs).trans (hK ▸ convexHull_subset_affineSpan _)
  obtain ⟨a, hat, har⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : r.card < t.card)
  refine ⟨a, hat, fun hac => ?_⟩
  have h1 := mem_affineSpan_ridge v hv r hr (K.nonempty_of_mem_faces hrK) (K.indep hrK) (hS hrK) g c hg
    (subset_affineSpan ℝ _ (Set.mem_range_self i)) hi (hS ht hat) hac
  refine (K.indep ht).notMem_affineSpan_diff ⟨a, hat⟩ Set.univ (affineSpan_mono ℝ ?_ h1)
  intro y hy
  refine ⟨⟨y, hrt hy⟩, ⟨trivial, fun h => har ?_⟩, rfl⟩
  have h' : y = a := congrArg Subtype.val (Set.mem_singleton_iff.1 h)
  exact h' ▸ hy

/-- If the big simplex is on one side of the ridge, the ridge lies on a facet. -/
theorem subset_facet_of_le (v : Fin (n + 1) → E) (r : Finset E)
    (hrv : (r : Set E) ⊆ convexHull ℝ (Set.range v)) (g : E →ₗ[ℝ] ℝ) (c : ℝ) (hg : ∀ x ∈ r, g x = c)
    (hle : ∀ j, g (v j) ≤ c) {i : Fin (n + 1)} (hi : g (v i) ≠ c) : (r : Set E) ⊆ convexHull ℝ (v '' {i}ᶜ) := by
  classical
  intro x hx
  have h := mem_convexHull_filter_eq g c (Finset.univ.image v) (by simpa using hle) (by simpa using hrv hx) (hg x hx)
  refine convexHull_mono ?_ h
  intro y hy
  obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy1
  exact ⟨j, fun h => hi (by rw [← Set.mem_singleton_iff.1 h]; exact hy2), rfl⟩

/-- C4: at most two top cells share a ridge. -/
theorem ridge_le_two (v : Fin (n + 1) → E) (hv : AffineIndependent ℝ v) (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.space = convexHull ℝ (Set.range v)) (hfin : K.faces.Finite) (r : Finset E) (hr : r.card = n) :
    {t ∈ K.faces | t.card = n + 1 ∧ r ⊆ t}.ncard ≤ 2 := by
  by_contra! hlt
  have hF : {t ∈ K.faces | t.card = n + 1 ∧ r ⊆ t}.Finite := hfin.subset fun _ h => h.1
  obtain ⟨t₁, t₂, t₃, ⟨h1, c1, r1⟩, ⟨h2, c2, r2⟩, ⟨h3, c3, r3⟩, h12, h13, h23⟩ :=
    (Set.two_lt_ncard_iff hF).1 hlt
  rcases r.eq_empty_or_nonempty with rfl | hne
  · obtain rfl : n = 0 := by simpa using hr.symm
    have key : ∀ t ∈ K.faces, t.card = 0 + 1 → t = {v 0} := by
      intro t ht hc
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hc
      have hx : x ∈ convexHull ℝ (Set.range v) := hK ▸ K.subset_space ht (by simp)
      have hx' : x ∈ ({v 0} : Set E) := by
        refine convexHull_min (Set.range_subset_iff.2 fun i => ?_) (convex_singleton _) hx
        rw [show i = 0 from Fin.ext (by omega)]
        exact Set.mem_singleton _
      rw [Set.mem_singleton_iff.1 hx']
    exact h12 ((key _ h1 c1).trans (key _ h2 c2).symm)
  · have hrK := K.down_closed h1 r1 hne
    obtain ⟨g, c, hg, i, hi⟩ := exists_ridge_functional v hv r hr hne (K.indep hrK)
    obtain ⟨a₁, m1, n1⟩ := exists_apex v hv K hK r hr hrK g c hg hi h1 c1 r1
    obtain ⟨a₂, m2, n2⟩ := exists_apex v hv K hK r hr hrK g c hg hi h2 c2 r2
    obtain ⟨a₃, m3, n3⟩ := exists_apex v hv K hK r hr hrK g c hg hi h3 c3 r3
    have u12 := fun h => h12 (cell_unique_of_side v hv K hK r hr hrK g c hg h1 h2 c1 c2 r1 r2 m1 m2 h)
    have u13 := fun h => h13 (cell_unique_of_side v hv K hK r hr hrK g c hg h1 h3 c1 c3 r1 r3 m1 m3 h)
    have u23 := fun h => h23 (cell_unique_of_side v hv K hK r hr hrK g c hg h2 h3 c2 c3 r2 r3 m2 m3 h)
    rw [← sub_ne_zero] at n1 n2 n3
    rcases lt_or_gt_of_ne n1 with s1 | s1 <;> rcases lt_or_gt_of_ne n2 with s2 | s2 <;>
      rcases lt_or_gt_of_ne n3 with s3 | s3 <;>
      first
        | exact u12 (mul_pos s1 s2)
        | exact u12 (mul_pos_of_neg_of_neg s1 s2)
        | exact u13 (mul_pos s1 s3)
        | exact u13 (mul_pos_of_neg_of_neg s1 s3)
        | exact u23 (mul_pos s2 s3)
        | exact u23 (mul_pos_of_neg_of_neg s2 s3)

/-- C5: a ridge lies in exactly one top cell when it lies on a facet of the big simplex, and only then. -/
theorem ridge_eq_one_iff (v : Fin (n + 1) → E) (hv : AffineIndependent ℝ v) (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.space = convexHull ℝ (Set.range v)) (hfin : K.faces.Finite) (r : Finset E)
    (hrK : r ∈ K.faces) (hr : r.card = n) :
    {t ∈ K.faces | t.card = n + 1 ∧ r ⊆ t}.ncard = 1 ↔ ∃ i, (r : Set E) ⊆ convexHull ℝ (v '' {i}ᶜ) := by
  classical
  have hrv : (r : Set E) ⊆ convexHull ℝ (Set.range v) := hK ▸ K.subset_space hrK
  have hvm : ∀ i, v i ∈ convexHull ℝ (Set.range v) := fun i => subset_convexHull ℝ _ (Set.mem_range_self i)
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨g, c, hg, i, hi⟩ := exists_ridge_functional v hv r hr (K.nonempty_of_mem_faces hrK) (K.indep hrK)
    by_contra hno
    obtain ⟨j, hj⟩ : ∃ j, c < g (v j) := by
      by_contra! h
      exact hno ⟨i, subset_facet_of_le v r hrv g c hg h hi⟩
    obtain ⟨k, hk⟩ : ∃ k, g (v k) < c := by
      by_contra! h
      exact hno ⟨i, subset_facet_of_le v r hrv (-g) (-c) (fun x hx => by simp [hg x hx])
        (fun j => by simpa using h j) (by simpa using hi)⟩
    obtain ⟨t₁, h1, ⟨c1, r1⟩, a, ha, hac⟩ := exists_cell_of_side v K hK hfin r hr hrK g c hg (hvm j) hj.ne'
    obtain ⟨t₂, h2, ⟨c2, r2⟩, b, hb, hbc⟩ := exists_cell_of_side v K hK hfin r hr hrK g c hg (hvm k) hk.ne
    have e1 : t₁ = t := by
      have : t₁ ∈ ({t} : Set (Finset E)) := ht ▸ ⟨h1, c1, r1⟩
      exact this
    have e2 : t₂ = t := by
      have : t₂ ∈ ({t} : Set (Finset E)) := ht ▸ ⟨h2, c2, r2⟩
      exact this
    subst e1
    subst e2
    have ha0 : 0 < g a - c := pos_of_mul_pos_left hac (sub_pos.2 hj).le
    have hb0 : g b - c < 0 := by
      by_contra! h
      exact absurd (mul_nonpos_of_nonneg_of_nonpos h (sub_neg.2 hk).le) (not_le.2 hbc)
    have har : a ∉ r := fun h => ha0.ne' (by rw [hg a h, sub_self])
    have hbr : b ∉ r := fun h => hb0.ne (by rw [hg b h, sub_self])
    have hab : a ≠ b := by rintro rfl; linarith
    have hsub : insert a (insert b r) ⊆ t₂ := Finset.insert_subset ha (Finset.insert_subset hb r1)
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hab, har]), Finset.card_insert_of_notMem hbr] at this
    omega
  · rintro ⟨i, hri⟩
    obtain ⟨g, c, hi, hg⟩ := exists_facet_functional v hv i
    have hrc : ∀ x ∈ r, g x = c := fun x hx => (mem_facet_iff v i g c hi hg (hrv hx)).1 (hri hx)
    have hle : ∀ {s : Finset E}, s ∈ K.faces → ∀ x ∈ s, g x ≤ c := by
      intro s hs x hx
      refine convexHull_min (t := {y | g y ≤ c}) ?_ (convex_halfSpace_le g.isLinear c) (hK ▸ K.subset_space hs hx)
      rintro _ ⟨j, rfl⟩
      by_cases h : j = i
      · exact h ▸ hi.le
      · exact (hg j h).le
    obtain ⟨t, ht, ⟨htc, hrt⟩, -⟩ := exists_cell_of_side v K hK hfin r hr hrK g c hrc (hvm i) hi.ne
    refine ⟨t, Set.eq_singleton_iff_unique_mem.2 ⟨⟨ht, htc, hrt⟩, ?_⟩⟩
    rintro u ⟨hu, huc, hru⟩
    obtain ⟨a, ha, hac⟩ := exists_apex v hv K hK r hr hrK g c hrc hi.ne hu huc hru
    obtain ⟨b, hb, hbc⟩ := exists_apex v hv K hK r hr hrK g c hrc hi.ne ht htc hrt
    exact cell_unique_of_side v hv K hK r hr hrK g c hrc hu ht huc htc hru hrt ha hb
      (mul_pos_of_neg_of_neg (sub_neg.2 (lt_of_le_of_ne (hle hu a ha) hac))
        (sub_neg.2 (lt_of_le_of_ne (hle ht b hb) hbc)))

end LeanBoard.Sperner
