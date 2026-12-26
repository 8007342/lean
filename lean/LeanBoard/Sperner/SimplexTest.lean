import Mathlib
import LeanBoard.Sperner.Simplex

/-! Checks that the statement of `LeanBoard.Sperner.sperner_simplex` says what people mean by Sperner's lemma:
the colour rule in its usual words, and small triangulations whose faces are counted by hand. -/

namespace LeanBoard.Sperner.SimplexTest

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-! ### The meaning of the colour rule -/

/-- The usual words: a vertex on the face spanned by the corners in `S` takes its colour from `S`. -/
theorem rule_iff_usual (v : Fin (n + 1) → E) (x : E) (i : Fin (n + 1)) :
    x ∉ convexHull ℝ (v '' {i}ᶜ) ↔ ∀ S : Set (Fin (n + 1)), x ∈ convexHull ℝ (v '' S) → i ∈ S := by
  refine ⟨fun h S hS => ?_, fun h hx => h _ hx rfl⟩
  by_contra hi
  exact h (convexHull_mono (Set.image_mono (by rintro j hj rfl; exact hi hj)) hS)

theorem mem_of_weights (v : Fin (n + 1) → E) (w : Fin (n + 1) → ℝ) (h0 : ∀ j, 0 ≤ w j) (h1 : ∑ j, w j = 1) {x : E}
    (hx : ∑ j, w j • v j = x) : x ∈ convexHull ℝ (Set.range v) :=
  hx ▸ (convex_convexHull ℝ _).sum_mem (fun j _ => h0 j) h1 fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩

theorem exists_weights (v : Fin (n + 1) → E) {x : E} (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ w : Fin (n + 1) → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ ∑ j, w j • v j = x := by
  classical
  refine convexHull_min (t := {x | ∃ w : Fin (n + 1) → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ ∑ j, w j • v j = x})
    ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, fun j => ?_, by simp, by simp [Pi.single_apply, ite_smul]⟩
    by_cases h : j = i <;> simp [Pi.single_apply, h]
  · rintro _ ⟨w, hw0, hw1, rfl⟩ _ ⟨u, hu0, hu1, rfl⟩ a b ha hb hab
    refine ⟨fun j => a * w j + b * u j, fun j => by have := hw0 j; have := hu0 j; positivity, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, hu1]; linarith
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

/-- The colour rule in barycentric coordinates: colour `i` is allowed at `x` exactly when coordinate `i` of `x`
is not zero. -/
theorem rule_iff_coord_ne_zero (v : Fin (n + 1) → E) (hv : AffineIndependent ℝ v) (i : Fin (n + 1))
    (w : Fin (n + 1) → ℝ) (h0 : ∀ j, 0 ≤ w j) (h1 : ∑ j, w j = 1) {x : E} (hx : ∑ j, w j • v j = x) :
    x ∉ convexHull ℝ (v '' {i}ᶜ) ↔ w i ≠ 0 := by
  obtain ⟨g, c, hi, hg⟩ := exists_facet_functional v hv i
  rw [mem_facet_iff v i g c hi hg (mem_of_weights v w h0 h1 hx), not_iff_not]
  have key : g x - c = w i * (g (v i) - c) := by
    have h : ∑ j, w j * (g (v j) - c) = g x - c := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul, ← hx, map_sum, map_smul, smul_eq_mul]
    rw [← h]
    exact Finset.sum_eq_single i (fun j _ hj => by rw [hg j hj, sub_self, mul_zero]) (by simp)
  rw [← sub_eq_zero, key, mul_eq_zero, or_iff_left (by linarith : g (v i) - c ≠ 0)]

/-- At the corner `v i` the rule allows the colour `i` and no other. -/
theorem rule_corner (v : Fin (n + 1) → E) (hv : AffineIndependent ℝ v) (i j : Fin (n + 1)) :
    v i ∉ convexHull ℝ (v '' {j}ᶜ) ↔ j = i := by
  classical
  rw [rule_iff_coord_ne_zero v hv j (Pi.single i 1) (fun k => ?_) (by simp) (by simp [Pi.single_apply, ite_smul])]
  · simp [Pi.single_apply]
  · by_cases h : k = i <;> simp [Pi.single_apply, h]

/-- Under the hypothesis of `sperner_simplex`, the corner `v i` has colour `i`. -/
theorem corner_color (v : Fin (n + 1) → E) (hv : AffineIndependent ℝ v) (K : Geometry.SimplicialComplex ℝ E)
    (c : E → Fin (n + 1)) (hc : ∀ x ∈ K.vertices, x ∉ convexHull ℝ (v '' {c x}ᶜ)) (i : Fin (n + 1))
    (hi : v i ∈ K.vertices) : c (v i) = i :=
  (rule_corner v hv i _).1 (hc _ hi)

/-- The form most often used: some face has all colours, and it has exactly `n + 1` vertices. -/
theorem exists_full_face (v : Fin (n + 1) → E) (hv : AffineIndependent ℝ v) (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.space = convexHull ℝ (Set.range v)) (hfin : K.faces.Finite) (c : E → Fin (n + 1))
    (hc : ∀ x ∈ K.vertices, x ∉ convexHull ℝ (v '' {c x}ᶜ)) :
    ∃ s ∈ K.faces, s.card = n + 1 ∧ Set.SurjOn c s Set.univ := by
  obtain ⟨s, hs, hsc⟩ := Set.nonempty_of_ncard_ne_zero (sperner_simplex v hv K hK hfin c hc).pos.ne'
  exact ⟨s, hs, face_card_eq v K hK c hs hsc, hsc⟩

/-! ### Building a complex from its top cells -/

theorem indep_of_weights (v : Fin (n + 1) → E)
    (h : ∀ w : Fin (n + 1) → ℝ, ∑ j, w j = 0 → ∑ j, w j • v j = 0 → ∀ j, w j = 0) : AffineIndependent ℝ v := by
  refine (affineIndependent_iff_of_fintype ℝ v).2 fun w hw hs => h w hw ?_
  rwa [Finset.univ.weightedVSub_eq_linear_combination hw] at hs

/-- The complex of all nonempty subsets of the cells `T i`; two cells are separated by a hyperplane that meets
the first one only in common vertices. -/
def glue {m : ℕ} (T : Fin m → Fin (n + 1) → E) (hT : ∀ i, AffineIndependent ℝ (T i))
    (hsep : ∀ i j, i < j → ∃ (g : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ a, g (T i a) ≤ c) ∧ (∀ a, c ≤ g (T j a)) ∧
      ∀ a, g (T i a) = c → T i a ∈ Set.range (T j)) : Geometry.SimplicialComplex ℝ E where
  faces := {s | s.Nonempty ∧ ∃ i, (s : Set E) ⊆ Set.range (T i)}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp fun _ hi => (Finset.coe_subset.2 hts).trans hi⟩⟩
  indep := fun ⟨_, i, hi⟩ => (hT i).range.mono hi
  inter_subset_convexHull := by
    classical
    have same : ∀ i, ∀ s t : Finset E, (s : Set E) ⊆ Set.range (T i) → (t : Set E) ⊆ Set.range (T i) →
        convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s ∩ t : Set E) := fun i s t hs ht =>
      (AffineIndependent.convexHull_inter' ((hT i).range.mono (by simpa using ⟨hs, ht⟩))).ge
    have key : ∀ i j, i < j → ∀ s t : Finset E, (s : Set E) ⊆ Set.range (T i) → (t : Set E) ⊆ Set.range (T j) →
        convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s ∩ t : Set E) := by
      rintro i j hij s t hs ht x ⟨hxs, hxt⟩
      obtain ⟨g, c, h1, h2, h3⟩ := hsep i j hij
      have hs1 : ∀ y ∈ s, g y ≤ c := fun y hy => by obtain ⟨a, rfl⟩ := hs hy; exact h1 a
      have ht1 : ∀ y ∈ t, c ≤ g y := fun y hy => by obtain ⟨a, rfl⟩ := ht hy; exact h2 a
      have hgx : g x = c := le_antisymm
        (convexHull_min (t := {y | g y ≤ c}) hs1 (convex_halfSpace_le g.isLinear c) hxs)
        (convexHull_min (t := {y | c ≤ g y}) ht1 (convex_halfSpace_ge g.isLinear c) hxt)
      have hx' := mem_convexHull_filter_eq g c s hs1 hxs hgx
      have hsub : ((s.filter fun y => g y = c : Finset E) : Set E) ⊆ Set.range (T j) := by
        intro y hy
        obtain ⟨hys, hyc⟩ := Finset.mem_filter.1 hy
        obtain ⟨a, rfl⟩ := hs hys
        exact h3 a hyc
      have := same j _ t hsub ht ⟨hx', hxt⟩
      exact convexHull_mono (Set.inter_subset_inter_left _ (Finset.coe_subset.2 (Finset.filter_subset _ s))) this
    rintro s t ⟨-, i, hi⟩ ⟨-, j, hj⟩
    rcases lt_trichotomy i j with h | rfl | h
    · exact key i j h s t hi hj
    · exact same i s t hi hj
    · rw [Set.inter_comm, Set.inter_comm (s : Set E)]
      exact key j i h t s hj hi

section glue

variable {m : ℕ} (T : Fin m → Fin (n + 1) → E) (hT : ∀ i, AffineIndependent ℝ (T i))
    (hsep : ∀ i j, i < j → ∃ (g : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ a, g (T i a) ≤ c) ∧ (∀ a, c ≤ g (T j a)) ∧
      ∀ a, g (T i a) = c → T i a ∈ Set.range (T j))

theorem glue_finite : (glue T hT hsep).faces.Finite := by
  classical
  refine (Finset.finite_toSet (Finset.univ.biUnion fun i => (Finset.univ.image (T i)).powerset)).subset ?_
  rintro s ⟨-, i, hi⟩
  simp only [Finset.coe_biUnion, Set.mem_iUnion]
  exact ⟨i, by simp, by simpa [← Finset.coe_subset] using hi⟩

theorem mem_glue_vertices (x : E) : x ∈ (glue T hT hsep).vertices ↔ ∃ i a, T i a = x := by
  change (_ ∧ _) ↔ _
  simp

theorem mem_glue_space (x : E) : x ∈ (glue T hT hsep).space ↔ ∃ i, x ∈ convexHull ℝ (Set.range (T i)) := by
  classical
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, ⟨-, i, hi⟩, hx⟩
    exact ⟨i, convexHull_mono hi hx⟩
  · rintro ⟨i, hx⟩
    exact ⟨Finset.univ.image (T i), ⟨by simp, i, by simp⟩, by simpa using hx⟩

/-- The faces with all colours, by looking at each top cell. -/
theorem glue_full [DecidableEq E] (c : E → Fin (n + 1)) (s : Finset E) :
    s ∈ {s ∈ (glue T hT hsep).faces | Set.SurjOn c s Set.univ} ↔
      ∃ i, Function.Surjective (c ∘ T i) ∧ s = Finset.univ.image (T i) := by
  constructor
  · rintro ⟨⟨-, i, hi⟩, hs⟩
    have hsub : s ⊆ Finset.univ.image (T i) := by simpa [← Finset.coe_subset] using hi
    refine ⟨i, fun j => ?_, Finset.eq_of_subset_of_card_le hsub (Finset.card_image_le.trans ?_)⟩
    · obtain ⟨x, hx, rfl⟩ := hs (Set.mem_univ j)
      obtain ⟨a, rfl⟩ := hi hx
      exact ⟨a, rfl⟩
    · have h := Finset.card_image_le (s := s) (f := c)
      rwa [(surjOn_univ_iff c s).1 hs, Finset.card_univ] at h
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨by simp, i, by simp⟩, fun j _ => ?_⟩
    obtain ⟨a, rfl⟩ := hi j
    exact ⟨T i a, by simp, rfl⟩

end glue

/-! ### Dimension 1: the unit interval cut at `1/2` -/

/-- The corners `0` and `1`. -/
noncomputable def v1 : Fin 2 → ℝ := ![0, 1]

/-- The edges `{0, 1/2}` and `{1/2, 1}`. -/
noncomputable def T1 : Fin 2 → Fin 2 → ℝ := ![![0, 1 / 2], ![1 / 2, 1]]

theorem v1_indep : AffineIndependent ℝ v1 := by
  refine indep_of_weights _ fun w h0 h1 => ?_
  simp [Fin.sum_univ_two, v1] at h0 h1
  rw [Fin.forall_fin_two]
  constructor <;> linarith

theorem T1_indep (i : Fin 2) : AffineIndependent ℝ (T1 i) := by
  refine indep_of_weights _ fun w h0 h1 => ?_
  rw [Fin.forall_fin_two]
  fin_cases i <;> simp [Fin.sum_univ_two, T1] at h0 h1 <;> constructor <;> linarith

theorem range_pair (a b : ℝ) : Set.range ![a, b] = {a, b} := by
  ext
  simp [eq_comm, or_comm]

/-- The interval cut in two. -/
noncomputable def K1 : Geometry.SimplicialComplex ℝ ℝ := glue T1 T1_indep (by
  intro i j hij
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  refine ⟨LinearMap.id, 1 / 2, ?_, ?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> norm_num [T1])

/-- The faces of `K1`, listed: three points and two edges. -/
theorem K1_faces : K1.faces = {{0}, {1 / 2}, {1}, {0, 1 / 2}, {1 / 2, 1}} := by
  ext s
  change (s.Nonempty ∧ ∃ i, (s : Set ℝ) ⊆ Set.range (T1 i)) ↔ _
  have h0 : Set.range (T1 0) = {0, 1 / 2} := range_pair _ _
  have h1 : Set.range (T1 1) = {1 / 2, 1} := range_pair _ _
  rw [Fin.exists_fin_two, h0, h1, ← Finset.coe_nonempty]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← Finset.coe_inj, Finset.coe_insert, Finset.coe_singleton]
  constructor
  · rintro ⟨hs, h⟩
    rw [hs.subset_pair_iff_eq, hs.subset_pair_iff_eq] at h
    tauto
  · rintro (h | h | h | h | h) <;> rw [h] <;> simp

theorem K1_vertices : K1.vertices = {0, 1 / 2, 1} := by
  ext x
  rw [K1, mem_glue_vertices]
  simp [Fin.exists_fin_two, T1, eq_comm, or_assoc]

theorem K1_finite : K1.faces.Finite := glue_finite _ _ _

theorem K1_space : K1.space = convexHull ℝ (Set.range v1) := by
  have h : ∀ a b : ℝ, a ≤ b → convexHull ℝ (Set.range ![a, b]) = Set.Icc a b := fun a b hab => by
    rw [range_pair, convexHull_pair, segment_eq_Icc hab]
  ext x
  rw [K1, mem_glue_space, Fin.exists_fin_two]
  simp only [T1, v1, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h _ _ (by norm_num), h _ _ (by norm_num), h _ _ (by norm_num)]
  simp only [Set.mem_Icc]
  constructor
  · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
  · rintro ⟨h0, h1⟩
    rcases le_total x (1 / 2) with h | h
    · exact Or.inl ⟨h0, h⟩
    · exact Or.inr ⟨h, h1⟩

/-- The colours `0, 0, 1` at `0, 1/2, 1`. -/
noncomputable def c1 (x : ℝ) : Fin 2 := if x = 1 then 1 else 0

theorem c1_corners : c1 0 = 0 ∧ c1 1 = 1 := by simp [c1]

theorem c1_rule : ∀ x ∈ K1.vertices, x ∉ convexHull ℝ (v1 '' {c1 x}ᶜ) := by
  rw [K1_vertices]
  rintro x (rfl | rfl | rfl)
  · exact (rule_iff_coord_ne_zero v1 v1_indep _ ![1, 0] (by simp [Fin.forall_fin_two]) (by simp) (by simp [v1])).2
      (by norm_num [c1])
  · exact (rule_iff_coord_ne_zero v1 v1_indep _ ![1 / 2, 1 / 2] (by simp [Fin.forall_fin_two])
      (by rw [Fin.sum_univ_two]; norm_num) (by simp [v1])).2 (by norm_num [c1])
  · exact (rule_iff_coord_ne_zero v1 v1_indep _ ![0, 1] (by simp [Fin.forall_fin_two]) (by simp) (by simp [v1])).2
      (by norm_num [c1])

/-- Counted by hand: only the edge `{1/2, 1}` has both colours. -/
theorem K1_full : {s ∈ K1.faces | Set.SurjOn c1 s Set.univ} = {{1 / 2, 1}} := by
  classical
  ext s
  have h0 : c1 ∘ T1 0 = ![0, 0] := by ext a; fin_cases a <;> norm_num [c1, T1]
  have h1 : c1 ∘ T1 1 = ![0, 1] := by ext a; fin_cases a <;> norm_num [c1, T1]
  rw [K1, glue_full, Fin.exists_fin_two, h0, h1]
  have h2 : ¬ Function.Surjective (![0, 0] : Fin 2 → Fin 2) := by decide
  have h3 : Function.Surjective (![0, 1] : Fin 2 → Fin 2) := by decide
  have h4 : Finset.univ.image (T1 1) = {1 / 2, 1} := by ext; simp [T1, Fin.exists_fin_two, eq_comm]
  simp [h2, h3, h4]

theorem K1_count : {s ∈ K1.faces | Set.SurjOn c1 s Set.univ}.ncard = 1 := by
  rw [K1_full, Set.ncard_singleton]

/-- All hypotheses of `sperner_simplex` hold for `K1` and `c1`. -/
theorem K1_sperner : Odd {s ∈ K1.faces | Set.SurjOn c1 s Set.univ}.ncard :=
  sperner_simplex v1 v1_indep K1 K1_space K1_finite c1 c1_rule

/-! ### The rule matters -/

/-- With one colour everywhere the rule fails, at the corner `1`. -/
theorem const_breaks_rule : ¬ ∀ x ∈ K1.vertices, x ∉ convexHull ℝ (v1 '' {(fun _ => 0 : ℝ → Fin 2) x}ᶜ) := by
  intro h
  exact absurd (corner_color v1 v1_indep K1 _ h 1 (by rw [K1_vertices]; simp [v1])) (by decide)

theorem const_count : {s ∈ K1.faces | Set.SurjOn (fun _ => 0 : ℝ → Fin 2) s Set.univ}.ncard = 0 := by
  have h : {s ∈ K1.faces | Set.SurjOn (fun _ => 0 : ℝ → Fin 2) s Set.univ} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun s hs => ?_
    obtain ⟨x, -, hx⟩ := hs.2 (Set.mem_univ 1)
    exact absurd (show (0 : Fin 2) = 1 from hx) (by decide)
  rw [h, Set.ncard_empty]

/-- Every other hypothesis holds for `K1`, so `sperner_simplex` is false without the rule. -/
theorem const_not_odd : ¬ Odd {s ∈ K1.faces | Set.SurjOn (fun _ => 0 : ℝ → Fin 2) s Set.univ}.ncard := by
  rw [const_count]
  decide

/-! ### Dimension 2: a triangle cut into three at its centre -/

/-- The corners `(0, 0)`, `(1, 0)` and `(0, 1)`. -/
noncomputable def v2 : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 0), (0, 1)]

/-- The three triangles around `(1/3, 1/3)`; triangle `i` leaves out the corner `i`. -/
noncomputable def T2 : Fin 3 → Fin 3 → ℝ × ℝ :=
  ![![(1 / 3, 1 / 3), (1, 0), (0, 1)], ![(1 / 3, 1 / 3), (0, 0), (0, 1)], ![(1 / 3, 1 / 3), (0, 0), (1, 0)]]

theorem v2_indep : AffineIndependent ℝ v2 := by
  refine indep_of_weights _ fun w h0 h1 => ?_
  simp [Fin.sum_univ_three, v2] at h0 h1
  intro j
  fin_cases j <;> simp <;> linarith [h1.1, h1.2]

theorem T2_indep (i : Fin 3) : AffineIndependent ℝ (T2 i) := by
  refine indep_of_weights _ fun w h0 h1 => ?_
  have h : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
    fin_cases i <;> simp [Fin.sum_univ_three, T2] at h0 h1 <;> refine ⟨?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2]
  intro j
  fin_cases j
  exacts [h.1, h.2.1, h.2.2]

/-- The triangle cut in three. -/
noncomputable def K2 : Geometry.SimplicialComplex ℝ (ℝ × ℝ) := glue T2 T2_indep (by
  intro i j hij
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  · refine ⟨(-2 : ℝ) • LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ, -1, ?_, ?_, ?_⟩ <;> intro a <;>
      fin_cases a <;> norm_num [T2, Fin.exists_fin_succ]
  · refine ⟨-LinearMap.fst ℝ ℝ ℝ - (2 : ℝ) • LinearMap.snd ℝ ℝ ℝ, -1, ?_, ?_, ?_⟩ <;> intro a <;>
      fin_cases a <;> norm_num [T2, Fin.exists_fin_succ]
  · refine ⟨LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ, 0, ?_, ?_, ?_⟩ <;> intro a <;>
      fin_cases a <;> norm_num [T2, Fin.exists_fin_succ])

theorem K2_vertices : K2.vertices = {(0, 0), (1, 0), (0, 1), (1 / 3, 1 / 3)} := by
  ext x
  rw [K2, mem_glue_vertices]
  simp only [T2, Fin.exists_fin_succ, Set.mem_insert_iff, Set.mem_singleton_iff, @eq_comm _ x]
  simp
  tauto

theorem K2_finite : K2.faces.Finite := glue_finite _ _ _

theorem K2_space : K2.space = convexHull ℝ (Set.range v2) := by
  ext x
  rw [K2, mem_glue_space]
  constructor
  · rintro ⟨i, hx⟩
    refine convexHull_min ?_ (convex_convexHull ℝ _) hx
    have hp : ((1 / 3, 1 / 3) : ℝ × ℝ) ∈ convexHull ℝ (Set.range v2) :=
      mem_of_weights v2 (fun _ => 1 / 3) (fun _ => by norm_num) (by simp) (by simp [v2, Fin.sum_univ_three])
    have hv : ∀ j, v2 j ∈ convexHull ℝ (Set.range v2) := fun j => subset_convexHull ℝ _ ⟨j, rfl⟩
    rintro _ ⟨a, rfl⟩
    fin_cases i <;> fin_cases a
    exacts [hp, hv 1, hv 2, hp, hv 0, hv 2, hp, hv 0, hv 1]
  · intro hx
    obtain ⟨w, h0, h1, rfl⟩ := exists_weights v2 hx
    rw [Fin.sum_univ_three] at h1
    have hw0 := h0 0
    have hw1 := h0 1
    have hw2 := h0 2
    have h : (w 0 ≤ w 1 ∧ w 0 ≤ w 2) ∨ (w 1 ≤ w 0 ∧ w 1 ≤ w 2) ∨ (w 2 ≤ w 0 ∧ w 2 ≤ w 1) := by grind
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨0, mem_of_weights _ ![3 * w 0, w 1 - w 0, w 2 - w 0] ?_ ?_ ?_⟩
      · intro j; fin_cases j <;> simp <;> linarith
      · simp [Fin.sum_univ_three]; linarith
      · simp [Fin.sum_univ_three, T2, v2]; constructor <;> ring
    · refine ⟨1, mem_of_weights _ ![3 * w 1, w 0 - w 1, w 2 - w 1] ?_ ?_ ?_⟩
      · intro j; fin_cases j <;> simp <;> linarith
      · simp [Fin.sum_univ_three]; linarith
      · simp [Fin.sum_univ_three, T2, v2]; constructor <;> ring
    · refine ⟨2, mem_of_weights _ ![3 * w 2, w 0 - w 2, w 1 - w 2] ?_ ?_ ?_⟩
      · intro j; fin_cases j <;> simp <;> linarith
      · simp [Fin.sum_univ_three]; linarith
      · simp [Fin.sum_univ_three, T2, v2]; constructor <;> ring

/-- Corner `i` has colour `i`; the centre has colour `0`. -/
noncomputable def c2 (x : ℝ × ℝ) : Fin 3 := if x = (1, 0) then 1 else if x = (0, 1) then 2 else 0

theorem c2_rule : ∀ x ∈ K2.vertices, x ∉ convexHull ℝ (v2 '' {c2 x}ᶜ) := by
  rw [K2_vertices]
  rintro x (rfl | rfl | rfl | rfl)
  · exact (rule_corner v2 v2_indep 0 _).2 (by simp [c2])
  · exact (rule_corner v2 v2_indep 1 _).2 (by simp [c2])
  · exact (rule_corner v2 v2_indep 2 _).2 (by simp [c2])
  · exact (rule_iff_coord_ne_zero v2 v2_indep _ (fun _ => 1 / 3) (fun _ => by norm_num) (by simp)
      (by simp [v2, Fin.sum_univ_three])).2 (by norm_num)

/-- Counted by hand: only the triangle without the corner `(0, 0)` has all three colours. -/
theorem K2_full : {s ∈ K2.faces | Set.SurjOn c2 s Set.univ} = {{(1 / 3, 1 / 3), (1, 0), (0, 1)}} := by
  classical
  ext s
  have h0 : c2 ∘ T2 0 = ![0, 1, 2] := by ext a; fin_cases a <;> norm_num [c2, T2]
  have h1 : c2 ∘ T2 1 = ![0, 0, 2] := by ext a; fin_cases a <;> norm_num [c2, T2]
  have h2 : c2 ∘ T2 2 = ![0, 0, 1] := by ext a; fin_cases a <;> norm_num [c2, T2]
  have e : (∃ i, Function.Surjective (c2 ∘ T2 i) ∧ s = Finset.univ.image (T2 i)) ↔
      s = Finset.univ.image (T2 0) := by
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i
      · rfl
      · exact absurd (h1 ▸ hi : Function.Surjective (![0, 0, 2] : Fin 3 → Fin 3)) (by decide)
      · exact absurd (h2 ▸ hi : Function.Surjective (![0, 0, 1] : Fin 3 → Fin 3)) (by decide)
    · exact fun h => ⟨0, h0 ▸ (by decide : Function.Surjective (![0, 1, 2] : Fin 3 → Fin 3)), h⟩
  have h4 : Finset.univ.image (T2 0) = {(1 / 3, 1 / 3), (1, 0), (0, 1)} := by
    ext; simp [T2, Fin.exists_fin_succ, eq_comm]
  rw [K2, glue_full, e, h4, Set.mem_singleton_iff]

theorem K2_count : {s ∈ K2.faces | Set.SurjOn c2 s Set.univ}.ncard = 1 := by
  rw [K2_full, Set.ncard_singleton]

/-- All hypotheses of `sperner_simplex` hold for `K2` and `c2`. -/
theorem K2_sperner : Odd {s ∈ K2.faces | Set.SurjOn c2 s Set.univ}.ncard :=
  sperner_simplex v2 v2_indep K2 K2_space K2_finite c2 c2_rule

end LeanBoard.Sperner.SimplexTest
