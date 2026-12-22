import LeanBoard.Defs.ClayNavierStokes

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

/-- The unit box, one period of a periodic field. -/
def box (n : ℕ) : Set (Space n) := {x | ∀ i, x i ∈ Ico (0 : ℝ) 1}

/-- The closed unit box. -/
def cube (n : ℕ) : Set (Space n) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem box_subset_cube : box n ⊆ cube n :=
  fun _ hx i => Ico_subset_Icc_self (hx i)

theorem measurableSet_box : MeasurableSet (box n) := by
  have : box n = ⋂ i, (fun x : Space n => x i) ⁻¹' Ico (0 : ℝ) 1 := by ext; simp [box]
  rw [this]
  exact .iInter fun i => (by fun_prop : Measurable fun x : Space n => x i) measurableSet_Ico

theorem isCompact_cube : IsCompact (cube n) := by
  have h : IsCompact (pi univ fun _ : Fin n => Icc (0 : ℝ) 1) := isCompact_univ_pi fun _ => isCompact_Icc
  convert (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.2 h using 1
  ext x; simp only [cube, mem_setOf_eq, mem_preimage, mem_univ_pi]; rfl

/-- A continuous function is integrable over the box. -/
theorem integrableOn_box {f : Space n → F} (hf : Continuous f) : IntegrableOn f (box n) :=
  (hf.continuousOn.integrableOn_compact isCompact_cube).mono_set box_subset_cube

/-- A periodic function does not change under whole steps. -/
theorem IsOnePeriodic.add_int {α : Sort*} {f : Space n → α} (hf : IsOnePeriodic f) (m : Fin n → ℤ) (x : Space n) :
    f (x + ∑ i, m i • EuclideanSpace.single i (1 : ℝ)) = f x := by
  have one : ∀ i (k : ℤ) y, f (y + k • EuclideanSpace.single i (1 : ℝ)) = f y := by
    intro i k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => intro y; rw [add_smul, one_smul, ← add_assoc, hf, ih]
    | pred k ih =>
      intro y
      rw [← hf, sub_smul, one_smul, add_assoc, sub_add_cancel, ih]
  have all : ∀ s : Finset (Fin n), ∀ y, f (y + ∑ i ∈ s, m i • EuclideanSpace.single i (1 : ℝ)) = f y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => intro y; rw [Finset.sum_insert hi, ← add_assoc, ih, one]
  exact all _ x

/-- Whole steps bring every point into the box. -/
theorem exists_add_int_mem_box (x : Space n) :
    ∃ m : Fin n → ℤ, x + ∑ i, m i • EuclideanSpace.single i (1 : ℝ) ∈ box n := by
  refine ⟨fun i => -⌊x i⌋, fun j => ?_⟩
  have : (x + ∑ i, (-⌊x i⌋) • EuclideanSpace.single i (1 : ℝ)) j = Int.fract (x j) := by
    simp [Finset.sum_apply, Pi.single_apply, Int.fract, sub_eq_add_neg]
  rw [this]
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- The derivative of a periodic function is periodic. -/
theorem IsOnePeriodic.fderiv {f : Space n → F} (hf : IsOnePeriodic f) : IsOnePeriodic (fderiv ℝ f) := by
  intro x i
  rw [← fderiv_comp_add_right]
  congr 1
  funext y
  exact hf y i

/-- Space and time, from time 0 on. -/
abbrev halfSpace (n : ℕ) : Set (Space n × ℝ) := univ ×ˢ Ici 0

section Slices

variable {u : Space n → ℝ → F} (hu : ContDiffOn ℝ ∞ (↿u) (univ ×ˢ Ici 0))
include hu

theorem contDiff_slice {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ ∞ (u · t) := by
  have h : ContDiffOn ℝ ∞ (fun x : Space n => ((x, t) : Space n × ℝ)) univ :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  exact contDiffOn_univ.1 (hu.comp h fun x _ => ⟨mem_univ _, ht⟩)

theorem continuousOn_fderivWithin_joint :
    ContinuousOn (fderivWithin ℝ (↿u) (halfSpace n)) (halfSpace n) :=
  hu.continuousOn_fderivWithin (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)) (by simp)

theorem hasFDerivWithinAt_joint (x : Space n) {t : ℝ} (ht : 0 ≤ t) :
    HasFDerivWithinAt (↿u) (fderivWithin ℝ (↿u) (halfSpace n) (x, t)) (halfSpace n) (x, t) :=
  (hu.differentiableOn (by simp) (x, t) ⟨mem_univ _, ht⟩).hasFDerivWithinAt

theorem hasDerivWithinAt_time (x : Space n) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (u x ·) (fderivWithin ℝ (↿u) (halfSpace n) (x, t) (0, 1)) (Ici 0) t := by
  have h : HasDerivWithinAt (fun s : ℝ => ((x, s) : Space n × ℝ)) (0, 1) (Ici 0) t :=
    (hasDerivWithinAt_const _ _ _).prodMk (hasDerivWithinAt_id _ _)
  exact (hasFDerivWithinAt_joint hu x ht).comp_hasDerivWithinAt t h fun s hs => ⟨mem_univ _, hs⟩

theorem hasFDerivAt_space (x : Space n) {t : ℝ} (ht : 0 ≤ t) :
    HasFDerivAt (u · t) ((fderivWithin ℝ (↿u) (halfSpace n) (x, t)).comp (.inl ℝ (Space n) ℝ)) x := by
  have h : HasFDerivWithinAt (fun y : Space n => ((y, t) : Space n × ℝ)) (.inl ℝ (Space n) ℝ) univ x :=
    (hasFDerivAt_prodMk_left x t).hasFDerivWithinAt
  have hm : MapsTo (fun y : Space n => ((y, t) : Space n × ℝ)) univ (halfSpace n) := fun y _ => ⟨mem_univ _, ht⟩
  exact hasFDerivWithinAt_univ.1 ((hasFDerivWithinAt_joint hu x ht).comp (g := ↿u) x h hm)

end Slices

end ClayNavierStokes
