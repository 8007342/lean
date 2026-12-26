import Mathlib
import LeanBoard.NS2D.LadyzhenskayaTorus
import LeanBoard.NS3D.Defs

/-! E1: Ladyzhenskaya's inequality on the unit cube.
Statements: `LeanBoard/Drafts/NSNext.lean`; plan: `plan/ns-next.md`.

On each slice `x₀ = t` the inequality of the unit square bounds `∫ f⁴` by the energy of the slice times its `H¹` norm.
The energy of a slice is at most `∫ (f² + 2 |f| |∇f|)` over the cube, and Cauchy-Schwarz bounds that. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS3D

namespace LadyzhenskayaCube

open LeanBoard.NS2D.LadyzhenskayaTorus (unitMeas le_integral_add square_ineq integrable_line integrable_square)

/-- Lebesgue measure on the unit cube. -/
noncomputable abbrev cubeMeas : Measure (ℝ × ℝ × ℝ) := unitMeas.prod (unitMeas.prod unitMeas)

/-- The point of space with coordinates `z`. -/
noncomputable def pt (z : ℝ × ℝ × ℝ) : ClayNavierStokes.Space 3 :=
  z.1 • EuclideanSpace.single 0 1 + z.2.1 • EuclideanSpace.single 1 1 + z.2.2 • EuclideanSpace.single 2 1

theorem continuous_pt : Continuous pt := by unfold pt; fun_prop

theorem integrable_cube {G : ℝ × ℝ × ℝ → ℝ} (hG : Continuous G) : Integrable G cubeMeas := by
  rw [cubeMeas, Measure.prod_restrict, Measure.prod_restrict]
  exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
    (prod_mono Ico_subset_Icc_self (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self))

/-- An integral over the unit box of `Space 3` as an integral over a product. -/
theorem integral_box (G : ClayNavierStokes.Space 3 → ℝ) :
    ∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, G x = ∫ z, G (pt z) ∂cubeMeas := by
  let E : ℝ × ℝ × ℝ ≃ᵐ ClayNavierStokes.Space 3 :=
    (((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow.symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have hE : MeasurePreserving E volume volume :=
    (((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have he : ∀ z, E z = pt z := by
    intro z
    ext i
    fin_cases i <;> simp [E, pt, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinSuccAbove,
      Fin.insertNthEquiv] <;> rfl
  rw [← hE.setIntegral_preimage_emb E.measurableEmbedding, cubeMeas, Measure.prod_restrict, Measure.prod_restrict]
  have hs : E ⁻¹' {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1} =
      Ico (0 : ℝ) 1 ×ˢ (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) := by
    ext z
    simp only [mem_preimage, he, mem_setOf_eq, Fin.forall_fin_succ, mem_prod]
    simp [pt]
  rw [hs]
  simp only [he]
  rfl

/-- Cauchy-Schwarz on the unit cube. -/
theorem sq_integral_mul_le {u v : ℝ × ℝ × ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    (∫ z, u z * v z ∂cubeMeas) ^ 2 ≤ (∫ z, u z ^ 2 ∂cubeMeas) * ∫ z, v z ^ 2 ∂cubeMeas := by
  have h : ∀ c : ℝ, 0 ≤ (∫ z, v z ^ 2 ∂cubeMeas) * (c * c) +
      (-2 * ∫ z, u z * v z ∂cubeMeas) * c + ∫ z, u z ^ 2 ∂cubeMeas := by
    intro c
    have h0 : 0 ≤ ∫ z, (u z - c * v z) ^ 2 ∂cubeMeas := integral_nonneg fun z => sq_nonneg _
    have e : (fun z => (u z - c * v z) ^ 2) = fun z => (c * c) * v z ^ 2 + (-2 * c) * (u z * v z) + u z ^ 2 := by
      funext z; ring
    rw [e, integral_add (integrable_cube (by fun_prop)) (integrable_cube (by fun_prop)),
      integral_add (integrable_cube (by fun_prop)) (integrable_cube (by fun_prop)),
      integral_const_mul, integral_const_mul] at h0
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  linarith

/-- The inequality on the product of three intervals, from bounds of the three partial derivatives of `F`. -/
theorem cube_ineq {F D P Q R : ℝ × ℝ × ℝ → ℝ} (hF : Continuous F) (hD : Continuous D) (hP : Continuous P)
    (hQ : Continuous Q) (hR : Continuous R) (dP : ∀ t z, HasDerivAt (fun t => F (t, z)) (P (t, z)) t)
    (dQ : ∀ t s r, HasDerivAt (fun s => F (t, s, r)) (Q (t, s, r)) s)
    (dR : ∀ t s r, HasDerivAt (fun r => F (t, s, r)) (R (t, s, r)) r)
    (bP : ∀ z, |P z| ≤ D z) (bQ : ∀ z, |Q z| ≤ D z) (bR : ∀ z, |R z| ≤ D z) :
    (∫ z, F z ^ 4 ∂cubeMeas) ^ 2 ≤ 512 * (∫ z, F z ^ 2 ∂cubeMeas) *
      ((∫ z, F z ^ 2 ∂cubeMeas) + ∫ z, D z ^ 2 ∂cubeMeas) ^ 3 := by
  let w : ℝ × ℝ × ℝ → ℝ := fun z => F z ^ 2 + 2 * |F z| * D z
  have hw : Continuous w := by fun_prop
  have iw := integrable_cube hw
  have i2 : Integrable (fun z => F z ^ 2) cubeMeas := integrable_cube (by fun_prop)
  have iD : Integrable (fun z => D z ^ 2) cubeMeas := integrable_cube (by fun_prop)
  have i4 : Integrable (fun z => F z ^ 4) cubeMeas := integrable_cube (by fun_prop)
  have D0 : ∀ z, 0 ≤ D z := fun z => (abs_nonneg _).trans (bP z)
  set W := ∫ z, w z ∂cubeMeas with hWdef
  set A := ∫ z, F z ^ 2 ∂cubeMeas with hA
  set G := ∫ z, D z ^ 2 ∂cubeMeas with hG
  have A0 : 0 ≤ A := integral_nonneg fun z => sq_nonneg _
  have G0 : 0 ≤ G := integral_nonneg fun z => sq_nonneg _
  -- the energy of a slice
  have slice : ∀ t ∈ Ico (0 : ℝ) 1, ∫ z, F (t, z) ^ 2 ∂(unitMeas.prod unitMeas) ≤ W := by
    intro t ht
    rw [hWdef, cubeMeas, integral_prod_symm _ iw]
    refine integral_mono (integrable_square (by fun_prop)) iw.integral_prod_right fun z => ?_
    refine le_integral_add (h := fun t => F (t, z) ^ 2) (h' := fun t => 2 * F (t, z) * P (t, z))
      (k := fun t => 2 * |F (t, z)| * D (t, z)) (fun x => ?_) (by fun_prop) (by fun_prop) (fun x => ?_) ht
    · exact ((dP x z).fun_pow 2).congr_deriv (by simp)
    · rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (bP _) (by positivity)
  have step : ∫ z, F z ^ 4 ∂cubeMeas ≤ 8 * W * (A + G) := by
    rw [hA, hG, cubeMeas, integral_prod _ i4, integral_prod _ i2, integral_prod _ iD,
      ← integral_add i2.integral_prod_left iD.integral_prod_left, ← integral_const_mul]
    refine setIntegral_mono_on i4.integral_prod_left ((i2.integral_prod_left.add iD.integral_prod_left).const_mul _)
      measurableSet_Ico fun t ht => ?_
    refine (square_ineq (F := fun z => F (t, z)) (D := fun z => D (t, z)) (P := fun z => Q (t, z))
      (Q := fun z => R (t, z)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (fun s r => dQ t s r)
      (fun s r => dR t s r) (fun z => bQ _) (fun z => bR _)).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (slice t ht) (by norm_num)) ?_
    exact add_nonneg (integral_nonneg fun z => sq_nonneg _) (integral_nonneg fun z => sq_nonneg _)
  have cs := sq_integral_mul_le (u := fun z => |F z|) (v := fun z => |F z| + 2 * D z) (by fun_prop) (by fun_prop)
  have ew : (fun z => |F z| * (|F z| + 2 * D z)) = w := by
    funext z
    simp only [w]
    rw [← sq_abs (F z)]; ring
  simp only [sq_abs] at cs
  rw [ew] at cs
  have last : ∫ z, (|F z| + 2 * D z) ^ 2 ∂cubeMeas ≤ 8 * (A + G) := by
    rw [hA, hG, ← integral_add i2 iD, ← integral_const_mul]
    refine integral_mono (integrable_cube (by fun_prop)) (integrable_cube (by fun_prop)) fun z => ?_
    simp only
    nlinarith [sq_nonneg (|F z| - 2 * D z), sq_abs (F z), sq_nonneg (F z)]
  have hW2 : W ^ 2 ≤ A * (8 * (A + G)) := cs.trans (mul_le_mul_of_nonneg_left last A0)
  have h4 : 0 ≤ ∫ z, F z ^ 4 ∂cubeMeas := integral_nonneg fun z => by positivity
  calc (∫ z, F z ^ 4 ∂cubeMeas) ^ 2 ≤ (8 * W * (A + G)) ^ 2 := pow_le_pow_left₀ h4 step 2
    _ = 64 * (A + G) ^ 2 * W ^ 2 := by ring
    _ ≤ 64 * (A + G) ^ 2 * (A * (8 * (A + G))) := mul_le_mul_of_nonneg_left hW2 (by positivity)
    _ = _ := by ring

end LadyzhenskayaCube

/-- **E1:** 3D periodic Ladyzhenskaya inequality on `[0, 1)³`. -/
theorem periodic_ladyzhenskaya_3d :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ClayNavierStokes.Space 3 → ℝ,
      ContDiff ℝ 1 f → ClayNavierStokes.IsOnePeriodic f →
      (∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, f x ^ 4) ^ 2 ≤
        C * (∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, f x ^ 2) *
          ((∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, f x ^ 2) +
           ∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ f x‖ ^ 2) ^ 3 := by
  open LadyzhenskayaCube in
  refine ⟨512, by norm_num, fun f hf _ => ?_⟩
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hp := continuous_pt
  have hfc := hf.continuous
  have bound : ∀ (i : Fin 3) x, |fderiv ℝ f x (EuclideanSpace.single i 1)| ≤ ‖fderiv ℝ f x‖ := fun i x => by
    simpa using (fderiv ℝ f x).le_opNorm (EuclideanSpace.single i 1)
  have hd : ∀ x, HasFDerivAt f (fderiv ℝ f x) x := fun x => (hf.differentiable (by simp) x).hasFDerivAt
  have hs : ∀ (i : Fin 3) (t : ℝ), HasDerivAt (fun t : ℝ => t • (EuclideanSpace.single i 1 : ClayNavierStokes.Space 3))
      (EuclideanSpace.single i 1) t := fun i t => by
    simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single i 1 : ClayNavierStokes.Space 3)
  simp only [integral_box]
  refine cube_ineq (F := fun z => f (pt z)) (D := fun z => ‖fderiv ℝ f (pt z)‖)
    (P := fun z => fderiv ℝ f (pt z) (EuclideanSpace.single 0 1))
    (Q := fun z => fderiv ℝ f (pt z) (EuclideanSpace.single 1 1))
    (R := fun z => fderiv ℝ f (pt z) (EuclideanSpace.single 2 1)) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (fun t z => ?_) (fun t s r => ?_) (fun t s r => ?_)
    (fun z => bound _ _) (fun z => bound _ _) (fun z => bound _ _)
  · refine (hd (pt (t, z))).comp_hasDerivAt t (f := fun t => pt (t, z)) ?_
    simpa only [pt] using ((hs 0 t).add_const (z.1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).add_const
      (z.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  · refine (hd (pt (t, s, r))).comp_hasDerivAt s (f := fun s => pt (t, s, r)) ?_
    simpa only [pt] using ((hs 1 s).const_add (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add_const
      (r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  · refine (hd (pt (t, s, r))).comp_hasDerivAt r (f := fun r => pt (t, s, r)) ?_
    simpa only [pt] using (hs 2 r).const_add
      (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

end LeanBoard.NS3D
