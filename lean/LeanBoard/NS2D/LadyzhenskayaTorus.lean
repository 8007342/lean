import Mathlib
import LeanBoard.NS2D.Defs

/-! L4: Ladyzhenskaya's inequality on the unit square, for periodic functions. Statements: `LeanBoard/Drafts/NS2D.lean`; plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

namespace LadyzhenskayaTorus

/-- Lebesgue measure on one period. -/
noncomputable abbrev unitMeas : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

/-- The point of the plane with coordinates `z`. -/
noncomputable def pt (z : ℝ × ℝ) : ClayNavierStokes.Space 2 :=
  z.1 • EuclideanSpace.single 0 1 + z.2 • EuclideanSpace.single 1 1

theorem continuous_pt : Continuous pt := by unfold pt; fun_prop

theorem integrable_line {h : ℝ → ℝ} (hh : Continuous h) : Integrable h unitMeas :=
  (hh.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self

theorem integrable_square {G : ℝ × ℝ → ℝ} (hG : Continuous G) : Integrable G (unitMeas.prod unitMeas) := by
  rw [Measure.prod_restrict]
  exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)

/-- An integral over the unit box of `Space 2` as an integral over a product. -/
theorem integral_box (G : ClayNavierStokes.Space 2 → ℝ) :
    ∫ x in {x : ClayNavierStokes.Space 2 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, G x =
      ∫ z, G (pt z) ∂(unitMeas.prod unitMeas) := by
  let E : ℝ × ℝ ≃ᵐ ClayNavierStokes.Space 2 :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hE : MeasurePreserving E volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm.trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have he : ∀ z, E z = pt z := by
    intro z
    ext i
    fin_cases i <;> simp [E, pt, MeasurableEquiv.finTwoArrow]
  rw [← hE.setIntegral_preimage_emb E.measurableEmbedding, Measure.prod_restrict]
  have hs : E ⁻¹' {x : ClayNavierStokes.Space 2 | ∀ i, x i ∈ Ico (0 : ℝ) 1} = Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
    ext z
    simp only [mem_preimage, he, mem_setOf_eq, Fin.forall_fin_two, mem_prod]
    simp [pt]
  rw [hs]
  simp only [he]
  rfl

/-- On one period a function is at most its mean plus the integral of a bound of its derivative. -/
theorem le_integral_add {h h' k : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x) (hc' : Continuous h')
    (hk : Continuous k) (hb : ∀ x, |h' x| ≤ k x) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    h s ≤ ∫ r, (h r + k r) ∂unitMeas := by
  have hc : Continuous h := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have k0 : ∀ x, 0 ≤ k x := fun x => (abs_nonneg _).trans (hb x)
  have key : ∀ r ∈ Ico (0 : ℝ) 1, h s ≤ h r + ∫ x, k x ∂unitMeas := by
    intro r hr
    have e : ∫ x in r..s, h' x = h s - h r :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc'.intervalIntegrable _ _)
    have hsub : uIoc r s ⊆ Ico (0 : ℝ) 1 := fun x hx =>
      ⟨(le_min hr.1 hs.1).trans hx.1.le, hx.2.trans_lt (max_lt hr.2 hs.2)⟩
    have i1 : IntegrableOn k (uIoc r s) := IntegrableOn.mono_set (integrable_line hk) hsub
    have i2 : IntegrableOn (fun x => ‖h' x‖) (uIoc r s) :=
      IntegrableOn.mono_set (integrable_line hc'.norm) hsub
    have a : ‖∫ x in r..s, h' x‖ ≤ ∫ x in uIoc r s, ‖h' x‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    have b : ∫ x in uIoc r s, ‖h' x‖ ≤ ∫ x in uIoc r s, k x := integral_mono i2 i1 hb
    have c : ∫ x in uIoc r s, k x ≤ ∫ x, k x ∂unitMeas :=
      setIntegral_mono_set (integrable_line hk) (Eventually.of_forall k0) (Eventually.of_forall hsub)
    rw [e] at a
    have := (le_abs_self _).trans a
    linarith
  have hm : ∫ _r, h s ∂unitMeas ≤ ∫ r, (h r + ∫ x, k x ∂unitMeas) ∂unitMeas :=
    setIntegral_mono_on (integrable_line continuous_const) (integrable_line (hc.add continuous_const))
      measurableSet_Ico key
  rw [integral_add (integrable_line hc) (integrable_line continuous_const)] at hm
  rw [integral_add (integrable_line hc) (integrable_line hk)]
  simpa using hm

/-- Cauchy-Schwarz on the unit square. -/
theorem sq_integral_mul_le {u v : ℝ × ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    (∫ z, u z * v z ∂(unitMeas.prod unitMeas)) ^ 2 ≤
      (∫ z, u z ^ 2 ∂(unitMeas.prod unitMeas)) * ∫ z, v z ^ 2 ∂(unitMeas.prod unitMeas) := by
  have h : ∀ c : ℝ, 0 ≤ (∫ z, v z ^ 2 ∂(unitMeas.prod unitMeas)) * (c * c) +
      (-2 * ∫ z, u z * v z ∂(unitMeas.prod unitMeas)) * c + ∫ z, u z ^ 2 ∂(unitMeas.prod unitMeas) := by
    intro c
    have h0 : 0 ≤ ∫ z, (u z - c * v z) ^ 2 ∂(unitMeas.prod unitMeas) := integral_nonneg fun z => sq_nonneg _
    have e : (fun z => (u z - c * v z) ^ 2) = fun z => (c * c) * v z ^ 2 + (-2 * c) * (u z * v z) + u z ^ 2 := by
      funext z; ring
    rw [e, integral_add (integrable_square (by fun_prop)) (integrable_square (by fun_prop)),
      integral_add (integrable_square (by fun_prop)) (integrable_square (by fun_prop)),
      integral_const_mul, integral_const_mul] at h0
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  linarith

/-- The inequality on the product of two intervals, from bounds of the two partial derivatives of `F ^ 2`. -/
theorem square_ineq {F D P Q : ℝ × ℝ → ℝ} (hF : Continuous F) (hD : Continuous D) (hP : Continuous P)
    (hQ : Continuous Q) (dP : ∀ s t, HasDerivAt (fun s => F (s, t)) (P (s, t)) s)
    (dQ : ∀ s t, HasDerivAt (fun t => F (s, t)) (Q (s, t)) t)
    (bP : ∀ z, |P z| ≤ D z) (bQ : ∀ z, |Q z| ≤ D z) :
    ∫ z, F z ^ 4 ∂(unitMeas.prod unitMeas) ≤ 8 * (∫ z, F z ^ 2 ∂(unitMeas.prod unitMeas)) *
      ((∫ z, F z ^ 2 ∂(unitMeas.prod unitMeas)) + ∫ z, D z ^ 2 ∂(unitMeas.prod unitMeas)) := by
  let w : ℝ × ℝ → ℝ := fun z => F z ^ 2 + 2 * |F z| * D z
  have hw : Continuous w := by fun_prop
  have iw := integrable_square hw
  have D0 : ∀ z, 0 ≤ D z := fun z => (abs_nonneg _).trans (bP z)
  have w0 : ∀ z, 0 ≤ w z := fun z => by have := D0 z; positivity
  have bd : ∀ a b d : ℝ, |b| ≤ d → |2 * a * b| ≤ 2 * |a| * d := by
    intro a b d h
    rw [abs_mul, abs_mul, abs_two]
    gcongr
  have hA : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t, F (s, t) ^ 2 ≤ ∫ r, w (r, t) ∂unitMeas := by
    intro s hs t
    refine le_integral_add (h := fun s => F (s, t) ^ 2) (h' := fun s => 2 * F (s, t) * P (s, t))
      (k := fun s => 2 * |F (s, t)| * D (s, t)) (fun x => ?_) (by fun_prop) (by fun_prop)
      (fun x => bd _ _ _ (bP _)) hs
    exact ((dP x t).fun_pow 2).congr_deriv (by simp)
  have hB : ∀ t ∈ Ico (0 : ℝ) 1, ∀ s, F (s, t) ^ 2 ≤ ∫ r, w (s, r) ∂unitMeas := by
    intro t ht s
    refine le_integral_add (h := fun t => F (s, t) ^ 2) (h' := fun t => 2 * F (s, t) * Q (s, t))
      (k := fun t => 2 * |F (s, t)| * D (s, t)) (fun x => ?_) (by fun_prop) (by fun_prop)
      (fun x => bd _ _ _ (bQ _)) ht
    exact ((dQ s x).fun_pow 2).congr_deriv (by simp)
  have step : ∫ z, F z ^ 4 ∂(unitMeas.prod unitMeas) ≤ (∫ z, w z ∂(unitMeas.prod unitMeas)) ^ 2 := by
    have e : (∫ z, w z ∂(unitMeas.prod unitMeas)) ^ 2 =
        ∫ z, (∫ r, w (z.1, r) ∂unitMeas) * (∫ r, w (r, z.2) ∂unitMeas) ∂(unitMeas.prod unitMeas) := by
      rw [integral_prod_mul (fun s => ∫ r, w (s, r) ∂unitMeas) (fun t => ∫ r, w (r, t) ∂unitMeas),
        ← integral_prod _ iw, ← integral_prod_symm _ iw, sq]
    rw [e]
    refine integral_mono_ae (integrable_square (by fun_prop))
      (iw.integral_prod_left.mul_prod iw.integral_prod_right) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with z hz
    have a := hA z.1 hz.1 z.2
    have b := hB z.2 hz.2 z.1
    calc F z ^ 4 = F z ^ 2 * F z ^ 2 := by ring
      _ ≤ _ := mul_le_mul b a (sq_nonneg _) ((sq_nonneg _).trans b)
  have cs := sq_integral_mul_le (u := fun z => |F z|) (v := fun z => |F z| + 2 * D z) (by fun_prop) (by fun_prop)
  have ew : (fun z => |F z| * (|F z| + 2 * D z)) = w := by
    funext z
    simp only [w]
    rw [← sq_abs (F z)]; ring
  simp only [sq_abs] at cs
  rw [ew] at cs
  have last : ∫ z, (|F z| + 2 * D z) ^ 2 ∂(unitMeas.prod unitMeas) ≤
      8 * ((∫ z, F z ^ 2 ∂(unitMeas.prod unitMeas)) + ∫ z, D z ^ 2 ∂(unitMeas.prod unitMeas)) := by
    rw [← integral_add (integrable_square (by fun_prop)) (integrable_square (by fun_prop)), ← integral_const_mul]
    refine integral_mono (integrable_square (by fun_prop)) (integrable_square (by fun_prop)) fun z => ?_
    simp only
    nlinarith [sq_nonneg (|F z| - 2 * D z), sq_abs (F z), sq_nonneg (F z)]
  have X0 : 0 ≤ ∫ z, F z ^ 2 ∂(unitMeas.prod unitMeas) := integral_nonneg fun z => sq_nonneg _
  have := mul_le_mul_of_nonneg_left last X0
  linarith

end LadyzhenskayaTorus

/-- **L4:** Periodic Ladyzhenskaya inequality on the unit 2-torus `[0, 1)²`. -/
theorem periodic_ladyzhenskaya_2d :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ClayNavierStokes.Space 2 → ℝ,
      ContDiff ℝ 1 f → ClayNavierStokes.IsOnePeriodic f →
      (∫ x in {x : ClayNavierStokes.Space 2 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, f x ^ 4) ≤
        C * (∫ x in {x : ClayNavierStokes.Space 2 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, f x ^ 2) *
          ((∫ x in {x : ClayNavierStokes.Space 2 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, f x ^ 2) +
           ∫ x in {x : ClayNavierStokes.Space 2 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ f x‖ ^ 2) := by
  open LadyzhenskayaTorus in
  refine ⟨8, by norm_num, fun f hf _ => ?_⟩
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hp := continuous_pt
  have hfc := hf.continuous
  have bound : ∀ (i : Fin 2) x, |fderiv ℝ f x (EuclideanSpace.single i 1)| ≤ ‖fderiv ℝ f x‖ := fun i x => by
    simpa using (fderiv ℝ f x).le_opNorm (EuclideanSpace.single i 1)
  have hd : ∀ x, HasFDerivAt f (fderiv ℝ f x) x := fun x => (hf.differentiable (by simp) x).hasFDerivAt
  simp only [integral_box]
  refine square_ineq (F := fun z => f (pt z)) (D := fun z => ‖fderiv ℝ f (pt z)‖)
    (P := fun z => fderiv ℝ f (pt z) (EuclideanSpace.single 0 1))
    (Q := fun z => fderiv ℝ f (pt z) (EuclideanSpace.single 1 1)) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun s t => ?_) (fun s t => ?_) (fun z => bound _ _) (fun z => bound _ _)
  · refine (hd (pt (s, t))).comp_hasDerivAt s (f := fun s => pt (s, t)) ?_
    simpa [pt] using ((hasDerivAt_id s).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
      (t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  · refine (hd (pt (s, t))).comp_hasDerivAt t (f := fun t => pt (s, t)) ?_
    simpa [pt] using ((hasDerivAt_id t).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
      (s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

end LeanBoard.NS2D
