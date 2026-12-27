import LeanBoard.BKM.LogBound
import LeanBoard.NS3D.TimeSet
import LeanBoard.Proofs.PeriodicUniqueness.EnergyEstimate

/-!
# `K2`: the growth of the third derivatives

`Y = ∑ ∫ |∂ᵢ∂ⱼ∂ₖv|²` obeys `Y' ≤ C max|∇v| Y`, for every viscosity `ν ≥ 0` with one constant. Transport and pressure do
no work, friction has the right sign. Of the rest only `(∂ᵢ∂ⱼv · ∇)∂ₖv` is dangerous,
and `∫ |∂ᵢw|⁴ ≤ 9 max|w|² ∫ |∂ᵢ∂ᵢw|²` tames it. Plan: `plan/bkm.md`.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff Laplacian

namespace LeanBoard.BKM

/-! ### At one time -/

section Space

variable {U : Space 3 → Space 3} {q : Space 3 → ℝ}

/-- `∫ |∂ᵢw|⁴ ≤ 9 max|w|² ∫ |∂ᵢ∂ᵢw|²`, by one integration by parts. -/
private lemma fourth_power {w : Space 3 → Space 3} (hw : ContDiff ℝ ∞ w) (hp : IsOnePeriodic w) {M : ℝ}
    (hM : ∀ x, ‖w x‖ ≤ M) (i : Fin 3) :
    ∫ x in box 3, ‖D i w x‖ ^ 4 ≤ 9 * M ^ 2 * ∫ x in box 3, ‖D i (D i w) x‖ ^ 2 := by
  have h1 := D_contDiff hw i
  have h2 := D_contDiff h1 i
  have p1 := D_periodic hp i
  let φ : Space 3 → ℝ := fun x => ‖D i w x‖ ^ 2 * inner ℝ (w x) (D i w x)
  have hφ : ContDiff ℝ ∞ φ := (h1.norm_sq ℝ).mul (hw.inner ℝ h1)
  have hφp : IsOnePeriodic φ := fun x j => by simp only [φ, hp x j, p1 x j]
  have hD : ∀ x, D i φ x = 2 * inner ℝ (D i w x) (D i (D i w) x) * inner ℝ (w x) (D i w x) +
      ‖D i w x‖ ^ 2 * (‖D i w x‖ ^ 2 + inner ℝ (w x) (D i (D i w) x)) := fun x => by
    have a1 := (hw.differentiable (by simp) x).hasFDerivAt
    have a2 := (h1.differentiable (by simp) x).hasFDerivAt
    have a3 := congrArg (fun A => A (EuclideanSpace.single i 1)) (a2.norm_sq.mul (a1.inner ℝ a2)).fderiv
    refine (a3 : D i φ x = _).trans ?_
    simp [D, real_inner_self_eq_norm_sq]
    ring
  have hpt : ∀ x, ‖D i w x‖ ^ 4 ≤ 2 * D i φ x + 9 * M ^ 2 * ‖D i (D i w) x‖ ^ 2 := fun x => by
    have hM0 := (norm_nonneg _).trans (hM x)
    have c1 := abs_le.1 (abs_real_inner_le_norm (D i w x) (D i (D i w) x))
    have c2 := abs_le.1 (abs_real_inner_le_norm (w x) (D i w x))
    have c3 := abs_le.1 (abs_real_inner_le_norm (w x) (D i (D i w) x))
    have b1 : |inner ℝ (D i w x) (D i (D i w) x) * inner ℝ (w x) (D i w x)| ≤
        (‖D i w x‖ * ‖D i (D i w) x‖) * (M * ‖D i w x‖) := by
      rw [abs_mul]
      exact mul_le_mul (abs_real_inner_le_norm _ _) ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))) (abs_nonneg _) (by positivity)
    have b2 : |inner ℝ (w x) (D i (D i w) x)| ≤ M * ‖D i (D i w) x‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
    rw [hD]
    have b3 := (abs_le.1 b1).1
    have b4 := mul_le_mul_of_nonneg_left (abs_le.1 b2).1 (sq_nonneg ‖D i w x‖)
    generalize ‖D i w x‖ = a at *
    generalize ‖D i (D i w) x‖ = c at *
    nlinarith [sq_nonneg (a ^ 2 - 3 * M * c)]
  have hz : ∫ x in box 3, D i φ x = 0 := integral_box_fderiv (hφ.of_le (by simp)) hφp i
  have cφ := (D_contDiff hφ i).continuous
  have c1 := h1.continuous
  have c2 := h2.continuous
  calc ∫ x in box 3, ‖D i w x‖ ^ 4 ≤ ∫ x in box 3, (2 * D i φ x + 9 * M ^ 2 * ‖D i (D i w) x‖ ^ 2) :=
        integral_mono (integrableOn_box (by fun_prop)) (integrableOn_box (by fun_prop)) hpt
    _ = _ := by
        rw [integral_add (integrableOn_box (by fun_prop)) (integrableOn_box (by fun_prop)), integral_const_mul,
          integral_const_mul, hz, mul_zero, zero_add]

/-- The sum of the squares of the second and of the third derivatives. -/
private noncomputable def s2 (U : Space 3 → Space 3) (x : Space 3) : ℝ := ∑ i, ∑ j, ‖D i (D j U) x‖ ^ 2
private noncomputable def s3 (U : Space 3 → Space 3) (x : Space 3) : ℝ := ∑ i, ∑ j, ∑ k, ‖D i (D j (D k U)) x‖ ^ 2

private lemma s2_continuous (hU : ContDiff ℝ ∞ U) : Continuous (s2 U) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (D_contDiff (D_contDiff hU j) i).continuous.norm.pow 2

private lemma s3_continuous (hU : ContDiff ℝ ∞ U) : Continuous (s3 U) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
    (D_contDiff (D_contDiff (D_contDiff hU k) j) i).continuous.norm.pow 2

private lemma s2_nonneg (U : Space 3 → Space 3) (x : Space 3) : 0 ≤ s2 U x := by unfold s2; positivity
private lemma s3_nonneg (U : Space 3 → Space 3) (x : Space 3) : 0 ≤ s3 U x := by unfold s3; positivity

private lemma le_s2 (U : Space 3 → Space 3) (x : Space 3) (i j : Fin 3) : ‖D i (D j U) x‖ ≤ √(s2 U x) := by
  refine Real.le_sqrt_of_sq_le ?_
  refine (Finset.single_le_sum (f := fun j => ‖D i (D j U) x‖ ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, ‖D i (D j U) x‖ ^ 2)
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)

private lemma le_s3 (U : Space 3 → Space 3) (x : Space 3) (i j k : Fin 3) :
    ‖D i (D j (D k U)) x‖ ≤ √(s3 U x) := by
  refine Real.le_sqrt_of_sq_le ?_
  refine (Finset.single_le_sum (f := fun k => ‖D i (D j (D k U)) x‖ ^ 2) (fun k _ => sq_nonneg _)
    (Finset.mem_univ k)).trans ?_
  refine (Finset.single_le_sum (f := fun j => ∑ k, ‖D i (D j (D k U)) x‖ ^ 2)
    (fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, ∑ k, ‖D i (D j (D k U)) x‖ ^ 2)
    (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i)

private lemma integral_s3 (hU : ContDiff ℝ ∞ U) : ∫ x in box 3, s3 U x = third U := by
  have hc : ∀ i j k, Continuous fun x => ‖D i (D j (D k U)) x‖ ^ 2 := fun i j k =>
    (D_contDiff (D_contDiff (D_contDiff hU k) j) i).continuous.norm.pow 2
  unfold s3 third
  rw [integral_finsetSum _ fun i _ => integrableOn_box (continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => hc i j k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrableOn_box (continuous_finsetSum _ fun k _ => hc i j k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => integrableOn_box (hc i j k)]

private lemma integral_s2_sq (hU : ContDiff ℝ ∞ U) (hp : IsOnePeriodic U) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ U x‖ ≤ M) :
    ∫ x in box 3, s2 U x ^ 2 ≤ 729 * M ^ 2 * third U := by
  have hc : ∀ i j, Continuous fun x => ‖D i (D j U) x‖ ^ 4 := fun i j =>
    (D_contDiff (D_contDiff hU j) i).continuous.norm.pow 4
  have hs := s2_continuous hU
  have hc0 : Continuous fun x => ∑ i, ∑ j, ‖D i (D j U) x‖ ^ 4 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hc i j
  have hcc : Continuous fun x => 9 * ∑ i, ∑ j, ‖D i (D j U) x‖ ^ 4 := continuous_const.mul hc0
  calc ∫ x in box 3, s2 U x ^ 2 ≤ ∫ x in box 3, 9 * ∑ i, ∑ j, ‖D i (D j U) x‖ ^ 4 := by
        refine integral_mono (integrableOn_box (by fun_prop)) (integrableOn_box hcc) fun x => ?_
        have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3 × Fin 3)))
          (f := fun a => ‖D a.1 (D a.2 U) x‖ ^ 2)
        simp only [Fintype.sum_prod_type, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← pow_mul] at h1
        norm_num at h1
        exact h1
    _ = 9 * ∑ i, ∑ j, ∫ x in box 3, ‖D i (D j U) x‖ ^ 4 := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => integrableOn_box
          (continuous_finsetSum _ fun j _ => hc i j)]
        congr 1
        exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => integrableOn_box (hc i j)
    _ ≤ 9 * ∑ _i : Fin 3, ∑ _j : Fin 3, 9 * M ^ 2 * third U := by
        gcongr with i _ j _
        exact (fourth_power (D_contDiff hU j) (D_periodic hp j) (fun x => norm_D_le U x (hM x) j) i).trans
          (mul_le_mul_of_nonneg_left (le_third U i i j) (by positivity))
    _ = _ := by simp; ring

/-- What is left of `∂ᵢ∂ⱼ∂ₖ((U · ∇)U)` next to `(U · ∇)∂ᵢ∂ⱼ∂ₖU`. -/
private noncomputable def rest (U : Space 3 → Space 3) (i j k : Fin 3) (x : Space 3) : Space 3 :=
  adv (D i U) (D j (D k U)) x + adv (D j U) (D i (D k U)) x + adv (D k U) (D i (D j U)) x +
    (adv (D i (D j U)) (D k U) x + adv (D i (D k U)) (D j U) x + adv (D j (D k U)) (D i U) x) +
    adv (D i (D j (D k U))) U x

private lemma D3_adv (hU : ContDiff ℝ ∞ U) (i j k : Fin 3) :
    D i (D j (D k (adv U U))) = fun x => adv U (D i (D j (D k U))) x + rest U i j k x := by
  have h1 := fun i => D_contDiff hU i
  have h2 := fun i j => D_contDiff (h1 j) i
  have h3 := fun i j k => D_contDiff (h2 j k) i
  have a : ∀ {a g : Space 3 → Space 3}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun x => adv a g x :=
    fun ha hg => adv_contDiff ha hg
  rw [D_adv hU hU, D_add (a hU (h1 k)) (a (h1 k) hU), D_adv hU (h1 k), D_adv (h1 k) hU,
    D_add ((a hU (h2 j k)).add (a (h1 j) (h1 k))) ((a (h1 k) (h1 j)).add (a (h2 j k) hU)),
    D_add (a hU (h2 j k)) (a (h1 j) (h1 k)), D_add (a (h1 k) (h1 j)) (a (h2 j k) hU), D_adv hU (h2 j k),
    D_adv (h1 j) (h1 k), D_adv (h1 k) (h1 j), D_adv (h2 j k) hU]
  funext x
  simp only [rest]
  abel

private lemma rest_le {M : ℝ} {x : Space 3} (hM : ‖fderiv ℝ U x‖ ≤ M) (i j k : Fin 3) :
    ‖rest U i j k x‖ ≤ 10 * M * √(s3 U x) + 9 * s2 U x := by
  have hP := Real.sq_sqrt (s2_nonneg U x)
  have t1 : ∀ a b c, ‖adv (D a U) (D b (D c U)) x‖ ≤ 3 * (M * √(s3 U x)) := fun a b c => by
    refine (norm_fderiv_apply_le _ x _ fun l => le_s3 U x l b c).trans ?_
    push_cast
    have := norm_D_le U x hM a
    gcongr
  have t2 : ∀ a b c, ‖adv (D a (D b U)) (D c U) x‖ ≤ 3 * s2 U x := fun a b c => by
    refine (norm_fderiv_apply_le _ x _ fun l => le_s2 U x l c).trans ?_
    push_cast
    have h := mul_le_mul_of_nonneg_right (le_s2 U x a b) (Real.sqrt_nonneg (s2 U x))
    rw [← sq, hP] at h
    linarith
  have t3 : ‖adv (D i (D j (D k U))) U x‖ ≤ M * √(s3 U x) :=
    ((fderiv ℝ U x).le_of_opNorm_le hM _).trans
      (mul_le_mul_of_nonneg_left (le_s3 U x i j k) ((norm_nonneg _).trans hM))
  unfold rest
  have n3 : ∀ a b c : Space 3, ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := fun a b c => norm_add₃_le
  refine (n3 _ _ _).trans ?_
  have e1 := n3 (adv (D i U) (D j (D k U)) x) (adv (D j U) (D i (D k U)) x) (adv (D k U) (D i (D j U)) x)
  have e2 := n3 (adv (D i (D j U)) (D k U) x) (adv (D i (D k U)) (D j U) x) (adv (D j (D k U)) (D i U) x)
  linarith [t1 i j k, t1 j i k, t1 k i j, t2 i j k, t2 i k j, t2 j k i]

private lemma D_force {V B : Space 3 → Space 3} {r : Space 3 → ℝ} (nu : ℝ) (hV : ContDiff ℝ ∞ V) (hr : ContDiff ℝ ∞ r)
    (hB : ContDiff ℝ ∞ B) (i : Fin 3) : D i (fun x => nu • Δ V x - gradient r x - B x) =
      fun x => nu • Δ (D i V) x - gradient (D i r) x - D i B x := by
  have hL := laplacian_contDiff hV
  rw [D_sub ((hL.const_smul nu).sub (gradient_contDiff hr)) hB, D_sub (hL.const_smul nu) (gradient_contDiff hr),
    D_smul hL, D_laplacian hV, D_gradient hr]

/-- The growth of one third derivative at one time. -/
private lemma one_growth {nu M : ℝ} (hnu : 0 ≤ nu) (hM0 : 0 < M) (hU : InitialVelocityConditionPeriodic U)
    (hq : ContDiff ℝ ∞ q) (hqp : IsOnePeriodic q) (hM : ∀ x, ‖fderiv ℝ U x‖ ≤ M) (i j k : Fin 3) :
    ∫ x in box 3, 2 * inner ℝ (D i (D j (D k fun x => nu • Δ U x - gradient q x - adv U U x)) x)
      (D i (D j (D k U)) x) ≤ 6590 * (M * third U) := by
  have hs := hU.smooth
  have hA := adv_contDiff hs hs
  have h1 := D_contDiff hs k
  have h2 := D_contDiff h1 j
  have q1 := D_contDiff hq k
  have q2 := D_contDiff q1 j
  set d := D i (D j (D k U)) with hd
  set r := D i (D j (D k q)) with hr
  have sd : ContDiff ℝ ∞ d := D_contDiff h2 i
  have sr : ContDiff ℝ ∞ r := D_contDiff q2 i
  have pd : IsOnePeriodic d := D_periodic (D_periodic (D_periodic hU.isOnePeriodic k) j) i
  have pr : IsOnePeriodic r := D_periodic (D_periodic (D_periodic hqp k) j) i
  have divd : ∀ x, divergence d x = 0 :=
    divergence_D h2 (divergence_D h1 (divergence_D hs hU.div_free k) j) i
  have e : D i (D j (D k fun x => nu • Δ U x - gradient q x - adv U U x)) =
      fun x => nu • Δ d x - gradient r x - (adv U d x + rest U i j k x) := by
    rw [D_force nu hs hq hA, D_force nu h1 q1 (D_contDiff hA k), D_force nu h2 q2 (D_contDiff (D_contDiff hA k) j),
      D3_adv hs]
  have iL := integral_box_viscous (sd.of_le (by simp)) pd
  have iP := integral_box_pressure (sr.of_le (by simp)) (sd.of_le (by simp)) pr pd divd
  have iT : ∫ x in box 3, inner ℝ (adv U d x) (d x) = 0 :=
    integral_box_transport (hs.of_le (by simp)) (sd.of_le (by simp)) hU.isOnePeriodic pd hU.div_free
  have cd := sd.continuous
  have cL := (laplacian_contDiff sd).continuous
  have cP := (gradient_contDiff sr).continuous
  have cA := (adv_contDiff hs sd).continuous
  have c2 := s2_continuous hs
  have c3 := s3_continuous hs
  have hpt : ∀ x, 2 * inner ℝ (nu • Δ d x - gradient r x - (adv U d x + rest U i j k x)) (d x) ≤
      2 * nu * inner ℝ (Δ d x) (d x) - 2 * inner ℝ (gradient r x) (d x) - 2 * inner ℝ (adv U d x) (d x) +
        (29 * M * s3 U x + 9 / M * s2 U x ^ 2) := fun x => by
    rw [inner_sub_left, inner_sub_left, inner_add_left, real_inner_smul_left]
    have b1 : -inner ℝ (rest U i j k x) (d x) ≤ (10 * M * √(s3 U x) + 9 * s2 U x) * √(s3 U x) :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (rest_le (hM x) i j k) (le_s3 U x i j k) (norm_nonneg _)
          (by have := s2_nonneg U x; positivity)))
    have b2 := Real.sq_sqrt (s3_nonneg U x)
    have b3 : 18 * s2 U x * √(s3 U x) ≤ 9 * M * √(s3 U x) ^ 2 + 9 / M * s2 U x ^ 2 := by
      have : 9 * M * √(s3 U x) ^ 2 + 9 / M * s2 U x ^ 2 - 18 * s2 U x * √(s3 U x) =
          9 / M * (M * √(s3 U x) - s2 U x) ^ 2 := by field_simp; ring
      have h0 : 0 ≤ 9 / M * (M * √(s3 U x) - s2 U x) ^ 2 := by positivity
      linarith
    have b4 : 10 * M * √(s3 U x) * √(s3 U x) = 10 * M * s3 U x := by rw [mul_assoc, ← sq, b2]
    rw [b2] at b3
    linarith
  have hM2 := integral_s2_sq hs hU.isOnePeriodic hM
  have hY := third_nonneg U
  have ii : ∀ {f : Space 3 → ℝ}, Continuous f → IntegrableOn f (box 3) := fun h => integrableOn_box h
  have k1 : Continuous fun x => 2 * nu * inner ℝ (Δ d x) (d x) := by fun_prop
  have k2 : Continuous fun x => 2 * inner ℝ (gradient r x) (d x) := by fun_prop
  have k3 : Continuous fun x => 2 * inner ℝ (adv U d x) (d x) := by fun_prop
  have k4 : Continuous fun x => 29 * M * s3 U x := by fun_prop
  have k5 : Continuous fun x => 9 / M * s2 U x ^ 2 := by fun_prop
  have k12 : Continuous fun x => 2 * nu * inner ℝ (Δ d x) (d x) - 2 * inner ℝ (gradient r x) (d x) := k1.sub k2
  have k13 : Continuous fun x => 2 * nu * inner ℝ (Δ d x) (d x) - 2 * inner ℝ (gradient r x) (d x) -
    2 * inner ℝ (adv U d x) (d x) := k12.sub k3
  have k45 : Continuous fun x => 29 * M * s3 U x + 9 / M * s2 U x ^ 2 := k4.add k5
  have hrest : Continuous (rest U i j k) := by
    have a : ∀ {a g : Space 3 → Space 3}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ g → Continuous fun x => adv a g x :=
      fun ha hg => (adv_contDiff ha hg).continuous
    have g1 := fun i => D_contDiff hs i
    have g2 := fun i j => D_contDiff (g1 j) i
    unfold rest
    exact ((((a (g1 i) (g2 j k)).add (a (g1 j) (g2 i k))).add (a (g1 k) (g2 i j))).add
      (((a (g2 i j) (g1 k)).add (a (g2 i k) (g1 j))).add (a (g2 j k) (g1 i)))).add (a sd hs)
  rw [e]
  calc _ ≤ ∫ x in box 3, (2 * nu * inner ℝ (Δ d x) (d x) - 2 * inner ℝ (gradient r x) (d x) -
          2 * inner ℝ (adv U d x) (d x) + (29 * M * s3 U x + 9 / M * s2 U x ^ 2)) :=
        integral_mono (ii (by fun_prop)) (ii (k13.add k45)) hpt
    _ = 2 * nu * (∫ x in box 3, inner ℝ (Δ d x) (d x)) + (29 * M * third U + 9 / M * ∫ x in box 3, s2 U x ^ 2) := by
        rw [integral_add (ii k13) (ii k45), integral_sub (ii k12) (ii k3),
          integral_sub (ii k1) (ii k2), integral_add (ii k4) (ii k5), integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul, integral_const_mul, iP, iT, integral_s3 hs]
        ring
    _ ≤ 0 + (29 * M * third U + 9 / M * (729 * M ^ 2 * third U)) := by
        gcongr
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) iL
    _ = _ := by field_simp; ring

end Space

/-! ### In time -/

section Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A space derivative of a function that is smooth in space and time together is so too. -/
lemma D_joint {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {f : Space 3 → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => f z.1 z.2) (univ ×ˢ J)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => D i (f · z.2) z.1) (univ ×ˢ J) := by
  have h := (hf.fderivWithin (m := ∞) (uniqueDiffOn_univ.prod hJ) (by simp)).clm_apply
    (contDiffOn_const (c := ((EuclideanSpace.single i 1, 0) : Space 3 × ℝ)))
  refine h.congr fun z hz => ?_
  have h1 : HasFDerivWithinAt (fun y : Space 3 => ((y, z.2) : Space 3 × ℝ)) (.inl ℝ (Space 3) ℝ) univ z.1 :=
    (hasFDerivAt_prodMk_left z.1 z.2).hasFDerivWithinAt
  have h2 := (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt.comp (t := univ ×ˢ J) z.1 h1 fun y _ =>
    ⟨mem_univ _, hz.2⟩
  exact congrArg (fun A => A (EuclideanSpace.single i 1)) (hasFDerivWithinAt_univ.1 h2).fderiv

/-- Time and space derivatives commute. -/
private lemma deriv_D {S t : ℝ} (ht : t ∈ Ioo 0 S) {f : Space 3 → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => f z.1 z.2) (univ ×ˢ Icc 0 S)) (i : Fin 3) :
    (fun x => deriv (fun s => D i (f · s) x) t) = D i fun x => deriv (f x ·) t := by
  let Φ : Space 3 × ℝ → E := fun z => f z.1 z.2
  have hΩ : IsOpen (univ ×ˢ Ioo 0 S : Set (Space 3 × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hΦ : ∀ z ∈ (univ ×ˢ Ioo 0 S : Set (Space 3 × ℝ)), ContDiffAt ℝ ∞ Φ z := fun z hz =>
    (hf.mono (prod_mono_right Ioo_subset_Icc_self)).contDiffAt (hΩ.mem_nhds hz)
  have hd : ∀ z ∈ (univ ×ˢ Ioo 0 S : Set (Space 3 × ℝ)), HasFDerivAt Φ (fderiv ℝ Φ z) z := fun z hz =>
    ((hΦ z hz).differentiableAt (by simp)).hasFDerivAt
  funext x
  have hz : ((x, t) : Space 3 × ℝ) ∈ (univ ×ˢ Ioo 0 S : Set (Space 3 × ℝ)) := ⟨mem_univ _, ht⟩
  have h2 : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (x, t)) (x, t) :=
    (((hΦ _ hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => ((x, s) : Space 3 × ℝ)) (0, 1) t :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hslice : HasFDerivAt (fun y : Space 3 => ((y, t) : Space 3 × ℝ)) (.inl ℝ (Space 3) ℝ) x :=
    hasFDerivAt_prodMk_left x t
  -- left: first space, then time
  have l1 : (fun s => D i (f · s) x) =ᶠ[𝓝 t] fun s => fderiv ℝ Φ (x, s) (EuclideanSpace.single i 1, 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have h3 := (hd (x, s) ⟨mem_univ _, hs⟩).comp x (hasFDerivAt_prodMk_left x s)
    exact congrArg (fun A => A (EuclideanSpace.single i 1)) h3.fderiv
  have l2 : HasDerivAt (fun s => fderiv ℝ Φ (x, s) (EuclideanSpace.single i 1, 0))
      (fderiv ℝ (fderiv ℝ Φ) (x, t) (0, 1) (EuclideanSpace.single i 1, 0)) t := by
    have h3 := (h2.comp_hasDerivAt t hline).clm_apply (hasDerivAt_const t
       ((EuclideanSpace.single i 1, 0) : Space 3 × ℝ))
    simpa using h3
  -- right: first time, then space
  have r1 : (fun y => deriv (f y ·) t) = fun y => fderiv ℝ Φ (y, t) (0, 1) := funext fun y =>
    ((hd (y, t) ⟨mem_univ _, ht⟩).comp_hasDerivAt t
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _) :
        HasDerivAt (fun s : ℝ => ((y, s) : Space 3 × ℝ)) (0, 1) t)).deriv
  have r2 := ((h2.comp x hslice).clm_apply (hasFDerivAt_const ((0, 1) : Space 3 × ℝ) x)).fderiv
  rw [l1.deriv_eq, l2.deriv, r1]
  refine Eq.trans ?_ (congrArg (fun A => A (EuclideanSpace.single i 1)) r2).symm
  refine (((hΦ _ hz).isSymmSndFDerivAt (by simp)).eq _ _).trans ?_
  simp

/-- **K2.** The growth of the third derivatives: at most the maximum of the gradient times their size, for every
viscosity `nu ≥ 0` with one constant. -/
theorem third_growth : ∃ C : ℝ, 0 < C ∧ ∀ (nu S : ℝ) (v : Space 3 → ℝ → Space 3) (p : Space 3 → ℝ → ℝ), 0 ≤ nu →
    0 < S → NSOn nu (Icc 0 S) v p → ContinuousOn (fun t => third (v · t)) (Icc 0 S) ∧
      ∀ t ∈ Ioo 0 S, ∃ d, HasDerivAt (fun t => third (v · t)) d t ∧
        ∀ M : ℝ, 0 < M → (∀ x, ‖fderiv ℝ (v · t) x‖ ≤ M) → d ≤ C * (M * third (v · t)) := by
  refine ⟨27 * 6590, by norm_num, fun nu S v p hnu hS hv => ?_⟩
  have hJ : UniqueDiffOn ℝ (Icc 0 S) := uniqueDiffOn_Icc hS
  have sv : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => v z.1 z.2) (univ ×ˢ Icc 0 S) := fun z hz => (hv z.2 hz.2).vel z.1
  have s1 := fun k => D_joint hJ sv k
  have s2 := fun j k => D_joint hJ (f := fun x s => D k (v · s) x) (s1 k) j
  have s3 := fun i j k => D_joint hJ (f := fun x s => D j (D k (v · s)) x) (s2 j k) i
  have hder := fun i j k t ht => hasDerivWithinAt_energy_Icc (t := t) hS
    (d := fun x s => D i (D j (D k (v · s))) x) (s3 i j k) ht
  have hsum : ∀ t ∈ Icc 0 S, HasDerivWithinAt (fun t => third (v · t)) (∑ i, ∑ j, ∑ k, ∫ x in box 3,
      2 * inner ℝ (derivWithin (fun s => D i (D j (D k (v · s))) x) (Icc 0 S) t) (D i (D j (D k (v · t))) x))
      (Icc 0 S) t := fun t ht =>
    HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ => HasDerivWithinAt.fun_sum fun k _ =>
      hder i j k t ht
  refine ⟨fun t ht => (hsum t ht).continuousWithinAt, fun t ht => ⟨_, (hsum t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2), fun M hM0 hM => ?_⟩⟩
  have hts := Ioo_subset_Icc_self ht
  have hn := Icc_mem_nhds ht.1 ht.2
  have H := hv t hts
  have slice : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Space 3 → ℝ → F},
      (∀ x, ContDiffWithinAt ℝ ∞ (fun z : Space 3 × ℝ => u z.1 z.2) (univ ×ˢ Icc 0 S) (x, t)) → ContDiff ℝ ∞ (u · t) :=
    fun {F} _ _ {u} hu => contDiffOn_univ.1 fun x _ => ContDiffWithinAt.comp (t := univ ×ˢ Icc 0 S)
      (g := fun z : Space 3 × ℝ => u z.1 z.2) (f := fun y : Space 3 => (y, t)) x (hu x)
      (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, hts⟩
  have hU : InitialVelocityConditionPeriodic (v · t) := ⟨⟨H.div_free, slice H.vel⟩, H.per_v⟩
  -- the equation, differentiated three times
  have h0 : (fun x => deriv (v x ·) t) = fun x => nu • Δ (v · t) x - gradient (p · t) x - adv (v · t) (v · t) x :=
    funext fun x => by
      rw [← derivWithin_of_mem_nhds hn]
      exact eq_sub_of_add_eq (H.eqn x)
  have h3 : ∀ i j k x, derivWithin (fun s => D i (D j (D k (v · s))) x) (Icc 0 S) t =
      D i (D j (D k fun x => nu • Δ (v · t) x - gradient (p · t) x - adv (v · t) (v · t) x)) x := fun i j k x => by
    rw [derivWithin_of_mem_nhds hn, ← h0, ← deriv_D ht sv k, ← deriv_D ht (f := fun x s => D k (v · s) x) (s1 k) j,
      ← deriv_D ht (f := fun x s => D j (D k (v · s)) x) (s2 j k) i]
  simp only [h3]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
    one_growth hnu hM0 hU (slice H.pre) H.per_p hM i j k).trans_eq ?_
  simp
  ring

end Time

end LeanBoard.BKM
