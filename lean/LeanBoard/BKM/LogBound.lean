import LeanBoard.BKM.Gauss
import LeanBoard.BKM.Holder

/-!
# `K1`: the maximum of the spin bounds the gradient, up to a logarithm

`Δvₐ` is a sum of first derivatives of the spin. The Gaussian mean of `f = ∂ⱼvₐ` at the scale `r` is `f` at `r = 0`.
Near 0 `f` is Hölder continuous; in between, two integrations by parts give `|F'(r)| ≤ 6 max|ω| / r`; at `r = 6` the mean is
at most half of `max|∇v|`. No singular integral is needed. Plan: `plan/bkm.md`.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes
open scoped ContDiff

namespace LeanBoard.BKM

/-- The constant `∫ (1 + |z|²) dγ`. -/
private noncomputable def quad : ℝ := ∫ z : Space 3, (1 + ‖z‖ ^ 2) ∂(gauss 3)

private lemma quad_nonneg : 0 ≤ quad := integral_nonneg fun z => by positivity

/-- The mean at a small scale is close to the value, for a Hölder continuous function. -/
private lemma mean_near {f : Space 3 → ℝ} (hf : Continuous f) {A Q : ℝ} (hA : ∀ y, |f y| ≤ A) (hQ : 0 ≤ Q)
    (x : Space 3) (h : ∀ h : Space 3, |f (x + h) - f x| ≤ Q * √√‖h‖) {δ : ℝ} (hδ : 0 < δ) :
    |mean f x δ - f x| ≤ quad * (Q * √√δ) := by
  have hA0 := (abs_nonneg _).trans (hA 0)
  have i1 : Integrable (fun z => f (x + δ • z)) (gauss 3) := gauss_int (by fun_prop) (A := A) fun z =>
    (hA _).trans (by nlinarith [sq_nonneg ‖z‖])
  have e : mean f x δ - f x = ∫ z, (f (x + δ • z) - f x) ∂(gauss 3) := by
    rw [integral_sub i1 (integrable_const _), mean]
    simp
  have hroot : ∀ s : ℝ, 0 ≤ s → √√s ≤ 1 + s ^ 2 := fun s hs => by
    refine Real.sqrt_le_iff.2 ⟨by positivity, Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
    have h1 : s ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg (s - 1)]
    have h2 : 1 ≤ 1 + s ^ 2 := by nlinarith
    calc s ≤ (1 + s ^ 2) ^ 1 := by linarith
      _ ≤ (1 + s ^ 2) ^ 4 := pow_le_pow_right₀ h2 (by norm_num)
      _ = _ := by ring
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (gauss_quad.const_mul (Q * √√δ)) (.of_forall fun z => ?_)).trans_eq ?_
  · refine (h _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ, Real.sqrt_mul hδ.le, Real.sqrt_mul (Real.sqrt_nonneg _),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hroot _ (norm_nonneg z)) (by positivity)
  · rw [integral_const_mul, quad, mul_comm]

/-- One step: a bound `B` of `∇ψ` gives a new one, `B / 2` plus the logarithm. -/
private lemma gradient_step {ψ : Space 3 → ℝ} {w : Fin 3 → Space 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hw : ∀ l, ContDiff ℝ ∞ (w l)) (hp : IsOnePeriodic ψ) (hwp : ∀ l, IsOnePeriodic (w l))
    (hl : ∀ x, ∑ i, D i (D i ψ) x = ∑ l, D l (w l) x) {W Q δ B : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hW : ∀ l x, |w l x| ≤ W) (hQ : 0 ≤ Q) (j : Fin 3)
    (hH : ∀ x h : Space 3, |D j ψ (x + h) - D j ψ x| ≤ Q * √√‖h‖) (hB : ∀ j x, |D j ψ x| ≤ B) (x : Space 3) :
    |D j ψ x| ≤ B / 2 + quad * (Q * √√δ) + 6 * W * Real.log (6 / δ) := by
  have hW0 := (abs_nonneg _).trans (hW 0 0)
  have hB0 := (abs_nonneg _).trans (hB 0 0)
  have hf := D_contDiff hψ j
  have hfp := D_periodic hp j
  have b1 := fun i => exists_bound (D_contDiff hf i).continuous (D_periodic hfp i)
  have b2 := fun i => exists_bound (D_contDiff (D_contDiff hf i) i).continuous (D_periodic (D_periodic hfp i) i)
  have b3 := fun l => exists_bound (D_contDiff (hw l) l).continuous (D_periodic (hwp l) l)
  have b4 := fun l => exists_bound (D_contDiff (D_contDiff (hw l) l) j).continuous
    (D_periodic (D_periodic (hwp l) l) j)
  choose a1 h10 h1 using b1
  choose a2 h20 h2 using b2
  choose a3 h30 h3 using b3
  choose a4 h40 h4 using b4
  have le_sum : ∀ {a : Fin 3 → ℝ}, (∀ i, 0 ≤ a i) → ∀ i, a i ≤ ∑ i, a i := fun h0 i =>
    Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i)
  have s1 : 0 ≤ ∑ i, a1 i := Finset.sum_nonneg fun i _ => h10 i
  have s2 : 0 ≤ ∑ i, a2 i := Finset.sum_nonneg fun i _ => h20 i
  have s3 : 0 ≤ ∑ i, a3 i := Finset.sum_nonneg fun i _ => h30 i
  have s4 : 0 ≤ ∑ i, a4 i := Finset.sum_nonneg fun i _ => h40 i
  set A := B + ∑ i, a1 i + ∑ i, a2 i + ∑ i, a3 i + ∑ i, a4 i with hAdef
  have q0 : ∀ y, |D j ψ y| ≤ A := fun y => (hB j y).trans (by linarith)
  have q1 : ∀ i y, |D i (D j ψ) y| ≤ A := fun i y => (h1 i y).trans (by linarith [le_sum h10 i])
  have q2 : ∀ i y, |D i (D i (D j ψ)) y| ≤ A := fun i y => (h2 i y).trans (by linarith [le_sum h20 i])
  have q3 : ∀ l y, |D l (w l) y| ≤ A := fun l y => (h3 l y).trans (by linarith [le_sum h30 l])
  have q4 : ∀ l y, |D j (D l (w l)) y| ≤ A := fun l y => (h4 l y).trans (by linarith [le_sum h40 l])
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (q0 0)
  let F := mean (D j ψ) x
  let F' : ℝ → ℝ := fun r => ∑ l, ∫ z : Space 3, z j * D l (w l) (x + r • z) ∂(gauss 3)
  have hint : ∀ {g : Space 3 → ℝ}, Continuous g → (∀ y, |g y| ≤ A) → ∀ r : ℝ,
      Integrable (fun z => g (x + r • z)) (gauss 3) := fun {g} hg hb r =>
    gauss_int (by fun_prop) (A := A) fun z => (hb _).trans (by nlinarith [sq_nonneg ‖z‖])
  -- the change with the scale, once integrated by parts
  have hder : ∀ r, HasDerivAt F (F' r) r := fun r => by
    refine (mean_hasDerivAt hf q0 q1 x r).congr_deriv ?_
    have e1 : ∀ i, ∫ z : Space 3, z i * D i (D j ψ) (x + r • z) ∂(gauss 3) = r * mean (D i (D i (D j ψ))) x r :=
      fun i => mean_D (D_contDiff hf i) i (q1 i) (q2 i) x r
    have e2 : ∀ l, ∫ z : Space 3, z j * D l (w l) (x + r • z) ∂(gauss 3) = r * mean (D j (D l (w l))) x r :=
      fun l => mean_D (D_contDiff (hw l) l) j (q3 l) (q4 l) x r
    simp only [F', e1, e2, ← Finset.mul_sum]
    congr 1
    simp only [mean]
    rw [← integral_finsetSum _ fun i _ => hint (D_contDiff (D_contDiff hf i) i).continuous (q2 i) r,
      ← integral_finsetSum _ fun l _ => hint (D_contDiff (D_contDiff (hw l) l) j).continuous (q4 l) r]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have e3 : ∀ y, ∑ i, D i (D i (D j ψ)) y = ∑ l, D j (D l (w l)) y := fun y => by
      have h5 : D j (fun y => ∑ i, D i (D i ψ) y) y = D j (fun y => ∑ l, D l (w l) y) y := by rw [funext hl]
      rw [D_sum _ fun i => D_contDiff (D_contDiff hψ i) i, D_sum _ fun l => D_contDiff (hw l) l] at h5
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h5
      rw [D_comm hψ i j, D_comm (D_contDiff hψ i) i j]
    exact e3 _
  -- in between
  have hF' : ∀ r, 0 < r → |F' r| ≤ 6 * W * r⁻¹ := fun r hr => by
    have h5 : ∀ l, |∫ z : Space 3, z j * D l (w l) (x + r • z) ∂(gauss 3)| ≤ 2 * W * r⁻¹ := fun l => by
      have h := abs_coord_mean_D_le (hw l) (hW l) j l (q3 l) x r
      rw [abs_mul, abs_of_pos hr] at h
      rw [← div_eq_mul_inv, le_div_iff₀ hr]
      linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => h5 l).trans_eq ?_)
    simp
    ring
  have h2 : |F 6 - F δ| ≤ 6 * W * Real.log (6 / δ) := by
    have hanti : ∀ s : ℝ, |s| ≤ 1 → s * (F 6 - F δ) ≤ 6 * W * Real.log (6 / δ) := fun s hs => by
      have ha : AntitoneOn (fun r => s * F r - 6 * W * Real.log r) (Icc δ 6) := by
        have hd : ∀ r ∈ Icc δ 6, HasDerivAt (fun r => s * F r - 6 * W * Real.log r) (s * F' r - 6 * W * r⁻¹) r :=
          fun r hr => ((hder r).const_mul s).sub ((Real.hasDerivAt_log (hδ.trans_le hr.1).ne').const_mul _)
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc δ 6)
          (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
          (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt) fun r hr => ?_
        have hr0 := hδ.trans_le (interior_subset hr).1
        have h3 : s * F' r ≤ 6 * W * r⁻¹ := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact (mul_le_mul hs (hF' r hr0) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        linarith
      have h4 := ha (left_mem_Icc.2 (by linarith : δ ≤ 6)) (right_mem_Icc.2 (by linarith)) (by linarith)
      simp only at h4
      rw [Real.log_div (by norm_num) hδ.ne']
      linarith
    exact abs_le.2 ⟨by have := hanti (-1) (by simp); linarith, by have := hanti 1 (by simp); linarith⟩
  -- far away
  have h3 : |F 6| ≤ B / 2 := by
    have hg : ContDiff ℝ ∞ fun y => ψ y - ψ x := hψ.sub contDiff_const
    have e : D j (fun y => ψ y - ψ x) = D j ψ := funext fun y => by simp only [D, fderiv_sub_const]
    have hosc : ∀ y, |ψ y - ψ x| ≤ 3 * B := fun y => by simpa using osc_le hψ hp hB0 hB x y
    have h := mean_D (A := 3 * B) hg j hosc (fun y => by rw [e]; exact (hB j y).trans (by linarith)) x 6
    have h5 := abs_coord_mean_le hosc j x 6
    rw [h, e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at h5
    change |mean (D j ψ) x 6| ≤ _
    linarith
  have h1 := mean_near hf.continuous q0 hQ x (hH x) hδ
  change |F δ - _| ≤ _ at h1
  have t1 := abs_le.1 h1
  have t2 := abs_le.1 h2
  have t3 := abs_le.1 h3
  exact abs_le.2 ⟨by linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2], by linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]⟩

/-! ### The components of a flow and its spin -/

section Flow

variable {u : Space 3 → Space 3}

private lemma comp_smooth (hu : ContDiff ℝ ∞ u) (a : Fin 3) : ContDiff ℝ ∞ fun y => u y a :=
  (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp hu

private lemma comp_per (hu : IsOnePeriodic u) (a : Fin 3) : IsOnePeriodic fun y => u y a :=
  fun x i => congrArg (fun w : Space 3 => w a) (hu x i)

/-- The spin, component by component. -/
theorem curl_apply (hu : ContDiff ℝ ∞ u) (x : Space 3) :
    curl u x 0 = D 1 (fun y => u y 2) x - D 2 (fun y => u y 1) x ∧
    curl u x 1 = D 2 (fun y => u y 0) x - D 0 (fun y => u y 2) x ∧
    curl u x 2 = D 0 (fun y => u y 1) x - D 1 (fun y => u y 0) x := by
  simp only [D_apply hu]
  exact ⟨rfl, rfl, rfl⟩

private lemma curl_smooth (hu : ContDiff ℝ ∞ u) (a : Fin 3) : ContDiff ℝ ∞ fun x => curl u x a := by
  have h := fun i a => D_contDiff (comp_smooth hu a) i
  fin_cases a
  · exact (funext fun x => (curl_apply hu x).1 : (fun x => curl u x 0) = _) ▸ (h 1 2).sub (h 2 1)
  · exact (funext fun x => (curl_apply hu x).2.1 : (fun x => curl u x 1) = _) ▸ (h 2 0).sub (h 0 2)
  · exact (funext fun x => (curl_apply hu x).2.2 : (fun x => curl u x 2) = _) ▸ (h 0 1).sub (h 1 0)

private lemma curl_per (hu : IsOnePeriodic u) (a : Fin 3) : IsOnePeriodic fun x => curl u x a := fun x i => by
  simp only [curl, hu.fderiv x i]

/-- `-Δu` is the curl of the spin, for a flow without divergence. -/
private lemma laplace_comp (hu : InitialVelocityConditionPeriodic u) (a : Fin 3) :
    ∃ w : Fin 3 → Space 3 → ℝ, (∀ l, ContDiff ℝ ∞ (w l)) ∧ (∀ l, IsOnePeriodic (w l)) ∧
      (∀ l x, |w l x| ≤ ‖curl u x‖) ∧ ∀ x, ∑ i, D i (D i fun y => u y a) x = ∑ l, D l (w l) x := by
  have hs := hu.smooth
  have h := comp_smooth hs
  have hD := fun i a => D_contDiff (h a) i
  have c := curl_smooth hs
  have cp := curl_per hu.isOnePeriodic
  have cn : ∀ a x, |curl u x a| ≤ ‖curl u x‖ := fun a x => PiLp.norm_apply_le _ a
  have z0 : ContDiff ℝ ∞ fun _ : Space 3 => (0 : ℝ) := contDiff_const
  have zp : IsOnePeriodic fun _ : Space 3 => (0 : ℝ) := fun _ _ => rfl
  have e0 : (fun x => curl u x 0) = _ := funext fun x => (curl_apply hs x).1
  have e1 : (fun x => curl u x 1) = _ := funext fun x => (curl_apply hs x).2.1
  have e2 : (fun x => curl u x 2) = _ := funext fun x => (curl_apply hs x).2.2
  have D0 : ∀ i x, D i (fun _ : Space 3 => (0 : ℝ)) x = 0 := fun i x => by simp [D]
  -- the divergence, differentiated
  have hdiv : ∀ i x, D i (D 0 fun y => u y 0) x + D i (D 1 fun y => u y 1) x + D i (D 2 fun y => u y 2) x = 0 :=
    fun i x => by
      have h1 : (fun x => D 0 (fun y => u y 0) x + D 1 (fun y => u y 1) x + D 2 (fun y => u y 2) x) = fun _ => 0 :=
        funext fun x => by
          have := hu.div_free x
          rw [divergence_eq, Fin.sum_univ_three] at this
          simpa only [D_apply hs] using this
      have h2 : D i (fun x => D 0 (fun y => u y 0) x + D 1 (fun y => u y 1) x + D 2 (fun y => u y 2) x) x = 0 := by
        rw [h1, D0]
      rwa [D_add ((hD 0 0).add (hD 1 1)) (hD 2 2), D_add (hD 0 0) (hD 1 1)] at h2
  have k : ∀ i j a x, D i (D j fun y => u y a) x = D j (D i fun y => u y a) x := fun i j a x =>
    congrFun (D_comm (h a) i j) x
  fin_cases a
  · refine ⟨![fun _ => 0, fun x => -curl u x 2, fun x => curl u x 1], fun l => ?_, fun l => ?_, fun l x => ?_,
      fun x => ?_⟩
    · fin_cases l
      exacts [z0, (c 2).neg, c 1]
    · fin_cases l
      exacts [zp, fun x i => congrArg Neg.neg (cp 2 x i), cp 1]
    · fin_cases l
      exacts [by simp, by simpa using cn 2 x, cn 1 x]
    · simp only [Fin.sum_univ_three]
      change D 0 (D 0 fun y => u y 0) x + D 1 (D 1 fun y => u y 0) x + D 2 (D 2 fun y => u y 0) x =
        D 0 (fun _ => 0) x + D 1 (fun x => -curl u x 2) x + D 2 (fun x => curl u x 1) x
      rw [D0, D_neg, e1, e2, D_sub (hD 0 1) (hD 1 0), D_sub (hD 2 0) (hD 0 2)]
      linarith [hdiv 0 x, k 0 1 1 x, k 0 2 2 x]
  · refine ⟨![fun x => curl u x 2, fun _ => 0, fun x => -curl u x 0], fun l => ?_, fun l => ?_, fun l x => ?_,
      fun x => ?_⟩
    · fin_cases l
      exacts [c 2, z0, (c 0).neg]
    · fin_cases l
      exacts [cp 2, zp, fun x i => congrArg Neg.neg (cp 0 x i)]
    · fin_cases l
      exacts [cn 2 x, by simp, by simpa using cn 0 x]
    · simp only [Fin.sum_univ_three]
      change D 0 (D 0 fun y => u y 1) x + D 1 (D 1 fun y => u y 1) x + D 2 (D 2 fun y => u y 1) x =
        D 0 (fun x => curl u x 2) x + D 1 (fun _ => 0) x + D 2 (fun x => -curl u x 0) x
      rw [D0, D_neg, e0, e2, D_sub (hD 0 1) (hD 1 0), D_sub (hD 1 2) (hD 2 1)]
      linarith [hdiv 1 x, k 0 1 0 x, k 1 2 2 x]
  · refine ⟨![fun x => -curl u x 1, fun x => curl u x 0, fun _ => 0], fun l => ?_, fun l => ?_, fun l x => ?_,
      fun x => ?_⟩
    · fin_cases l
      exacts [(c 1).neg, c 0, z0]
    · fin_cases l
      exacts [fun x i => congrArg Neg.neg (cp 1 x i), cp 0, zp]
    · fin_cases l
      exacts [by simpa using cn 1 x, cn 0 x, by simp]
    · simp only [Fin.sum_univ_three]
      change D 0 (D 0 fun y => u y 2) x + D 1 (D 1 fun y => u y 2) x + D 2 (D 2 fun y => u y 2) x =
        D 0 (fun x => -curl u x 1) x + D 1 (fun x => curl u x 0) x + D 2 (fun _ => 0) x
      rw [D0, D_neg, e0, e1, D_sub (hD 2 0) (hD 0 2), D_sub (hD 1 2) (hD 2 1)]
      linarith [hdiv 2 x, k 0 2 0 x, k 1 2 1 x]

theorem third_nonneg (u : Space 3 → Space 3) : 0 ≤ third u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun x => by positivity

/-- One third derivative is part of `third`. -/
theorem le_third (u : Space 3 → Space 3) (i j k : Fin 3) : ∫ x in box 3, ‖D i (D j (D k u)) x‖ ^ 2 ≤ third u := by
  have h0 : ∀ i j k : Fin 3, 0 ≤ ∫ x in box 3, ‖D i (D j (D k u)) x‖ ^ 2 := fun i j k =>
    integral_nonneg fun x => by positivity
  refine (Finset.single_le_sum (f := fun k => ∫ x in box 3, ‖D i (D j (D k u)) x‖ ^ 2) (fun k _ => h0 i j k)
    (Finset.mem_univ k)).trans ?_
  refine (Finset.single_le_sum (f := fun j => ∑ k, ∫ x in box 3, ‖D i (D j (D k u)) x‖ ^ 2)
    (fun j _ => Finset.sum_nonneg fun k _ => h0 i j k) (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, ∑ k, ∫ x in box 3, ‖D i (D j (D k u)) x‖ ^ 2)
    (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => h0 i j k) (Finset.mem_univ i)

private lemma laplace_sq_le (hu : ContDiff ℝ ∞ u) (a j : Fin 3) :
    ∫ y in box 3, (∑ l, D l (D l (D j fun y => u y a)) y) ^ 2 ≤ 9 * third u := by
  have hc : ∀ l, Continuous fun y => ‖D l (D l (D j u)) y‖ ^ 2 := fun l =>
    (D_contDiff (D_contDiff (D_contDiff hu j) l) l).continuous.norm.pow 2
  have hca : ∀ l, Continuous (D l (D l (D j fun y => u y a))) := fun l =>
    (D_contDiff (D_contDiff (D_contDiff (comp_smooth hu a) j) l) l).continuous
  have e : ∀ l y, D l (D l (D j fun y => u y a)) y = D l (D l (D j u)) y a := fun l y => by
    rw [funext fun x => D_apply hu j a x, funext fun x => D_apply (D_contDiff hu j) l a x,
      D_apply (D_contDiff (D_contDiff hu j) l)]
  calc ∫ y in box 3, (∑ l, D l (D l (D j fun y => u y a)) y) ^ 2 ≤
        ∫ y in box 3, 3 * ∑ l, ‖D l (D l (D j u)) y‖ ^ 2 := by
        refine integral_mono (integrableOn_box (by fun_prop)) (integrableOn_box (by fun_prop)) fun y => ?_
        have b : ∀ l, D l (D l (D j fun y => u y a)) y ^ 2 ≤ ‖D l (D l (D j u)) y‖ ^ 2 := fun l => by
          rw [e, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le _ a) 2
        simp only [Fin.sum_univ_three]
        have b0 := b 0
        have b1 := b 1
        have b2 := b 2
        generalize D 0 (D 0 (D j fun y => u y a)) y = r0 at *
        generalize D 1 (D 1 (D j fun y => u y a)) y = r1 at *
        generalize D 2 (D 2 (D j fun y => u y a)) y = r2 at *
        nlinarith [sq_nonneg (r0 - r1), sq_nonneg (r0 - r2), sq_nonneg (r1 - r2)]
    _ = 3 * ∑ l, ∫ y in box 3, ‖D l (D l (D j u)) y‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun l _ => integrableOn_box (hc l)]
    _ ≤ 3 * ∑ _l : Fin 3, third u := by
        gcongr
        exact le_third u _ _ _
    _ = _ := by simp; ring

/-- **K1.** The logarithmic estimate in space: the maximum of the spin bounds the first derivatives, up to the logarithm
of the size of the third derivatives. The mean velocity plays no part. -/
theorem gradient_log_bound3 : ∃ C : ℝ, 0 < C ∧ ∀ u : Space 3 → Space 3, InitialVelocityConditionPeriodic u →
    ∀ W : ℝ, (∀ x, ‖curl u x‖ ≤ W) → ∀ x, ‖fderiv ℝ u x‖ ≤ C * ((1 + W) * (1 + Real.log (1 + third u))) := by
  obtain ⟨C, hC, hol⟩ := holder
  have hq := quad_nonneg
  refine ⟨9 * (2 * (quad * (10 * C) + 24)), by positivity, fun u hu W hW x => ?_⟩
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0)
  have hY := third_nonneg u
  set Y := third u with hYdef
  have hL : 0 ≤ Real.log (1 + Y) := Real.log_nonneg (by linarith)
  have hs := comp_smooth hu.smooth
  have hper := comp_per hu.isOnePeriodic
  -- the largest partial derivative
  have hb := fun q : Fin 3 × Fin 3 => exists_bound (D_contDiff (hs q.2) q.1).continuous (D_periodic (hper q.2) q.1)
  choose b hb0 hb using hb
  have hbd : BddAbove (range fun q : (Fin 3 × Fin 3) × Space 3 => |D q.1.1 (fun y => u y q.1.2) q.2|) := by
    refine ⟨∑ q, b q, ?_⟩
    rintro _ ⟨⟨q, y⟩, rfl⟩
    exact (hb q y).trans (Finset.single_le_sum (fun q _ => hb0 q) (Finset.mem_univ q))
  set B := ⨆ q : (Fin 3 × Fin 3) × Space 3, |D q.1.1 (fun y => u y q.1.2) q.2| with hBdef
  have hB : ∀ a j y, |D j (fun y => u y a) y| ≤ B := fun a j y => le_ciSup hbd ((j, a), y)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 0)
  -- the scale
  have hY1 : 0 < 1 + Y := by linarith
  set δ := ((1 + Y) ^ 4)⁻¹ with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hroot : √√δ = (1 + Y)⁻¹ := by
    rw [show δ = (((1 + Y)⁻¹) ^ 2) ^ 2 by rw [hδdef, ← pow_mul, inv_pow], Real.sqrt_sq (by positivity),
      Real.sqrt_sq (by positivity)]
  have hlog : Real.log (6 / δ) ≤ 2 + 4 * Real.log (1 + Y) := by
    rw [hδdef, div_inv_eq_mul, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h6 : Real.log 6 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have := Real.exp_one_gt_d9
      nlinarith
    push_cast
    linarith
  have key : B ≤ B / 2 + quad * (10 * C) + 6 * W * (2 + 4 * Real.log (1 + Y)) := by
    refine ciSup_le fun q => ?_
    obtain ⟨⟨j, a⟩, y⟩ := q
    obtain ⟨w, w1, w2, w3, w4⟩ := laplace_comp hu a
    have hQ : ∀ x h : Space 3, |D j (fun y => u y a) (x + h) - D j (fun y => u y a) x| ≤ C * (1 + 9 * Y) * √√‖h‖ :=
      fun x h => (hol _ (D_contDiff (hs a) j) (D_periodic (hper a) j) x h).trans (by
        gcongr
        exact laplace_sq_le hu.smooth a j)
    refine (gradient_step (hs a) w1 (hper a) w2 w4 hδ hδ1 (fun l x => (w3 l x).trans (hW x)) (by positivity) j hQ
      (hB a) y).trans ?_
    have h1 : C * (1 + 9 * Y) * √√δ ≤ 10 * C := by
      rw [hroot, ← div_eq_mul_inv, div_le_iff₀ hY1]
      nlinarith
    gcongr
  have hB2 : B ≤ 2 * (quad * (10 * C) + 24) * ((1 + W) * (1 + Real.log (1 + Y))) := by
    have p1 : 1 ≤ (1 + W) * (1 + Real.log (1 + Y)) := by nlinarith [mul_nonneg hW0 hL]
    have p2 : W * (2 + 4 * Real.log (1 + Y)) ≤ 4 * ((1 + W) * (1 + Real.log (1 + Y))) := by
      nlinarith [mul_nonneg hW0 hL]
    have p3 : quad * (10 * C) ≤ quad * (10 * C) * ((1 + W) * (1 + Real.log (1 + Y))) :=
      le_mul_of_one_le_right (by positivity) p1
    linarith
  -- from the entries to the norm
  have hDi : ∀ i, ‖D i u x‖ ≤ 3 * B := fun i => by
    have h1 : ∀ a, ‖D i u x a‖ ^ 2 ≤ B ^ 2 := fun a => by
      rw [← D_apply hu.smooth]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB a i x) 2
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, (Finset.sum_le_sum fun a _ => h1 a).trans ?_⟩
    simp
    nlinarith [sq_nonneg B]
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ 9 * B) fun v => ?_).trans (by linarith)
  exact (norm_fderiv_apply_le u x v hDi).trans_eq (by push_cast; ring)

end Flow

end LeanBoard.BKM
