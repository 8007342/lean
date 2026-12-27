import LeanBoard.Euler2D.Defs

/-!
# The logarithmic estimate, with Gaussian means

`E6` of `plan/euler-2d.md`. Let `Δψ = ∂ₗw`. The Gaussian mean of `f = ∂ⱼψ` at the scale `r` changes with `r` by `r`
times the mean of `Δf = ∂ⱼ∂ₗw`. One integration by parts bounds this by the maximum of `∇w`, two bound it by
`2 max|w| / r`. The first serves for `r < δ`, the second for `δ < r < 4`, and at `r = 4` the mean is small against the
maximum of `∇ψ`. No singular integral is needed.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes ProbabilityTheory
open scoped ContDiff

namespace LeanBoard.Euler2D

/-- The standard Gaussian measure on the line. -/
private noncomputable abbrev γ₁ : Measure ℝ := gaussianReal 0 1
/-- The standard Gaussian measure on pairs. -/
private noncomputable abbrev γ : Measure (ℝ × ℝ) := γ₁.prod γ₁

/-! ### Integration by parts -/

private lemma int_abs : Integrable (fun z : ℝ => |z|) γ₁ :=
  ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)).abs

private lemma int_sq : Integrable (fun z : ℝ => z ^ 2) γ₁ := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq

private lemma mean_sq : ∫ z, z ^ 2 ∂γ₁ = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa [integral_id_gaussianReal] using h

private lemma int_line {h : ℝ → ℝ} (hc : Continuous h) {A : ℝ} (hA : ∀ z, |h z| ≤ A * (1 + z ^ 2)) : Integrable h γ₁ :=
  (((integrable_const 1).add int_sq).const_mul A).mono' hc.aestronglyMeasurable (.of_forall hA)

private lemma hasDerivAt_pdf (z : ℝ) : HasDerivAt (gaussianPDFReal 0 1) (-(z * gaussianPDFReal 0 1 z)) z := by
  have h : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-z) z := by
    have := (((hasDerivAt_id z).sub_const 0).pow 2).neg.div_const (2 * ((1 : NNReal) : ℝ))
    refine this.congr_deriv ?_
    simp
    ring
  have h2 := h.exp.const_mul (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
  rw [gaussianPDFReal_def]
  refine h2.congr_deriv ?_
  ring

/-- On the line: `∫ z h(z) = ∫ h'(z)` for the Gaussian measure. -/
private lemma stein_line {h h' : ℝ → ℝ} (hd : ∀ z, HasDerivAt h (h' z) z) (hc : Continuous h') {A : ℝ}
    (hA : ∀ z, |h z| ≤ A * (1 + |z|)) (hA' : ∀ z, |h' z| ≤ A * (1 + |z|)) : ∫ z, z * h z ∂γ₁ = ∫ z, h' z ∂γ₁ := by
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun z => (hd z).continuousAt
  have hA0 : 0 ≤ A := by simpa using (abs_nonneg _).trans (hA 0)
  have hz : ∀ z : ℝ, |z| ≤ 1 + z ^ 2 := fun z => by nlinarith [sq_abs z, abs_nonneg z, sq_nonneg (|z| - 1)]
  have b1 : ∀ z : ℝ, 1 + |z| ≤ 2 * (1 + z ^ 2) := fun z => by linarith [hz z, sq_nonneg z]
  have i1 : Integrable h γ₁ := int_line hhc (A := A * 2) fun z => (hA z).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (b1 z) hA0)
  have i2 : Integrable h' γ₁ := int_line hc (A := A * 2) fun z => (hA' z).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (b1 z) hA0)
  have i3 : Integrable (fun z => z * h z) γ₁ := int_line (by fun_prop) (A := A * 2) fun z => by
    rw [abs_mul, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hA z) (abs_nonneg z)).trans ?_
    have : |z| * (1 + |z|) ≤ 2 * (1 + z ^ 2) := by nlinarith [hz z, sq_abs z]
    nlinarith
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have conv : ∀ {k : ℝ → ℝ}, Integrable k γ₁ → Integrable (fun z => gaussianPDFReal 0 1 z * k z) := fun {k} hk => by
    change Integrable k (gaussianReal 0 1) at hk
    rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul₀'
      (measurable_gaussianPDF 0 1).aemeasurable (.of_forall fun _ => gaussianPDF_lt_top)] at hk
    simpa [toReal_gaussianPDF] using hk
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := h) (u' := h') (v := gaussianPDFReal 0 1)
    (v' := fun z => -(z * gaussianPDFReal 0 1 z)) (fun z _ => hd z) (fun z _ => hasDerivAt_pdf z)
    ((conv i3).neg.congr (.of_forall fun z => by simp; ring)) ((conv i2).congr (.of_forall fun z => by simp; ring))
    ((conv i1).congr (.of_forall fun z => by simp; ring))
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  calc ∫ z, gaussianPDFReal 0 1 z * (z * h z) = -∫ z, h z * -(z * gaussianPDFReal 0 1 z) := by
        rw [← integral_neg]
        exact integral_congr_ae (.of_forall fun z => by ring)
    _ = ∫ z, h' z * gaussianPDFReal 0 1 z := by rw [key, neg_neg]
    _ = _ := integral_congr_ae (.of_forall fun z => by ring)

/-- `z₀` or `z₁`. -/
private def co (l : Fin 2) (z : ℝ × ℝ) : ℝ := if l = 0 then z.1 else z.2
/-- One step in the direction `l`. -/
private def dir (l : Fin 2) : ℝ × ℝ := if l = 0 then (1, 0) else (0, 1)

private lemma co_continuous (l : Fin 2) : Continuous (co l) := by
  unfold co
  split_ifs <;> fun_prop

private lemma abs_co_le (l : Fin 2) (z : ℝ × ℝ) : |co l z| ≤ 1 + z.1 ^ 2 + z.2 ^ 2 := by
  unfold co
  split_ifs
  · nlinarith [sq_abs z.1, abs_nonneg z.1, sq_nonneg (|z.1| - 1), sq_nonneg z.2]
  · nlinarith [sq_abs z.2, abs_nonneg z.2, sq_nonneg (|z.2| - 1), sq_nonneg z.1]

private lemma int_quad : Integrable (fun z : ℝ × ℝ => 1 + z.1 ^ 2 + z.2 ^ 2) γ :=
  ((integrable_const 1).add (int_sq.comp_fst γ₁)).add (int_sq.comp_snd γ₁)

private lemma int_pair {H : ℝ × ℝ → ℝ} (hc : Continuous H) {A : ℝ} (hA : ∀ z, |H z| ≤ A * (1 + z.1 ^ 2 + z.2 ^ 2)) :
    Integrable H γ :=
  (int_quad.const_mul A).mono' hc.aestronglyMeasurable (.of_forall hA)

private lemma mean_co_sq (l : Fin 2) : ∫ z, co l z ^ 2 ∂γ = 1 := by
  unfold co
  split_ifs
  · rw [integral_fun_fst (μ := γ₁) (ν := γ₁) fun z : ℝ => z ^ 2, mean_sq]
    simp
  · rw [integral_fun_snd (μ := γ₁) (ν := γ₁) fun z : ℝ => z ^ 2, mean_sq]
    simp

private lemma int_co_sq (l : Fin 2) : Integrable (fun z => co l z ^ 2) γ := by
  refine int_pair ((co_continuous l).pow 2) (A := 1) fun z => ?_
  rw [abs_of_nonneg (sq_nonneg _), one_mul]
  unfold co
  split_ifs <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]

/-- On pairs: `∫ zₗ H = ∫ ∂ₗH`. -/
private lemma stein {l : Fin 2} {H H' : ℝ × ℝ → ℝ} (hd : ∀ z, HasDerivAt (fun s : ℝ => H (z + s • dir l)) (H' z) 0)
    (hH : Continuous H) (hc : Continuous H') {A : ℝ} (hA : ∀ z, |H z| ≤ A * (1 + |z.1| + |z.2|))
    (hA' : ∀ z, |H' z| ≤ A * (1 + |z.1| + |z.2|)) : ∫ z, co l z * H z ∂γ = ∫ z, H' z ∂γ := by
  have hA0 : 0 ≤ A := by simpa using (abs_nonneg _).trans (hA 0)
  have hq : ∀ z : ℝ × ℝ, 1 + |z.1| + |z.2| ≤ 3 * (1 + z.1 ^ 2 + z.2 ^ 2) := fun z => by
    nlinarith [sq_abs z.1, sq_abs z.2, sq_nonneg (|z.1| - 1), sq_nonneg (|z.2| - 1)]
  have i1 : Integrable H' γ := int_pair hc (A := A * 3) fun z => (hA' z).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hq z) hA0)
  have i2 : Integrable (fun z => co l z * H z) γ := by
    refine int_pair ((co_continuous l).mul hH) (A := A * 3) fun z => ?_
    rw [abs_mul, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hA z) (abs_nonneg _)).trans ?_
    have : |co l z| * (1 + |z.1| + |z.2|) ≤ 3 * (1 + z.1 ^ 2 + z.2 ^ 2) := by
      have h : |co l z| ≤ |z.1| + |z.2| := by
        unfold co
        split_ifs
        · exact le_add_of_nonneg_right (abs_nonneg _)
        · exact le_add_of_nonneg_left (abs_nonneg _)
      nlinarith [sq_abs z.1, sq_abs z.2, sq_nonneg (|z.1| - 1), sq_nonneg (|z.2| - 1), sq_nonneg (|z.1| - |z.2|),
        abs_nonneg z.1, abs_nonneg z.2, sq_nonneg (|z.1| + |z.2| - 1)]
    nlinarith
  by_cases hl : l = 0
  · subst hl
    rw [integral_prod_symm _ i2, integral_prod_symm _ i1]
    refine integral_congr_ae (.of_forall fun b => ?_)
    refine stein_line (h := fun a => H (a, b)) (h' := fun a => H' (a, b)) (fun a => ?_) (by fun_prop)
      (A := A * (1 + |b|))
      (fun a => (hA (a, b)).trans ?_) fun a => (hA' (a, b)).trans ?_
    · have h := hd (a, b)
      have h2 : HasDerivAt (fun s : ℝ => H ((a, b) + (s - a) • dir 0)) (H' (a, b)) a := by
        have := HasDerivAt.comp_sub_const a a (f := fun s : ℝ => H ((a, b) + s • dir 0)) (by simpa using h)
        exact this
      refine h2.congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp [dir]
    all_goals
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hA0
      nlinarith [abs_nonneg a, abs_nonneg b]
  · obtain rfl : l = 1 := by omega
    rw [integral_prod _ i2, integral_prod _ i1]
    refine integral_congr_ae (.of_forall fun a => ?_)
    refine stein_line (h := fun b => H (a, b)) (h' := fun b => H' (a, b)) (fun b => ?_) (by fun_prop)
      (A := A * (1 + |a|))
      (fun b => (hA (a, b)).trans ?_) fun b => (hA' (a, b)).trans ?_
    · have h := hd (a, b)
      have h2 : HasDerivAt (fun s : ℝ => H ((a, b) + (s - b) • dir 1)) (H' (a, b)) b := by
        have := HasDerivAt.comp_sub_const b b (f := fun s : ℝ => H ((a, b) + s • dir 1)) (by simpa using h)
        exact this
      refine h2.congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp [dir]
    all_goals
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hA0
      nlinarith [abs_nonneg a, abs_nonneg b]

/-! ### Gaussian means of a function on the plane -/

/-- The point `z₀ e₀ + z₁ e₁`. -/
private noncomputable def pt (z : ℝ × ℝ) : Space 2 := z.1 • EuclideanSpace.single 0 1 + z.2 • EuclideanSpace.single 1 1

private lemma pt_continuous : Continuous pt := by unfold pt; fun_prop
private lemma pt_zero' (z : ℝ × ℝ) : pt z 0 = z.1 := by simp [pt]
private lemma pt_one' (z : ℝ × ℝ) : pt z 1 = z.2 := by simp [pt]
private lemma pt_step (z : ℝ × ℝ) (l : Fin 2) (s : ℝ) : pt (z + s • dir l) = pt z + s • EuclideanSpace.single l 1 := by
  ext i
  fin_cases l <;> fin_cases i <;> simp [pt, dir]

/-- The mean of `f` around `x` at the scale `r`. -/
private noncomputable def mean (f : Space 2 → ℝ) (x : Space 2) (r : ℝ) : ℝ := ∫ z, f (x + r • pt z) ∂γ

private lemma hasDerivAt_step {g : Space 2 → ℝ} (hg : ContDiff ℝ ∞ g) (x : Space 2) (r : ℝ) (l : Fin 2) (z : ℝ × ℝ) :
    HasDerivAt (fun s : ℝ => g (x + r • pt (z + s • dir l))) (r * pd l g (x + r • pt z)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => x + r • pt (z + s • dir l)) (r • EuclideanSpace.single l 1 : Space 2) 0 := by
    simp only [pt_step]
    have := ((((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single l 1 : Space 2)).const_add (pt z)).const_smul
      r).const_add x
    simpa using this
  have h2 : HasFDerivAt g (fderiv ℝ g (x + r • pt z)) (x + r • pt (z + (0 : ℝ) • dir l)) := by
    rw [zero_smul, add_zero]
    exact (hg.differentiable (by simp) _).hasFDerivAt
  refine (h2.comp_hasDerivAt (0 : ℝ) h1).congr_deriv ?_
  rw [map_smul]
  rfl

/-- `∫ zₗ g(x + r z) = r ∫ (∂ₗg)(x + r z)`. -/
private lemma mean_pd {g : Space 2 → ℝ} (hg : ContDiff ℝ ∞ g) (l : Fin 2) {A : ℝ} (hA : ∀ y, |g y| ≤ A)
    (hA' : ∀ y, |pd l g y| ≤ A) (x : Space 2) (r : ℝ) :
    ∫ z, co l z * g (x + r • pt z) ∂γ = r * mean (pd l g) x r := by
  have hA0 := (abs_nonneg _).trans (hA 0)
  have hc := pt_continuous
  have hgc := hg.continuous
  have hpc := (pd_contDiff hg l).continuous
  have ha : ∀ z : ℝ × ℝ, 1 ≤ 1 + |z.1| + |z.2| := fun z => by linarith [abs_nonneg z.1, abs_nonneg z.2]
  rw [mean, ← integral_const_mul]
  refine stein (A := A * (1 + |r|)) (hasDerivAt_step hg x r l) (by fun_prop) (by fun_prop) (fun z => ?_) fun z => ?_
  · calc |g (x + r • pt z)| ≤ A := hA _
      _ ≤ A * (1 + |r|) := le_mul_of_one_le_right hA0 (by linarith [abs_nonneg r])
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (ha z)
  · rw [abs_mul]
    calc |r| * |pd l g (x + r • pt z)| ≤ (1 + |r|) * A :=
          mul_le_mul (by linarith) (hA' _) (abs_nonneg _) (by positivity)
      _ = A * (1 + |r|) := mul_comm _ _
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (ha z)

/-- `|∫ zⱼ g(x + r z)| ≤ max |g|`. -/
private lemma abs_co_mean_le {g : Space 2 → ℝ} (hg : Continuous g) {A : ℝ} (hA : ∀ y, |g y| ≤ A) (j : Fin 2)
    (x : Space 2) (r : ℝ) : |∫ z, co j z * g (x + r • pt z) ∂γ| ≤ A := by
  have hA0 := (abs_nonneg _).trans (hA 0)
  have hb : ∀ z, ‖co j z * g (x + r • pt z)‖ ≤ A * ((1 + co j z ^ 2) / 2) := fun z => by
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    refine mul_le_mul (hA _) ?_ (abs_nonneg _) hA0
    nlinarith [sq_abs (co j z), sq_nonneg (|co j z| - 1)]
  have h := norm_integral_le_of_norm_le (show Integrable (fun z => A * ((1 + co j z ^ 2) / 2)) γ from
    (((integrable_const 1).add (int_co_sq j)).div_const 2).const_mul A) (.of_forall hb)
  refine h.trans_eq ?_
  rw [integral_const_mul, integral_div, integral_add (integrable_const 1) (int_co_sq j), mean_co_sq]
  simp

/-- `|r ∫ zⱼ (∂ₗw)(x + r z)| ≤ 2 max |w|`: the second integration by parts. -/
private lemma abs_co_mean_pd_le {w : Space 2 → ℝ} (hw : ContDiff ℝ ∞ w) {W G : ℝ} (hW : ∀ y, |w y| ≤ W)
    (j l : Fin 2) (hG : ∀ y, |pd l w y| ≤ G) (x : Space 2) (r : ℝ) :
    |r * ∫ z, co j z * pd l w (x + r • pt z) ∂γ| ≤ 2 * W := by
  have hW0 := (abs_nonneg _).trans (hW 0)
  have hG0 := (abs_nonneg _).trans (hG 0)
  have hc := pt_continuous
  have hwc := hw.continuous
  have hpc := (pd_contDiff hw l).continuous
  have hcj := co_continuous j
  have hcl := co_continuous l
  let e : ℝ := co j (dir l)
  have he : |e| ≤ 1 := by
    simp only [e, co, dir]
    split_ifs <;> simp
  have hcle : ∀ z : ℝ × ℝ, |co j z| ≤ 1 + |z.1| + |z.2| := fun z => by
    unfold co
    split_ifs
    · linarith [abs_nonneg z.2]
    · linarith [abs_nonneg z.1]
  have hone : ∀ z : ℝ × ℝ, 1 ≤ 1 + |z.1| + |z.2| := fun z => by linarith [abs_nonneg z.1, abs_nonneg z.2]
  have hd : ∀ z, HasDerivAt (fun s : ℝ => co j (z + s • dir l) * w (x + r • pt (z + s • dir l)))
      (e * w (x + r • pt z) + co j z * (r * pd l w (x + r • pt z))) 0 := fun z => by
    have h1 : HasDerivAt (fun s : ℝ => co j (z + s • dir l)) e 0 := by
      have h2 : (fun s : ℝ => co j (z + s • dir l)) = fun s : ℝ => co j z + s * e := by
        funext s
        simp only [e, co, dir]
        split_ifs <;> simp
      rw [h2]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e).const_add (co j z)
    refine (h1.mul (hasDerivAt_step hw x r l z)).congr_deriv ?_
    simp
  have key := stein (A := W + |r| * G) (H := fun z => co j z * w (x + r • pt z)) hd (by fun_prop) (by fun_prop)
    (fun z => by
      rw [abs_mul, mul_comm]
      exact mul_le_mul ((hW _).trans (le_add_of_nonneg_right (by positivity))) (hcle z) (abs_nonneg _) (by positivity))
    fun z => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      have a1 : |e| * |w (x + r • pt z)| ≤ W * (1 + |z.1| + |z.2|) :=
        (mul_le_mul he (hW _) (abs_nonneg _) zero_le_one).trans (by nlinarith [hone z])
      have a2 : |co j z| * (|r| * |pd l w (x + r • pt z)|) ≤ (1 + |z.1| + |z.2|) * (|r| * G) :=
        mul_le_mul (hcle z) (mul_le_mul_of_nonneg_left (hG _) (abs_nonneg _)) (by positivity) (by linarith [hone z])
      linarith
  have i1 : Integrable (fun z => e * w (x + r • pt z)) γ := int_pair (by fun_prop) (A := W) fun z => by
    rw [abs_mul]
    refine (mul_le_mul he (hW _) (abs_nonneg _) zero_le_one).trans ?_
    nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  have i2 : Integrable (fun z => co j z * (r * pd l w (x + r • pt z))) γ :=
    int_pair (by fun_prop) (A := |r| * G) fun z => by
      rw [abs_mul, abs_mul, mul_comm]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hG _) (abs_nonneg _)) (abs_co_le j z) (abs_nonneg _) (by positivity)
  rw [integral_add i1 i2] at key
  have e1 : ∫ z, co j z * (r * pd l w (x + r • pt z)) ∂γ = r * ∫ z, co j z * pd l w (x + r • pt z) ∂γ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => by ring)
  rw [e1] at key
  -- `|∫ zₗ zⱼ w| ≤ W` and `|e ∫ w| ≤ W`
  have b1 : |∫ z, co l z * (co j z * w (x + r • pt z)) ∂γ| ≤ W := by
    have hb : ∀ z, ‖co l z * (co j z * w (x + r • pt z))‖ ≤ W * ((co l z ^ 2 + co j z ^ 2) / 2) := fun z => by
      rw [Real.norm_eq_abs, ← mul_assoc, abs_mul, abs_mul, mul_comm]
      refine mul_le_mul (hW _) ?_ (by positivity) hW0
      nlinarith [sq_abs (co j z), sq_abs (co l z), sq_nonneg (|co j z| - |co l z|)]
    refine (norm_integral_le_of_norm_le (show Integrable (fun z => W * ((co l z ^ 2 + co j z ^ 2) / 2)) γ from
      (((int_co_sq l).add (int_co_sq j)).div_const 2).const_mul W) (.of_forall hb)).trans_eq ?_
    rw [integral_const_mul, integral_div, integral_add (int_co_sq l) (int_co_sq j), mean_co_sq, mean_co_sq]
    norm_num
  have b2 : |∫ z, e * w (x + r • pt z) ∂γ| ≤ W := by
    have hb : ∀ z, ‖e * w (x + r • pt z)‖ ≤ W := fun z => by
      rw [norm_mul]
      exact (mul_le_mul he (hW _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    refine (norm_integral_le_of_norm_le (integrable_const W) (.of_forall hb)).trans_eq ?_
    simp
  have e2 : r * ∫ z, co j z * pd l w (x + r • pt z) ∂γ =
      ∫ z, co l z * (co j z * w (x + r • pt z)) ∂γ - ∫ z, e * w (x + r • pt z) ∂γ := by linarith
  rw [e2]
  exact (abs_sub _ _).trans (by linarith)

/-- The mean changes with the scale by `∫ z · ∇f(x + r z)`. -/
private lemma mean_hasDerivAt {f : Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) {A : ℝ} (hA : ∀ y, |f y| ≤ A)
    (hA' : ∀ j y, |pd j f y| ≤ A) (x : Space 2) (r : ℝ) : HasDerivAt (mean f x)
      (∫ z, co 0 z * pd 0 f (x + r • pt z) ∂γ + ∫ z, co 1 z * pd 1 f (x + r • pt z) ∂γ) r := by
  have hA0 := (abs_nonneg _).trans (hA 0)
  have hc := pt_continuous
  have hfc := hf.continuous
  have hp := fun j => (pd_contDiff hf j).continuous
  have hp0 := hp 0
  have hp1 := hp 1
  have h0 := co_continuous 0
  have h1 := co_continuous 1
  have ij : ∀ j, Integrable (fun z => co j z * pd j f (x + r • pt z)) γ := fun j => by
    have := hp j
    have := co_continuous j
    refine int_pair (by fun_prop) (A := A) fun z => ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul (hA' j _) (abs_co_le j z) (abs_nonneg _) hA0
  rw [← integral_add (ij 0) (ij 1)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (F := fun r z => f (x + r • pt z))
    (F' := fun r z => co 0 z * pd 0 f (x + r • pt z) + co 1 z * pd 1 f (x + r • pt z))
    (bound := fun z => 2 * A * (1 + z.1 ^ 2 + z.2 ^ 2)) univ_mem
    (.of_forall fun r => (by fun_prop : Continuous fun z => f (x + r • pt z)).aestronglyMeasurable)
    (int_pair (by fun_prop) (A := A) fun z => (hA _).trans ?_)
    (by fun_prop : Continuous fun z =>
      co 0 z * pd 0 f (x + r • pt z) + co 1 z * pd 1 f (x + r • pt z)).aestronglyMeasurable
    (.of_forall fun z s _ => ?_) (int_quad.const_mul _) (.of_forall fun z s _ => ?_)).2
  · nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have a := fun j => mul_le_mul (abs_co_le j z) (hA' j (x + s • pt z)) (abs_nonneg _) (by positivity)
    simp only [Real.norm_eq_abs]
    linarith [a 0, a 1]
  · have h2 : HasDerivAt (fun s : ℝ => x + s • pt z) (pt z) s := by
      simpa using ((hasDerivAt_id s).smul_const (pt z)).const_add x
    refine ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h2).congr_deriv ?_
    rw [fderiv_apply_eq, pt_zero', pt_one']
    rfl

/-! ### The estimate -/

/-- One step: a bound `D` of `∇ψ` gives a new one, `D / 2` plus the logarithm. -/
private lemma gradient_step {ψ w : Space 2 → ℝ} {l : Fin 2} (hψ : ContDiff ℝ ∞ ψ) (hw : ContDiff ℝ ∞ w)
    (hp : IsOnePeriodic ψ) (hl : ∀ x, lap ψ x = pd l w x) {W G δ D : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hW : ∀ x, |w x| ≤ W)
    (hG : ∀ j x, |pd j w x| ≤ G) (hD : ∀ j x, |pd j ψ x| ≤ D) (j : Fin 2) (x : Space 2) :
    |pd j ψ x| ≤ D / 2 + 4 * (δ * G + W * (1 + Real.log δ⁻¹)) := by
  have hW0 := (abs_nonneg _).trans (hW 0)
  have hf := pd_contDiff hψ j
  have hfp := pd_periodic hp j
  -- bounds for `f = ∂ⱼψ` and its derivatives
  obtain ⟨A, hA0, hA, hA1, hA2, hA3⟩ : ∃ A : ℝ, 0 ≤ A ∧ (∀ y, |pd j ψ y| ≤ A) ∧ (∀ i y, |pd i (pd j ψ) y| ≤ A) ∧
      (∀ i y, |pd i (pd i (pd j ψ)) y| ≤ A) ∧ ∀ y, |pd j (pd l w) y| ≤ A := by
    have b := fun i => exists_bound (pd_contDiff hf i).continuous (pd_periodic hfp i)
    have c := fun i => exists_bound (pd_contDiff (pd_contDiff hf i) i).continuous (pd_periodic (pd_periodic hfp i) i)
    choose b hb0 hb using b
    choose c hc0 hc using c
    have e : pd j (pd l w) = lap (pd j ψ) := by rw [lap_pd hψ, funext hl]
    have hD0 := (abs_nonneg _).trans (hD 0 0)
    have q0 := hb0 0; have q1 := hb0 1; have q2 := hc0 0; have q3 := hc0 1
    refine ⟨D + b 0 + b 1 + c 0 + c 1, by positivity, fun y => (hD j y).trans (by linarith),
      fun i y => ?_, fun i y => ?_, fun y => ?_⟩
    · refine (hb i y).trans ?_
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
    · refine (hc i y).trans ?_
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
    · rw [e]
      exact (abs_add_le _ _).trans (by linarith [hc 0 y, hc 1 y])
  let F := mean (pd j ψ) x
  let F' : ℝ → ℝ := fun r => ∫ z, co j z * pd l w (x + r • pt z) ∂γ
  -- the change with the scale, once integrated by parts
  have hder : ∀ r, HasDerivAt F (F' r) r := fun r => by
    refine (mean_hasDerivAt hf hA hA1 x r).congr_deriv ?_
    rw [mean_pd (pd_contDiff hf 0) 0 (hA1 0) (hA2 0), mean_pd (pd_contDiff hf 1) 1 (hA1 1) (hA2 1), ← mul_add]
    have hi : ∀ i, Integrable (fun z => pd i (pd i (pd j ψ)) (x + r • pt z)) γ := fun i => by
      have h1 := (pd_contDiff (pd_contDiff hf i) i).continuous
      have h2 := pt_continuous
      refine int_pair (by fun_prop) (A := A) fun z => (hA2 i _).trans ?_
      nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    have e : mean (pd 0 (pd 0 (pd j ψ))) x r + mean (pd 1 (pd 1 (pd j ψ))) x r = mean (pd j (pd l w)) x r := by
      rw [mean, mean, ← integral_add (hi 0) (hi 1), mean]
      refine integral_congr_ae (.of_forall fun z => ?_)
      change lap (pd j ψ) _ = _
      rw [lap_pd hψ, funext hl]
    rw [e]
    have hG0 := (abs_nonneg _).trans (hG 0 0)
    exact (mean_pd (A := G + A) (pd_contDiff hw l) j (fun y => (hG l y).trans (by linarith))
      (fun y => (hA3 y).trans (by linarith)) x r).symm
  -- near the point
  have h1 : |F δ - F 0| ≤ δ * G := by
    have h := (convex_Icc (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (C := G)
      (fun r _ => (hder r).hasDerivWithinAt) (fun r _ => abs_co_mean_le (pd_contDiff hw l).continuous (hG l) j x r)
      (left_mem_Icc.2 hδ.le) (right_mem_Icc.2 hδ.le)
    simpa [abs_of_pos hδ, mul_comm] using h
  -- in between
  have h2 : |F 4 - F δ| ≤ 2 * W * Real.log (4 / δ) := by
    have hF' : ∀ r, 0 < r → |F' r| ≤ 2 * W * r⁻¹ := fun r hr => by
      have h := abs_co_mean_pd_le hw hW j l (hG l) x r
      rw [abs_mul, abs_of_pos hr] at h
      rw [← div_eq_mul_inv, le_div_iff₀ hr]
      linarith
    have hanti : ∀ s : ℝ, |s| ≤ 1 → s * (F 4 - F δ) ≤ 2 * W * Real.log (4 / δ) := fun s hs => by
      have ha : AntitoneOn (fun r => s * F r - 2 * W * Real.log r) (Icc δ 4) := by
        have hd : ∀ r ∈ Icc δ 4, HasDerivAt (fun r => s * F r - 2 * W * Real.log r) (s * F' r - 2 * W * r⁻¹) r :=
          fun r hr => ((hder r).const_mul s).sub ((Real.hasDerivAt_log (hδ.trans_le hr.1).ne').const_mul _)
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc δ 4)
          (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
          (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt) fun r hr => ?_
        have hr0 := hδ.trans_le (interior_subset hr).1
        have h3 : s * F' r ≤ 2 * W * r⁻¹ := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          refine (mul_le_mul hs (hF' r hr0) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        linarith
      have h4 := ha (left_mem_Icc.2 (by linarith : δ ≤ 4)) (right_mem_Icc.2 (by linarith)) (by linarith)
      simp only at h4
      rw [Real.log_div (by norm_num) hδ.ne']
      linarith
    exact abs_le.2 ⟨by have := hanti (-1) (by simp); linarith, by have := hanti 1 (by simp); linarith⟩
  -- far away
  have h3 : |F 4| ≤ D / 2 := by
    have hg : ContDiff ℝ ∞ fun y => ψ y - ψ x := hψ.sub contDiff_const
    have e : ∀ y, pd j (fun y => ψ y - ψ x) y = pd j ψ y := fun y => by simp only [pd, fderiv_sub_const]
    have hD0 := (abs_nonneg _).trans (hD 0 0)
    have hosc := osc_le hψ hp hD x
    have h := mean_pd (A := 2 * D) hg j hosc (fun y => by rw [e]; exact (hD j y).trans (by linarith)) x 4
    have h5 := abs_co_mean_le hg.continuous hosc j x 4
    rw [h, funext e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h5
    change |mean (pd j ψ) x 4| ≤ _
    linarith
  have h0 : F 0 = pd j ψ x := by simp [F, mean]
  have hlog : Real.log (4 / δ) ≤ 2 * (1 + Real.log δ⁻¹) := by
    have hl0 : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg ((one_le_inv₀ hδ).2 hδ1)
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    rw [div_eq_mul_inv, Real.log_mul (by norm_num) (inv_ne_zero hδ.ne')]
    linarith
  have h6 : 2 * W * Real.log (4 / δ) ≤ 2 * W * (2 * (1 + Real.log δ⁻¹)) := by gcongr
  have hG0 : 0 ≤ δ * G := mul_nonneg hδ.le ((abs_nonneg _).trans (hG 0 0))
  rw [← h0]
  have t1 := abs_le.1 h1
  have t2 := abs_le.1 h2
  have t3 := abs_le.1 h3
  exact abs_le.2 ⟨by linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2], by linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]⟩

/-- **E6.** The logarithmic estimate, for maxima only. If `Δψ = ∂ₗw`, then the first derivatives of `ψ` are bounded by
the maximum of `w` times a logarithm, plus a small multiple of the maximum of `∇w`. -/
theorem gradient_log_bound : ∃ C : ℝ, 0 < C ∧ ∀ (ψ w : Space 2 → ℝ) (l : Fin 2), ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ w →
    IsOnePeriodic ψ → (∀ x, lap ψ x = pd l w x) → ∀ W G δ : ℝ, 0 < δ → δ ≤ 1 → (∀ x, |w x| ≤ W) →
    (∀ j x, |pd j w x| ≤ G) → ∀ j x, |pd j ψ x| ≤ C * (δ * G + W * (1 + Real.log δ⁻¹)) := by
  refine ⟨8, by norm_num, fun ψ w l hψ hw hp hl W G δ hδ hδ1 hW hG j x => ?_⟩
  have hb := fun i => exists_bound (pd_contDiff hψ i).continuous (pd_periodic hp i)
  choose b hb0 hb using hb
  have hbd : BddAbove (range fun q : Fin 2 × Space 2 => |pd q.1 ψ q.2|) := by
    refine ⟨b 0 + b 1, ?_⟩
    rintro _ ⟨⟨i, y⟩, rfl⟩
    have h0 := hb0 0
    have h1 := hb0 1
    refine (hb i y).trans ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  set D := ⨆ q : Fin 2 × Space 2, |pd q.1 ψ q.2| with hDdef
  have hD : ∀ i y, |pd i ψ y| ≤ D := fun i y => le_ciSup hbd (i, y)
  have h : D ≤ D / 2 + 4 * (δ * G + W * (1 + Real.log δ⁻¹)) :=
    ciSup_le fun q => gradient_step hψ hw hp hl hδ hδ1 hW hG hD q.1 q.2
  exact (hD j x).trans (by linarith)

end LeanBoard.Euler2D
