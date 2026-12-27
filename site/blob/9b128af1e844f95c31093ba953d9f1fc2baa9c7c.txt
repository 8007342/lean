import Mathlib
import LeanBoard.Certificate.Sup
import LeanBoard.Decay.Rest

/-!
# `S2`, `S3`, `S4`: how fast the distance to an approximate flow can grow, at one time

`e` is the difference of the true and the approximate flow, `F = νΔe - ∇π - (w·∇)e - (e·∇)w - (e·∇)e - r` its time
derivative. Tested with `e` and with `-Δe` it gives
`2 ∫⟨F, e⟩ - 2 ∫⟨F, Δe⟩ ≤ (4G + 2H + ν) Y + 3R/ν` as long as the steepness of `e` is at most `16 ν²`. Here `Y` is the
energy plus the steepness of `e`, `G` and `H` bound `∇w` and `∇²w`, and `R` bounds `∫‖r‖²`. The size of `w` and the mean
of `e` in the quadratic term do not enter. Plan: `plan/certificate.md`.
-/

open Set MeasureTheory ClayNavierStokes LeanBoard.BKM LeanBoard.Decay
open scoped ContDiff Laplacian

namespace LeanBoard.Certificate

variable {n : ℕ}

/-! ### Integration by parts -/

theorem D_inner {f g : Space n → Space n} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : Fin n) (x : Space n) :
    D k (fun x => inner ℝ (f x) (g x)) x = inner ℝ (f x) (D k g x) + inner ℝ (D k f x) (g x) := by
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.inner ℝ (hg.differentiable (by simp) x).hasFDerivAt).fderiv
  refine (congrArg (fun A => A (EuclideanSpace.single k 1)) h).trans ?_
  simp [D, fderivInnerCLM_apply]

/-- **Green's formula** over one period. -/
theorem green {f u : Space n → Space n} (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u) (pf : IsOnePeriodic f)
    (pu : IsOnePeriodic u) :
    ∑ k, ∫ x in box n, inner ℝ (D k f x) (D k u x) = -∫ x in box n, inner ℝ (f x) (Δ u x) := by
  have c1 : ∀ k, Continuous fun x => inner ℝ (f x) (D k (D k u) x) := fun k =>
    hf.continuous.inner (D_contDiff (D_contDiff hu k) k).continuous
  have c2 : ∀ k, Continuous fun x => inner ℝ (D k f x) (D k u x) := fun k =>
    (D_contDiff hf k).continuous.inner (D_contDiff hu k).continuous
  have h : ∀ k, ∫ x in box n, inner ℝ (D k f x) (D k u x) = -∫ x in box n, inner ℝ (f x) (D k (D k u) x) := fun k => by
    have h1 : ContDiff ℝ ∞ fun x => inner ℝ (f x) (D k u x) := hf.inner ℝ (D_contDiff hu k)
    have h0 := integral_box_fderiv (h1.of_le (by simp))
      (fun x j => by simp only [pf x j, D_periodic pu k x j]) k
    have h2 : ∫ x in box n, (inner ℝ (f x) (D k (D k u) x) + inner ℝ (D k f x) (D k u x)) = 0 := by
      rw [← h0]
      exact integral_congr_ae (.of_forall fun x => (D_inner hf (D_contDiff hu k) k x).symm)
    rw [integral_add (integrableOn_box (c1 k)) (integrableOn_box (c2 k))] at h2
    linarith
  simp only [h, laplacian_eq hu, inner_sum]
  rw [Finset.sum_neg_distrib, integral_finsetSum _ fun k _ => integrableOn_box (c1 k)]

/-- **S2.** Transport by a divergence-free field `a` changes the steepness only through the derivatives of `a`. -/
theorem integral_adv_laplacian {a u : Space n → Space n} (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u)
    (pa : IsOnePeriodic a) (pu : IsOnePeriodic u) (da : ∀ x, divergence a x = 0) :
    ∫ x in box n, inner ℝ (adv a u x) (Δ u x) = -∑ k, ∫ x in box n, inner ℝ (adv (D k a) u x) (D k u x) := by
  have pA : IsOnePeriodic (adv a u) := fun x j => by simp only [adv, pu.fderiv x j, pa x j]
  have h := green (adv_contDiff ha hu) hu pA pu
  have e : ∀ k, ∫ x in box n, inner ℝ (D k (adv a u) x) (D k u x) =
      ∫ x in box n, inner ℝ (adv (D k a) u x) (D k u x) := fun k => by
    have hk := D_contDiff hu k
    have c1 : Continuous fun x => inner ℝ (adv a (D k u) x) (D k u x) :=
      (adv_contDiff ha hk).continuous.inner hk.continuous
    have c2 : Continuous fun x => inner ℝ (adv (D k a) u x) (D k u x) :=
      (adv_contDiff (D_contDiff ha k) hu).continuous.inner hk.continuous
    have t : ∫ x in box n, inner ℝ (adv a (D k u) x) (D k u x) = 0 :=
      integral_box_transport (ha.of_le (by simp)) (hk.of_le (by simp)) pa (D_periodic pu k) da
    simp only [D_adv ha hu k, inner_add_left]
    rw [integral_add (integrableOn_box c1) (integrableOn_box c2), t, zero_add]
  simp only [e] at h
  linarith

theorem divergence_laplacian {u : Space n → Space n} (hu : ContDiff ℝ ∞ u) (h0 : ∀ x, divergence u x = 0)
    (x : Space n) : divergence (Δ u) x = 0 := by
  have h1 := fun i => D_contDiff (D_contDiff hu i) i
  rw [divergence_eq, laplacian_eq hu]
  simp only [D_sum _ h1, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← divergence_eq]
  exact divergence_D (D_contDiff hu i) (divergence_D hu h0 i) i x

/-! ### At one point -/

/-- The sum of the squares of the first derivatives at a point. -/
noncomputable def grad2 (u : Space n → Space n) (x : Space n) : ℝ := ∑ k, ‖D k u x‖ ^ 2

theorem grad2_nonneg (u : Space n → Space n) (x : Space n) : 0 ≤ grad2 u x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem grad2_continuous {u : Space n → Space n} (hu : ContDiff ℝ ∞ u) : Continuous (grad2 u) :=
  continuous_finsetSum _ fun k _ => (D_contDiff hu k).continuous.norm.pow 2

theorem integral_grad2 {u : Space n → Space n} (hu : ContDiff ℝ ∞ u) : ∫ x in box n, grad2 u x = steepness u :=
  integral_finsetSum _ fun k _ => integrableOn_box ((D_contDiff hu k).continuous.norm.pow 2)

theorem steepness_nonneg (u : Space n → Space n) : 0 ≤ steepness u :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

private lemma norm_adv_sq_le (a u : Space n → Space n) (x : Space n) : ‖adv a u x‖ ^ 2 ≤ ‖a x‖ ^ 2 * grad2 u x := by
  rw [adv, fderiv_eq_sum]
  have h1 : ‖∑ i, a x i • D i u x‖ ≤ ∑ i, |a x i| * ‖D i u x‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs])
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
  rw [EuclideanSpace.norm_sq_eq, grad2]
  simp

/-- `∑ₖ ⟨(∂ₖw·∇)u, ∂ₖu⟩` is a quadratic form of `∇w`. -/
private lemma form_le {w u : Space n → Space n} {G : ℝ} {x : Space n} (hG : ‖fderiv ℝ w x‖ ≤ G) :
    -∑ k, inner ℝ (adv (D k w) u x) (D k u x) ≤ G * grad2 u x := by
  let a : Fin n → Space n := fun b => WithLp.toLp 2 fun j => D j u x b
  have h1 : ∀ b, inner ℝ (fderiv ℝ w x (a b)) (a b) = ∑ k, ∑ j, D k w x j * D j u x b * D k u x b := fun b => by
    rw [fderiv_eq_sum]
    simp only [sum_inner, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, a]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
  have h2 : ∑ k, inner ℝ (adv (D k w) u x) (D k u x) = ∑ b, inner ℝ (fderiv ℝ w x (a b)) (a b) := by
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [adv, fderiv_eq_sum, sum_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun b _ => by
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
  have h3 : ∀ b, -inner ℝ (fderiv ℝ w x (a b)) (a b) ≤ G * ‖a b‖ ^ 2 := fun b => by
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    refine (mul_le_mul_of_nonneg_right ((fderiv ℝ w x).le_of_opNorm_le hG _) (norm_nonneg _)).trans_eq ?_
    ring
  have h4 : ∑ b, ‖a b‖ ^ 2 = grad2 u x := by
    simp only [grad2, EuclideanSpace.norm_sq_eq, a]
    exact Finset.sum_comm
  rw [h2, ← Finset.sum_neg_distrib, ← h4, Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => h3 b

private lemma second_le {w : Space n → Space n} (hw : ContDiff ℝ ∞ w) {H : ℝ} {x : Space n}
    (hH : ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ H) (u : Space n → Space n) (k : Fin n) : ‖adv u (D k w) x‖ ≤ H * ‖u x‖ := by
  have h := ((hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (EuclideanSpace.single k (1 : ℝ) : Space n) x)
  have e : adv u (D k w) x = fderiv ℝ (fderiv ℝ w) x (u x) (EuclideanSpace.single k 1) := by
    change fderiv ℝ (fun y => fderiv ℝ w y (EuclideanSpace.single k 1)) x _ = _
    rw [h.fderiv]
    simp
  rw [e]
  refine ((fderiv ℝ (fderiv ℝ w) x (u x)).le_opNorm _).trans ?_
  simpa using (fderiv ℝ (fderiv ℝ w) x).le_of_opNorm_le hH (u x)

private lemma young {a b : Space n} {c : ℝ} (hc : 0 < c) : inner ℝ a b ≤ ‖a‖ ^ 2 / (4 * c) + c * ‖b‖ ^ 2 := by
  refine (real_inner_le_norm a b).trans ?_
  have h : ‖a‖ ^ 2 / (4 * c) + c * ‖b‖ ^ 2 - ‖a‖ * ‖b‖ = (‖a‖ - 2 * c * ‖b‖) ^ 2 / (4 * c) := by field_simp; ring
  have h0 : 0 ≤ (‖a‖ - 2 * c * ‖b‖) ^ 2 / (4 * c) := by positivity
  linarith

private lemma integral_sub₆ {a b c d f g : Space n → ℝ} (ha : IntegrableOn a (box n)) (hb : IntegrableOn b (box n))
    (hc : IntegrableOn c (box n)) (hd : IntegrableOn d (box n)) (hf : IntegrableOn f (box n))
    (hg : IntegrableOn g (box n)) : ∫ x in box n, (a x - b x - c x - d x - f x - g x) = (∫ x in box n, a x) -
      (∫ x in box n, b x) - (∫ x in box n, c x) - (∫ x in box n, d x) - (∫ x in box n, f x) - ∫ x in box n, g x := by
  have h1 : IntegrableOn (fun x => a x - b x) (box n) := ha.sub hb
  have h2 : IntegrableOn (fun x => a x - b x - c x) (box n) := h1.sub hc
  have h3 : IntegrableOn (fun x => a x - b x - c x - d x) (box n) := h2.sub hd
  have h4 : IntegrableOn (fun x => a x - b x - c x - d x - f x) (box n) := h3.sub hf
  rw [integral_sub h4 hg, integral_sub h3 hf, integral_sub h2 hd, integral_sub h1 hc, integral_sub ha hb]

/-! ### The two rates -/

section Rates

variable {nu G H R : ℝ} {e w r : Space 3 → Space 3} {π : Space 3 → ℝ}

/-- The time derivative of the difference `e`. -/
noncomputable def force (nu : ℝ) (e w r : Space 3 → Space 3) (π : Space 3 → ℝ) (x : Space 3) : Space 3 :=
  nu • Δ e x - gradient π x - adv w e x - adv e w x - adv e e x - r x

/-- **S3.** The rate of the steepness, below the threshold `16 ν²`. -/
theorem steepness_rate (hnu : 0 < nu) (he : ContDiff ℝ ∞ e) (hw : ContDiff ℝ ∞ w) (hr : Continuous r)
    (hπ : ContDiff ℝ ∞ π) (pe : IsOnePeriodic e) (pw : IsOnePeriodic w) (pπ : IsOnePeriodic π)
    (de : ∀ x, divergence e x = 0) (dw : ∀ x, divergence w x = 0) (hG : ∀ x, ‖fderiv ℝ w x‖ ≤ G)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ H) (hR : ∫ x in box 3, ‖r x‖ ^ 2 ≤ R) (hS : steepness e ≤ 16 * nu ^ 2) :
    -∫ x in box 3, inner ℝ (force nu e w r π x) (Δ e x) ≤
      2 * G * steepness e + H * ((∫ x in box 3, ‖e x‖ ^ 2) + steepness e) + R / nu := by
  have hL := laplacian_contDiff he
  have cL := hL.continuous
  have ce := he.continuous
  have cg := grad2_continuous he
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  have hH0 : 0 ≤ H := (norm_nonneg (fderiv ℝ (fderiv ℝ w) 0)).trans (hH 0)
  have c1 := (adv_contDiff hw he).continuous
  have c2 := (adv_contDiff he hw).continuous
  have c3 := (adv_contDiff he he).continuous
  have cπ := (gradient_contDiff hπ).continuous
  have hDk := fun k => D_contDiff he k
  set Q := ∫ x in box 3, ‖Δ e x‖ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => by positivity
  -- the pressure
  have iP : ∫ x in box 3, inner ℝ (gradient π x) (Δ e x) = 0 :=
    integral_box_pressure (hπ.of_le (by simp)) (hL.of_le (by simp)) pπ
      (fun x i => by rw [laplacian_eq he]; exact Finset.sum_congr rfl fun j _ => D_periodic (D_periodic pe j) j x i)
      (divergence_laplacian he de)
  -- transport by `w`
  have i1 : ∫ x in box 3, inner ℝ (adv w e x) (Δ e x) ≤ G * steepness e := by
    have cc : ∀ k, Continuous fun x => inner ℝ (adv (D k w) e x) (D k e x) := fun k =>
      (adv_contDiff (D_contDiff hw k) he).continuous.inner (hDk k).continuous
    have cs : Continuous fun x => ∑ k, inner ℝ (adv (D k w) e x) (D k e x) := continuous_finsetSum _ fun k _ => cc k
    rw [integral_adv_laplacian hw he pw pe dw, ← integral_finsetSum _ fun k _ => integrableOn_box (cc k),
      ← integral_neg, ← integral_grad2 he, ← integral_const_mul]
    exact integral_mono (integrableOn_box cs.neg) (integrableOn_box (cg.const_mul G)) fun x => form_le (hG x)
  -- `e` carries `w`
  have i2 : ∫ x in box 3, inner ℝ (adv e w x) (Δ e x) ≤
      G * steepness e + H * ((∫ x in box 3, ‖e x‖ ^ 2) + steepness e) := by
    have pA : IsOnePeriodic (adv e w) := fun x j => by simp only [adv, pw.fderiv x j, pe x j]
    have cc : ∀ k, Continuous fun x => inner ℝ (D k (adv e w) x) (D k e x) := fun k =>
      (D_contDiff (adv_contDiff he hw) k).continuous.inner (hDk k).continuous
    have cs : Continuous fun x => ∑ k, inner ℝ (D k (adv e w) x) (D k e x) := continuous_finsetSum _ fun k _ => cc k
    have g := green (adv_contDiff he hw) he pA pe
    rw [← integral_finsetSum _ fun k _ => integrableOn_box (cc k)] at g
    have g2 : ∫ x in box 3, inner ℝ (adv e w x) (Δ e x) = ∫ x in box 3, -∑ k, inner ℝ (D k (adv e w) x) (D k e x) := by
      rw [integral_neg]
      linarith
    have k0 : Continuous fun x => ‖e x‖ ^ 2 := by fun_prop
    have k1 : Continuous fun x => ‖e x‖ ^ 2 + grad2 e x := k0.add cg
    have k2 : Continuous fun x => G * grad2 e x + H * (‖e x‖ ^ 2 + grad2 e x) := (cg.const_mul G).add (k1.const_mul H)
    have g3 : ∫ x in box 3, (G * grad2 e x + H * (‖e x‖ ^ 2 + grad2 e x)) =
        G * steepness e + H * ((∫ x in box 3, ‖e x‖ ^ 2) + steepness e) := by
      rw [integral_add (integrableOn_box (cg.const_mul G)) (integrableOn_box (k1.const_mul H)), integral_const_mul,
        integral_const_mul, integral_add (integrableOn_box k0) (integrableOn_box cg), integral_grad2 he]
    rw [g2, ← g3]
    refine integral_mono (integrableOn_box cs.neg) (integrableOn_box k2) fun x => ?_
    have t : ∀ k, -inner ℝ (D k (adv e w) x) (D k e x) ≤
        G * ‖D k e x‖ ^ 2 + H * (‖e x‖ ^ 2 / 3 + ‖D k e x‖ ^ 2) := fun k => by
      rw [D_adv he hw k, inner_add_left]
      have a1 : -inner ℝ (adv e (D k w) x) (D k e x) ≤ (H * ‖e x‖) * ‖D k e x‖ :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (second_le hw (hH x) e k) (norm_nonneg _)))
      have a2 : -inner ℝ (adv (D k e) w x) (D k e x) ≤ (G * ‖D k e x‖) * ‖D k e x‖ :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((fderiv ℝ w x).le_of_opNorm_le (hG x) _) (norm_nonneg _)))
      have a3 : ‖e x‖ * ‖D k e x‖ ≤ ‖e x‖ ^ 2 / 3 + ‖D k e x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖e x‖ - 3 / 2 * ‖D k e x‖), sq_nonneg ‖D k e x‖]
      have a4 := mul_le_mul_of_nonneg_left a3 hH0
      linarith
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_le_sum fun k _ => t k).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, grad2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  -- `e` carries itself: a constant does nothing
  have i3 : ∫ x in box 3, inner ℝ (adv e e x) (Δ e x) ≤ 3 / 4 * nu * Q := by
    obtain ⟨c, hc⟩ := osc_sq_le he pe
    have hκ := mul_le_mul_of_nonneg_right osc_const_le hQ0
    let a : Space 3 → Space 3 := fun x => e x - c
    have ha : ContDiff ℝ ∞ a := he.sub contDiff_const
    have z : ∫ x in box 3, inner ℝ (adv (fun _ => c) e x) (Δ e x) = 0 := by
      rw [integral_adv_laplacian contDiff_const he (fun _ _ => rfl) pe fun x => by simp [divergence]]
      simp [adv, D]
    have d1 := (adv_contDiff ha he).continuous
    have d2 := (adv_contDiff (contDiff_const (c := c)) he).continuous
    have s : ∀ x, inner ℝ (adv e e x) (Δ e x) = inner ℝ (adv a e x) (Δ e x) + inner ℝ (adv (fun _ => c) e x) (Δ e x) :=
      fun x => by
        rw [← inner_add_left]
        simp only [adv, a, ← map_add, sub_add_cancel]
    simp only [s]
    rw [integral_add (integrableOn_box (d1.inner cL)) (integrableOn_box (d2.inner cL)), z, add_zero]
    have k1 : Continuous fun x => 9 / 256 * Q / (3 / 2 * nu) * grad2 e x := cg.const_mul _
    have k2 : Continuous fun x => 3 / 8 * nu * ‖Δ e x‖ ^ 2 := by fun_prop
    calc ∫ x in box 3, inner ℝ (adv a e x) (Δ e x) ≤
          ∫ x in box 3, (9 / 256 * Q / (3 / 2 * nu) * grad2 e x + 3 / 8 * nu * ‖Δ e x‖ ^ 2) := by
          refine integral_mono (integrableOn_box (d1.inner cL)) (integrableOn_box (k1.add k2)) fun x => ?_
          refine (young (c := 3 / 8 * nu) (by positivity)).trans (add_le_add ?_ le_rfl)
          have b1 := (norm_adv_sq_le a e x).trans
            (mul_le_mul_of_nonneg_right ((hc x).trans hκ) (grad2_nonneg e x))
          rw [show 4 * (3 / 8 * nu) = 3 / 2 * nu by ring, div_mul_eq_mul_div (9 / 256 * Q) (3 / 2 * nu)]
          exact div_le_div_of_nonneg_right b1 (by positivity)
      _ = 9 / 256 * Q / (3 / 2 * nu) * steepness e + 3 / 8 * nu * Q := by
          rw [integral_add (integrableOn_box k1) (integrableOn_box k2), integral_const_mul, integral_const_mul,
            integral_grad2 he]
      _ ≤ 9 / 256 * Q / (3 / 2 * nu) * (16 * nu ^ 2) + 3 / 8 * nu * Q := by gcongr
      _ = 3 / 4 * nu * Q := by field_simp; ring
  -- the residual
  have i4 : ∫ x in box 3, inner ℝ (r x) (Δ e x) ≤ R / nu + 1 / 4 * nu * Q := by
    have k1 : Continuous fun x => ‖r x‖ ^ 2 / nu := by fun_prop
    have k2 : Continuous fun x => 1 / 4 * nu * ‖Δ e x‖ ^ 2 := by fun_prop
    calc ∫ x in box 3, inner ℝ (r x) (Δ e x) ≤ ∫ x in box 3, (‖r x‖ ^ 2 / nu + 1 / 4 * nu * ‖Δ e x‖ ^ 2) := by
          refine integral_mono (integrableOn_box (hr.inner cL)) (integrableOn_box (k1.add k2)) fun x => ?_
          refine (young (c := 1 / 4 * nu) (by positivity)).trans_eq ?_
          rw [show 4 * (1 / 4 * nu) = nu by ring]
      _ = (∫ x in box 3, ‖r x‖ ^ 2) / nu + 1 / 4 * nu * Q := by
          rw [integral_add (integrableOn_box k1) (integrableOn_box k2), integral_div, integral_const_mul]
      _ ≤ _ := by gcongr
  -- together
  have j0 : IntegrableOn (fun x => nu * ‖Δ e x‖ ^ 2) (box 3) := integrableOn_box (by fun_prop)
  have jP : IntegrableOn (fun x => inner ℝ (gradient π x) (Δ e x)) (box 3) := integrableOn_box (cπ.inner cL)
  have j1 : IntegrableOn (fun x => inner ℝ (adv w e x) (Δ e x)) (box 3) := integrableOn_box (c1.inner cL)
  have j2 : IntegrableOn (fun x => inner ℝ (adv e w x) (Δ e x)) (box 3) := integrableOn_box (c2.inner cL)
  have j3 : IntegrableOn (fun x => inner ℝ (adv e e x) (Δ e x)) (box 3) := integrableOn_box (c3.inner cL)
  have j4 : IntegrableOn (fun x => inner ℝ (r x) (Δ e x)) (box 3) := integrableOn_box (hr.inner cL)
  have total : ∫ x in box 3, inner ℝ (force nu e w r π x) (Δ e x) = nu * Q - 0 -
      (∫ x in box 3, inner ℝ (adv w e x) (Δ e x)) -
      (∫ x in box 3, inner ℝ (adv e w x) (Δ e x)) - (∫ x in box 3, inner ℝ (adv e e x) (Δ e x)) -
      ∫ x in box 3, inner ℝ (r x) (Δ e x) := by
    rw [← iP, hQ, ← integral_const_mul, ← integral_sub₆ j0 jP j1 j2 j3 j4]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [force, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [total]
  linarith

/-- **S4.** The rate of the energy. -/
theorem energy_rate (hnu : 0 < nu) (he : ContDiff ℝ ∞ e) (hw : ContDiff ℝ ∞ w) (hr : Continuous r)
    (hπ : ContDiff ℝ ∞ π) (pe : IsOnePeriodic e) (pw : IsOnePeriodic w) (pπ : IsOnePeriodic π)
    (de : ∀ x, divergence e x = 0) (dw : ∀ x, divergence w x = 0) (hG : ∀ x, ‖fderiv ℝ w x‖ ≤ G)
    (hR : ∫ x in box 3, ‖r x‖ ^ 2 ≤ R) :
    2 * ∫ x in box 3, inner ℝ (force nu e w r π x) (e x) ≤ (2 * G + nu) * (∫ x in box 3, ‖e x‖ ^ 2) + R / nu := by
  have cL := (laplacian_contDiff he).continuous
  have ce := he.continuous
  have c1 := (adv_contDiff hw he).continuous
  have c2 := (adv_contDiff he hw).continuous
  have c3 := (adv_contDiff he he).continuous
  have cπ := (gradient_contDiff hπ).continuous
  have iL := integral_box_viscous (he.of_le (by simp)) pe
  have iP : ∫ x in box 3, inner ℝ (gradient π x) (e x) = 0 :=
    integral_box_pressure (hπ.of_le (by simp)) (he.of_le (by simp)) pπ pe de
  have i1 : ∫ x in box 3, inner ℝ (adv w e x) (e x) = 0 :=
    integral_box_transport (hw.of_le (by simp)) (he.of_le (by simp)) pw pe dw
  have i3 : ∫ x in box 3, inner ℝ (adv e e x) (e x) = 0 :=
    integral_box_transport (he.of_le (by simp)) (he.of_le (by simp)) pe pe de
  have i2 : -(∫ x in box 3, inner ℝ (adv e w x) (e x)) ≤ G * ∫ x in box 3, ‖e x‖ ^ 2 := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono (integrableOn_box (c2.inner ce).neg) (integrableOn_box (by fun_prop)) fun x => ?_
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    refine (mul_le_mul_of_nonneg_right ((fderiv ℝ w x).le_of_opNorm_le (hG x) _) (norm_nonneg _)).trans_eq ?_
    ring
  have i4 : -(∫ x in box 3, inner ℝ (r x) (e x)) ≤ R / (2 * nu) + nu / 2 * ∫ x in box 3, ‖e x‖ ^ 2 := by
    have k1 : Continuous fun x => ‖r x‖ ^ 2 / (2 * nu) := by fun_prop
    have k2 : Continuous fun x => nu / 2 * ‖e x‖ ^ 2 := by fun_prop
    rw [← integral_neg]
    calc ∫ x in box 3, -inner ℝ (r x) (e x) ≤ ∫ x in box 3, (‖r x‖ ^ 2 / (2 * nu) + nu / 2 * ‖e x‖ ^ 2) := by
          refine integral_mono (integrableOn_box (hr.inner ce).neg) (integrableOn_box (k1.add k2)) fun x => ?_
          have h := young (a := -r x) (b := e x) (c := nu / 2) (by positivity)
          rw [inner_neg_left, norm_neg, show 4 * (nu / 2) = 2 * nu by ring] at h
          exact h
      _ = (∫ x in box 3, ‖r x‖ ^ 2) / (2 * nu) + nu / 2 * ∫ x in box 3, ‖e x‖ ^ 2 := by
          rw [integral_add (integrableOn_box k1) (integrableOn_box k2), integral_div, integral_const_mul]
      _ ≤ _ := by gcongr
  have j0 : IntegrableOn (fun x => nu * inner ℝ (Δ e x) (e x)) (box 3) :=
    integrableOn_box ((cL.inner ce).const_mul nu)
  have jP : IntegrableOn (fun x => inner ℝ (gradient π x) (e x)) (box 3) := integrableOn_box (cπ.inner ce)
  have j1 : IntegrableOn (fun x => inner ℝ (adv w e x) (e x)) (box 3) := integrableOn_box (c1.inner ce)
  have j2 : IntegrableOn (fun x => inner ℝ (adv e w x) (e x)) (box 3) := integrableOn_box (c2.inner ce)
  have j3 : IntegrableOn (fun x => inner ℝ (adv e e x) (e x)) (box 3) := integrableOn_box (c3.inner ce)
  have j4 : IntegrableOn (fun x => inner ℝ (r x) (e x)) (box 3) := integrableOn_box (hr.inner ce)
  have total : ∫ x in box 3, inner ℝ (force nu e w r π x) (e x) = nu * (∫ x in box 3, inner ℝ (Δ e x) (e x)) -
      (∫ x in box 3, inner ℝ (gradient π x) (e x)) - (∫ x in box 3, inner ℝ (adv w e x) (e x)) -
      (∫ x in box 3, inner ℝ (adv e w x) (e x)) - (∫ x in box 3, inner ℝ (adv e e x) (e x)) -
      ∫ x in box 3, inner ℝ (r x) (e x) := by
    rw [← integral_const_mul, ← integral_sub₆ j0 jP j1 j2 j3 j4]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [force, inner_sub_left, real_inner_smul_left]
  have hn := mul_nonpos_of_nonneg_of_nonpos hnu.le iL
  have e2 : 2 * (R / (2 * nu)) = R / nu := by field_simp
  rw [total, iP, i1, i3]
  linarith

/-- **Both rates together.** -/
theorem total_rate (hnu : 0 < nu) (he : ContDiff ℝ ∞ e) (hw : ContDiff ℝ ∞ w) (hr : Continuous r)
    (hπ : ContDiff ℝ ∞ π) (pe : IsOnePeriodic e) (pw : IsOnePeriodic w) (pπ : IsOnePeriodic π)
    (de : ∀ x, divergence e x = 0) (dw : ∀ x, divergence w x = 0) (hG : ∀ x, ‖fderiv ℝ w x‖ ≤ G)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ H) (hR : ∫ x in box 3, ‖r x‖ ^ 2 ≤ R) (hS : steepness e ≤ 16 * nu ^ 2) :
    2 * (∫ x in box 3, inner ℝ (force nu e w r π x) (e x)) - 2 * (∫ x in box 3, inner ℝ (force nu e w r π x) (Δ e x)) ≤
      (4 * G + 2 * H + nu) * ((∫ x in box 3, ‖e x‖ ^ 2) + steepness e) + 3 * R / nu := by
  have h1 := steepness_rate hnu he hw hr hπ pe pw pπ de dw hG hH hR hS
  have h2 := energy_rate hnu he hw hr hπ pe pw pπ de dw hG hR
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  have h3 : 0 ≤ G * ∫ x in box 3, ‖e x‖ ^ 2 := mul_nonneg hG0 (integral_nonneg fun x => by positivity)
  have h4 : 0 ≤ nu * steepness e := mul_nonneg hnu.le (steepness_nonneg e)
  have h5 : 3 * R / nu = 3 * (R / nu) := by ring
  rw [h5]
  linarith

end Rates

end LeanBoard.Certificate
