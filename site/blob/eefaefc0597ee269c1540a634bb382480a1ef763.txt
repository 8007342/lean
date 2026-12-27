import LeanBoard.BKM.LogBound
import LeanBoard.Proofs.PeriodicUniqueness.Pressure

/-!
# Rules for the curl of a periodic flow

The curl has no divergence, `curl curl u = -Δu` for a flow without divergence, the curl moves from one factor of an
integral to the other, and `(u · ∇)u` differs from a gradient by a field at right angles to the spin.
-/

open Set MeasureTheory ClayNavierStokes LeanBoard.BKM
open scoped ContDiff Laplacian

namespace LeanBoard.Helicity

variable {u w : Space 3 → Space 3}

private lemma comp_smooth (hu : ContDiff ℝ ∞ u) (a : Fin 3) : ContDiff ℝ ∞ fun x => u x a :=
  (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp hu

private lemma curl_eq (hu : ContDiff ℝ ∞ u) :
    (fun x => curl u x 0) = (fun x => D 1 (fun y => u y 2) x - D 2 (fun y => u y 1) x) ∧
    (fun x => curl u x 1) = (fun x => D 2 (fun y => u y 0) x - D 0 (fun y => u y 2) x) ∧
    (fun x => curl u x 2) = (fun x => D 0 (fun y => u y 1) x - D 1 (fun y => u y 0) x) :=
  ⟨funext fun x => (curl_apply hu x).1, funext fun x => (curl_apply hu x).2.1, funext fun x => (curl_apply hu x).2.2⟩

theorem curl_contDiff (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (curl u) := contDiff_euclidean.2 fun a => by
  have h := fun i a => D_contDiff (comp_smooth hu a) i
  obtain ⟨e0, e1, e2⟩ := curl_eq hu
  fin_cases a
  · exact e0 ▸ (h 1 2).sub (h 2 1)
  · exact e1 ▸ (h 2 0).sub (h 0 2)
  · exact e2 ▸ (h 0 1).sub (h 1 0)

theorem curl_periodic (hu : IsOnePeriodic u) : IsOnePeriodic (curl u) := fun x i => by
  simp only [curl, hu.fderiv x i]

/-- The curl has no divergence. -/
theorem divergence_curl (hu : ContDiff ℝ ∞ u) (x : Space 3) : divergence (curl u) x = 0 := by
  have h := comp_smooth hu
  have hD := fun i a => D_contDiff (h a) i
  have k : ∀ i j a, D i (D j fun y => u y a) x = D j (D i fun y => u y a) x := fun i j a =>
    congrFun (D_comm (h a) i j) x
  obtain ⟨e0, e1, e2⟩ := curl_eq hu
  rw [divergence_eq, Fin.sum_univ_three, ← D_apply (curl_contDiff hu), ← D_apply (curl_contDiff hu),
    ← D_apply (curl_contDiff hu), e0, e1, e2, D_sub (hD 1 2) (hD 2 1), D_sub (hD 2 0) (hD 0 2), D_sub (hD 0 1) (hD 1 0)]
  simp only
  rw [k 1 0 2, k 2 0 1, k 2 1 0]
  ring

/-- `curl curl u = -Δu` for a flow without divergence. -/
theorem curl_curl (hu : ContDiff ℝ ∞ u) (hdiv : ∀ x, divergence u x = 0) (x : Space 3) :
    curl (curl u) x = -Δ u x := by
  have h := comp_smooth hu
  have hD := fun i a => D_contDiff (h a) i
  have k : ∀ i j a, D i (D j fun y => u y a) x = D j (D i fun y => u y a) x := fun i j a =>
    congrFun (D_comm (h a) i j) x
  -- the divergence, differentiated
  have hd : ∀ i, D i (D 0 fun y => u y 0) x + D i (D 1 fun y => u y 1) x + D i (D 2 fun y => u y 2) x = 0 := fun i => by
    have h1 : (fun x => D 0 (fun y => u y 0) x + D 1 (fun y => u y 1) x + D 2 (fun y => u y 2) x) = fun _ => 0 :=
      funext fun x => by
        have := hdiv x
        rw [divergence_eq, Fin.sum_univ_three] at this
        simpa only [D_apply hu] using this
    have h2 : D i (fun x => D 0 (fun y => u y 0) x + D 1 (fun y => u y 1) x + D 2 (fun y => u y 2) x) x = 0 := by
      rw [h1]
      simp [D]
    rwa [D_add ((hD 0 0).add (hD 1 1)) (hD 2 2), D_add (hD 0 0) (hD 1 1)] at h2
  have hL : ∀ a, Δ u x a = D 0 (D 0 fun y => u y a) x + D 1 (D 1 fun y => u y a) x + D 2 (D 2 fun y => u y a) x :=
    fun a => by
      have e : ∀ i, D i (D i u) x a = D i (D i fun y => u y a) x := fun i => by
        rw [funext fun x => D_apply hu i a x, D_apply (D_contDiff hu i)]
      rw [laplacian_eq hu, ← e, ← e, ← e]
      simp only [Fin.sum_univ_three]
      rfl
  obtain ⟨e0, e1, e2⟩ := curl_eq hu
  obtain ⟨c0, c1, c2⟩ := curl_apply (curl_contDiff hu) x
  rw [e1, e2, D_sub (hD 0 1) (hD 1 0), D_sub (hD 2 0) (hD 0 2)] at c0
  rw [e0, e2, D_sub (hD 1 2) (hD 2 1), D_sub (hD 0 1) (hD 1 0)] at c1
  rw [e0, e1, D_sub (hD 2 0) (hD 0 2), D_sub (hD 1 2) (hD 2 1)] at c2
  ext a
  change _ = -(Δ u x a)
  rw [hL]
  fin_cases a
  · refine c0.trans ?_
    simp only [Fin.zero_eta]
    linarith [hd 0, k 0 1 1, k 0 2 2]
  · refine c1.trans ?_
    simp only [Fin.mk_one]
    linarith [hd 1, k 1 0 0, k 1 2 2]
  · refine c2.trans ?_
    simp only [Fin.reduceFinMk]
    linarith [hd 2, k 2 0 0, k 2 1 1]

private lemma D_mul {f g : Space 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Space 3) :
    D i (fun y => f y * g y) x = f x * D i g x + g x * D i f x :=
  congrArg (fun A => A (EuclideanSpace.single i 1))
    ((hf.differentiable (by simp) x).hasFDerivAt.mul (hg.differentiable (by simp) x).hasFDerivAt).fderiv

private lemma inner_three (a b : Space 3) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The curl moves from one factor to the other: `∫ curl u · w = ∫ u · curl w`. -/
theorem integral_curl_inner (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hup : IsOnePeriodic u)
    (hwp : IsOnePeriodic w) :
    ∫ x in box 3, inner ℝ (curl u x) (w x) = ∫ x in box 3, inner ℝ (u x) (curl w x) := by
  have h := comp_smooth hu
  have k := comp_smooth hw
  -- the components of `u × w`
  have hc : ∀ a b, ContDiff ℝ ∞ fun x => u x a * w x b - u x b * w x a := fun a b =>
    ((h a).mul (k b)).sub ((h b).mul (k a))
  have hz : ∀ i a b, ∫ x in box 3, D i (fun x => u x a * w x b - u x b * w x a) x = 0 := fun i a b =>
    integral_box_fderiv ((hc a b).of_le (by simp)) (fun x j => by simp only [hup x j, hwp x j]) i
  have hi : ∀ i a b, IntegrableOn (fun x => D i (fun x => u x a * w x b - u x b * w x a) x) (box 3) := fun i a b =>
    integrableOn_box (D_contDiff (hc a b) i).continuous
  have hD : ∀ i a b x, D i (fun x => u x a * w x b - u x b * w x a) x =
      (u x a * D i (fun y => w y b) x + w x b * D i (fun y => u y a) x) -
        (u x b * D i (fun y => w y a) x + w x a * D i (fun y => u y b) x) := fun i a b x => by
    rw [D_sub ((h a).mul (k b)) ((h b).mul (k a))]
    simp only
    rw [D_mul (h a) (k b), D_mul (h b) (k a)]
  have hcu := (curl_contDiff hu).continuous
  have hcw := (curl_contDiff hw).continuous
  have hu' := hu.continuous
  have hw' := hw.continuous
  have i1 : IntegrableOn (fun x => inner ℝ (curl u x) (w x)) (box 3) := integrableOn_box (by fun_prop)
  have i2 : IntegrableOn (fun x => inner ℝ (u x) (curl w x)) (box 3) := integrableOn_box (by fun_prop)
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  calc _ = ∫ x in box 3, (D 0 (fun x => u x 1 * w x 2 - u x 2 * w x 1) x +
        D 1 (fun x => u x 2 * w x 0 - u x 0 * w x 2) x +
        D 2 (fun x => u x 0 * w x 1 - u x 1 * w x 0) x) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        obtain ⟨a0, a1, a2⟩ := curl_apply hu x
        obtain ⟨b0, b1, b2⟩ := curl_apply hw x
        simp only [inner_three, a0, a1, a2, b0, b1, b2, hD]
        ring
    _ = 0 := by
        have i3 : IntegrableOn (fun x => D 0 (fun x => u x 1 * w x 2 - u x 2 * w x 1) x +
          D 1 (fun x => u x 2 * w x 0 - u x 0 * w x 2) x) (box 3) := (hi 0 1 2).add (hi 1 2 0)
        rw [integral_add i3 (hi 2 0 1), integral_add (hi 0 1 2) (hi 1 2 0), hz, hz, hz]
        simp

/-- The transport does no work on the spin: `∫ (u · ∇)u · curl u = 0`. For `(u · ∇)u` is the gradient of `|u|²/2` and a
field at right angles to `curl u`. -/
theorem integral_adv_curl (hu : ContDiff ℝ ∞ u) (hup : IsOnePeriodic u) :
    ∫ x in box 3, inner ℝ (adv u u x) (curl u x) = 0 := by
  have h := comp_smooth hu
  let q : Space 3 → ℝ := fun x => u x 0 * u x 0 + u x 1 * u x 1 + u x 2 * u x 2
  have hm := fun a => (h a).mul (h a)
  have hq : ContDiff ℝ ∞ q := ((hm 0).add (hm 1)).add (hm 2)
  have hqp : IsOnePeriodic q := fun x j => by simp only [q, hup x j]
  have hDq : ∀ i x, D i q x = 2 * (u x 0 * D i (fun y => u y 0) x + u x 1 * D i (fun y => u y 1) x +
      u x 2 * D i (fun y => u y 2) x) := fun i x => by
    rw [D_add ((hm 0).add (hm 1)) (hm 2), D_add (hm 0) (hm 1)]
    simp only
    rw [D_mul (h 0) (h 0), D_mul (h 1) (h 1), D_mul (h 2) (h 2)]
    ring
  have hA : ∀ a x, adv u u x a = u x 0 * D 0 (fun y => u y a) x + u x 1 * D 1 (fun y => u y a) x +
      u x 2 * D 2 (fun y => u y a) x := fun a x => by
    rw [adv, fderiv_eq_sum, Fin.sum_univ_three, D_apply hu, D_apply hu, D_apply hu]
    rfl
  have key : ∀ x, inner ℝ (adv u u x) (curl u x) = 1 / 2 * inner ℝ (gradient q x) (curl u x) := fun x => by
    obtain ⟨a0, a1, a2⟩ := curl_apply hu x
    simp only [inner_three, gradient_apply, hA, hDq, a0, a1, a2]
    ring
  simp only [key]
  rw [integral_const_mul, integral_box_pressure (hq.of_le (by simp)) ((curl_contDiff hu).of_le (by simp)) hqp
    (curl_periodic hup) (divergence_curl hu), mul_zero]

end LeanBoard.Helicity
