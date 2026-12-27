import LeanBoard.BKM.Calculus
import LeanBoard.NS3D.InitialH1
import LeanBoard.NS3D.LocalH1

/-!
# A periodic function in space with a Laplacian in the square mean is Hölder continuous

With exponent 1/4, from the Fourier series: `∑ (1 + |k|²)^(-7/4)` converges in space. The power `‖h‖^(1/4)` is written
as `√√‖h‖`. Second part of `K1` in `plan/bkm.md`.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D LeanBoard.NS3D.FourierBridge3
open scoped ContDiff

namespace LeanBoard.BKM

/-- `partialDeriv3` of a real function is `D`. -/
lemma partialDeriv3_ofReal {g : Space 3 → ℝ} (hg : ContDiff ℝ ∞ g) (j : Fin 3) :
    partialDeriv3 j (fun x => (g x : ℂ)) = fun x => ((D j g x : ℝ) : ℂ) :=
  funext fun x => D_clm Complex.ofRealCLM hg j x

lemma lap3_ofReal {g : Space 3 → ℝ} (hg : ContDiff ℝ ∞ g) :
    lap3 (fun x => (g x : ℂ)) = fun x => ((∑ l, D l (D l g) x : ℝ) : ℂ) := funext fun x => by
  rw [lap3, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [partialDeriv3_ofReal hg, partialDeriv3_ofReal (D_contDiff hg l)]

private lemma min_le_root {s : ℝ} (hs : 0 ≤ s) : min 2 s ≤ 2 * √√s := by
  rcases le_total s 1 with h | h
  · have h1 : s ≤ √s := Real.le_sqrt_of_sq_le (by nlinarith)
    have h2 : √s ≤ √√s := Real.le_sqrt_of_sq_le (by
      have := Real.sqrt_le_one.2 h
      nlinarith [Real.sqrt_nonneg s])
    exact (min_le_right _ _).trans (by linarith [Real.sqrt_nonneg √s])
  · have h1 : 1 ≤ √√s := Real.one_le_sqrt.2 (Real.one_le_sqrt.2 h)
    exact (min_le_left _ _).trans (by linarith)

/-- The term `k` of the series: `b = |ĝ(k)|`, `d = |(Δg)^(k)|`, `s` the change of the phase. -/
private lemma term_le {q b d H s : ℝ} (hq : q = 0 ∨ 1 ≤ q) (hb : 0 ≤ b) (hd : d = (2 * Real.pi) ^ 2 * q * b)
    (hH : 0 ≤ H) (hs0 : 0 ≤ s) (hs : s ≤ 2 * Real.pi * (√q * H)) :
    b * min 2 s ≤ √√H * (d ^ 2 + (1 + q) ^ (-(7 / 4 : ℝ))) := by
  rcases hq with rfl | hq
  · have : s = 0 := le_antisymm (by simpa using hs) hs0
    rw [this, min_eq_right (by norm_num), mul_zero]
    positivity
  set w := 1 + q with hw
  have hw0 : 0 < w := by linarith
  set a := w ^ (1 / 8 : ℝ) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hw0 _
  have a8 : a ^ 8 = w := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le]
    norm_num
  have a14 : w ^ (-(7 / 4 : ℝ)) = ((a ^ 7)⁻¹) ^ 2 := by
    rw [Real.rpow_neg hw0.le, inv_pow, ← pow_mul, ha, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le]
    norm_num
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have hr : √q ≤ a ^ 4 := Real.sqrt_le_iff.2 ⟨by positivity, by rw [← pow_mul, a8]; linarith⟩
  have hs1 : s ≤ (4 * a ^ 2) ^ 2 * H := by
    refine hs.trans ?_
    have : 2 * Real.pi * √q ≤ 16 * a ^ 4 := by
      refine (mul_le_mul (by linarith : 2 * Real.pi ≤ 8) hr (Real.sqrt_nonneg _) (by norm_num)).trans ?_
      nlinarith [pow_pos ha0 4]
    calc 2 * Real.pi * (√q * H) = 2 * Real.pi * √q * H := by ring
      _ ≤ 16 * a ^ 4 * H := mul_le_mul_of_nonneg_right this hH
      _ = _ := by ring
  have hs2 : √√s ≤ 2 * a * √√H := by
    calc √√s ≤ √√((4 * a ^ 2) ^ 2 * H) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hs1)
      _ = √((2 * a) ^ 2 * √H) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          congr 1
          ring
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hd2 : 2 * a ^ 8 * b ≤ d := by
    rw [hd, a8]
    refine mul_le_mul_of_nonneg_right ?_ hb
    nlinarith [mul_le_mul hpi.le hpi.le (by norm_num) Real.pi_pos.le]
  have hH2 := Real.sqrt_nonneg √H
  calc b * min 2 s ≤ b * (2 * (2 * a * √√H)) :=
        mul_le_mul_of_nonneg_left ((min_le_root hs0).trans (by linarith)) hb
    _ = √√H * (2 * (2 * a ^ 8 * b) * (a ^ 7)⁻¹) := by
        field_simp
    _ ≤ √√H * (2 * d * (a ^ 7)⁻¹) := by gcongr
    _ ≤ √√H * (d ^ 2 + (1 + q) ^ (-(7 / 4 : ℝ))) := by
        rw [← hw, a14]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (d - (a ^ 7)⁻¹)]) hH2

/-- **Hölder continuity** with exponent 1/4 from the square mean of the Laplacian. -/
theorem holder : ∃ C : ℝ, 0 < C ∧ ∀ g : Space 3 → ℝ, ContDiff ℝ ∞ g → IsOnePeriodic g → ∀ x h : Space 3,
    |g (x + h) - g x| ≤ C * (1 + ∫ y in box 3, (∑ l, D l (D l g) y) ^ 2) * √√‖h‖ := by
  have hS : Summable fun k : Freq3 => sobolevWeight3 k ^ (-(7 / 4 : ℝ)) := summable_sobolevWeight3_rpow (by norm_num)
  set S := ∑' k : Freq3, sobolevWeight3 k ^ (-(7 / 4 : ℝ)) with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun k => Real.rpow_nonneg (sobolevWeight3_pos k).le _
  refine ⟨1 + S, by linarith, fun g hg hp x h => ?_⟩
  let G : Space 3 → ℂ := fun x => (g x : ℂ)
  have hG : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hg
  have hGp : IsOnePeriodic G := fun x j => by simp [G, hp x j]
  have hP := hasSum_sq_fourierCoeff3D (lap3_contDiff hG).continuous (lap3_periodic hGp)
  have hI : ∫ y in box 3, ‖lap3 G y‖ ^ 2 = ∫ y in box 3, (∑ l, D l (D l g) y) ^ 2 := by
    simp only [G, lap3_ofReal hg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hI] at hP
  set I := ∫ y in box 3, (∑ l, D l (D l g) y) ^ 2 with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun y => sq_nonneg _
  let e : Freq3 → Space 3 → ℂ := fun k x => Complex.exp (2 * Real.pi * Complex.I *
    ((k 0 : ℂ) * (x 0 : ℂ) + (k 1 : ℂ) * (x 1 : ℂ) + (k 2 : ℂ) * (x 2 : ℂ)))
  have hsum : HasSum (fun k => fourierCoeff3D G k * e k (x + h) - fourierCoeff3D G k * e k x) (G (x + h) - G x) :=
    (hasSum_fourier3_of_smooth_periodic hG hGp (x + h)).sub (hasSum_fourier3_of_smooth_periodic hG hGp x)
  have hterm : ∀ k, ‖fourierCoeff3D G k * e k (x + h) - fourierCoeff3D G k * e k x‖ ≤
      √√‖h‖ * (‖fourierCoeff3D (lap3 G) k‖ ^ 2 + sobolevWeight3 k ^ (-(7 / 4 : ℝ))) := fun k => by
    let θ : Space 3 → ℝ := fun x => 2 * Real.pi * ((k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1 + (k 2 : ℝ) * x 2)
    have he : ∀ x, e k x = Complex.exp (Complex.I * (θ x : ℝ)) := fun x => by
      simp only [e, θ]
      congr 1
      push_cast
      ring
    have h1 : e k (x + h) - e k x = e k x * (Complex.exp (Complex.I * (θ h : ℝ)) - 1) := by
      rw [he, he, mul_sub, ← Complex.exp_add, mul_one]
      congr 2
      simp only [θ, PiLp.add_apply]
      push_cast
      ring
    have n1 : ∀ s : ℝ, ‖Complex.exp (Complex.I * (s : ℝ))‖ = 1 := fun s => by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖e k (x + h) - e k x‖ ≤ min 2 |θ h| := by
      rw [h1, norm_mul, he, n1, one_mul]
      refine le_min ?_ ?_
      · refine (norm_sub_le _ _).trans ?_
        rw [n1, norm_one]
        norm_num
      · simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ h)
    have hθ : |θ h| ≤ 2 * Real.pi * (√(freqNormSq3 k) * ‖h‖) := by
      simp only [θ]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul (freqNormSq3_nonneg k)]
      refine Real.abs_le_sqrt ?_
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, freqNormSq3]
      nlinarith [sq_nonneg ((k 0 : ℝ) * h 1 - k 1 * h 0), sq_nonneg ((k 0 : ℝ) * h 2 - k 2 * h 0),
        sq_nonneg ((k 1 : ℝ) * h 2 - k 2 * h 1)]
    have hq : freqNormSq3 k = 0 ∨ 1 ≤ freqNormSq3 k := by
      have hc : freqNormSq3 k = ((k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 : ℤ) : ℝ) := by simp [freqNormSq3]
      have h0 : 0 ≤ k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by positivity
      rcases h0.eq_or_lt with h | h
      · left
        rw [hc, ← h, Int.cast_zero]
      · right
        rw [hc]
        exact_mod_cast h
    have hdk : ‖fourierCoeff3D (lap3 G) k‖ = (2 * Real.pi) ^ 2 * freqNormSq3 k * ‖fourierCoeff3D G k‖ := by
      rw [fourierCoeff3D_lap3 hG hGp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (mul_nonneg (by positivity) (freqNormSq3_nonneg k))]
    rw [← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans
      (term_le hq (norm_nonneg _) hdk (norm_nonneg h) (abs_nonneg _) hθ)
  have hB := (hP.add hS.hasSum).mul_left √√‖h‖
  have h3 := hsum.norm_le_of_bounded hB hterm
  have h4 : ‖G (x + h) - G x‖ = |g (x + h) - g x| := by
    simp only [G]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [h4] at h3
  refine h3.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [← hSdef]
  nlinarith

end LeanBoard.BKM
