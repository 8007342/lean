import Mathlib
import LeanBoard.BKM.Calculus
import LeanBoard.NS3D.InitialH1
import LeanBoard.NS3D.SlowModes

/-!
# `S1`: in space the Laplacian bounds the distance to a constant

`‖u x - c‖² ≤ 52 / (2π)⁴ · ∫ ‖Δu‖²` for a smooth periodic field and one constant `c` (its mean). By Fourier series:
the coefficient of `Δu` at `k` is `-(2π)² |k|²` times that of `u`, and `∑_{k ≠ 0} |k|⁻⁴ ≤ 52`.
Plan: `plan/certificate.md`.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D LeanBoard.NS3D.FourierBridge3 LeanBoard.BKM
open scoped ContDiff Laplacian

namespace LeanBoard.Certificate

private lemma subset_freqBox3 (s : Finset Freq3) : ∃ N, s ⊆ freqBox3 N := by
  refine ⟨s.sup fun k => Finset.univ.sup fun i => (k i).natAbs, fun k hk => ?_⟩
  simp only [freqBox3, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h1 : (k i).natAbs ≤ Finset.univ.sup fun i => (k i).natAbs :=
    Finset.le_sup (f := fun i => (k i).natAbs) (Finset.mem_univ i)
  have h2 := h1.trans (Finset.le_sup (f := fun k : Freq3 => Finset.univ.sup fun i => (k i).natAbs) hk)
  omega

private lemma norm_wave (k : Freq3) (x : Space 3) : ‖Complex.exp (2 * Real.pi * Complex.I *
    ((k 0 : ℂ) * (x 0 : ℂ) + (k 1 : ℂ) * (x 1 : ℂ) + (k 2 : ℂ) * (x 2 : ℂ)))‖ = 1 := by
  have e : 2 * Real.pi * Complex.I * ((k 0 : ℂ) * (x 0 : ℂ) + (k 1 : ℂ) * (x 1 : ℂ) + (k 2 : ℂ) * (x 2 : ℂ)) =
      ((2 * Real.pi * (k 0 * x 0 + k 1 * x 1 + k 2 * x 2) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

/-- The bound for one complex function. -/
private lemma osc_scalar {g : Space 3 → ℂ} (hg : ContDiff ℝ ∞ g) (hp : IsOnePeriodic g) (x : Space 3) :
    ‖g x - fourierCoeff3D g 0‖ ^ 2 ≤ 52 / (2 * Real.pi) ^ 4 * ∫ y in box 3, ‖lap3 g y‖ ^ 2 := by
  set I := ∫ y in box 3, ‖lap3 g y‖ ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun y => by positivity
  have hP := hasSum_sq_fourierCoeff3D (lap3_contDiff hg).continuous (lap3_periodic hp)
  have hS := (hasSum_fourier3_of_smooth_periodic hg hp x).sub (hasSum_ite_eq (0 : Freq3) (fourierCoeff3D g 0))
  refine le_of_tendsto (hS.norm.pow 2) (.of_forall fun s => ?_)
  -- a finite part of the series
  obtain ⟨N, hN⟩ := subset_freqBox3 s
  have hterm : ∀ k ∈ s, ‖fourierCoeff3D g k * Complex.exp (2 * Real.pi * Complex.I *
      ((k 0 : ℂ) * (x 0 : ℂ) + (k 1 : ℂ) * (x 1 : ℂ) + (k 2 : ℂ) * (x 2 : ℂ))) -
      (if k = 0 then fourierCoeff3D g 0 else 0)‖ ≤
      (if k = 0 then 0 else (freqNormSq3 k)⁻¹) * (((2 * Real.pi) ^ 2)⁻¹ * ‖fourierCoeff3D (lap3 g) k‖) := fun k _ => by
    by_cases hk : k = 0
    · subst hk
      simp
    · have h0 := freqNormSq3_ne_zero hk
      have h1 := freqNormSq3_nonneg k
      rw [ite_eq_right hk, ite_eq_right hk, sub_zero, norm_mul, norm_wave, fourierCoeff3D_lap3 hg hp, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      refine le_of_eq ?_
      field_simp
  have h1 : (∑ k ∈ s, (if k = 0 then 0 else (freqNormSq3 k)⁻¹) ^ 2) ≤ 52 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => sq_nonneg _).trans ?_
    refine le_trans (le_of_eq ?_) (sum_inv_freqNormSq3_sq_le N)
    rw [← Finset.sum_erase (a := 0) _ (by simp)]
    exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk), inv_pow]
  have h2 : ∑ k ∈ s, (((2 * Real.pi) ^ 2)⁻¹ * ‖fourierCoeff3D (lap3 g) k‖) ^ 2 ≤ ((2 * Real.pi) ^ 4)⁻¹ * I := by
    simp only [mul_pow, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_le_hasSum s (fun _ _ => sq_nonneg _) hP) (by positivity)).trans_eq ?_
    congr 1
    ring
  have h3 := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  refine (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans_eq ?_
  ring

/-- **S1.** A smooth periodic field in space is close to a constant, at every point, if its Laplacian is small in the
square mean. -/
theorem osc_sq_le {u : Space 3 → Space 3} (hu : ContDiff ℝ ∞ u) (hp : IsOnePeriodic u) :
    ∃ c : Space 3, ∀ x, ‖u x - c‖ ^ 2 ≤ 52 / (2 * Real.pi) ^ 4 * ∫ y in box 3, ‖Δ u y‖ ^ 2 := by
  let L : Fin 3 → Space 3 →L[ℝ] ℂ := fun b => Complex.ofRealCLM.comp (EuclideanSpace.proj b)
  let g : Fin 3 → Space 3 → ℂ := fun b x => L b (u x)
  have hg : ∀ b, ContDiff ℝ ∞ (g b) := fun b => (L b).contDiff.comp hu
  have hgp : ∀ b, IsOnePeriodic (g b) := fun b x i => congrArg (L b) (hp x i)
  have hl : ∀ b y, lap3 (g b) y = ((Δ u y b : ℝ) : ℂ) := fun b y => by
    have h1 : ∀ j, partialDeriv3 j (g b) = fun x => L b (D j u x) := fun j => funext fun x => D_clm (L b) hu j x
    have h2 : ∀ j x, partialDeriv3 j (partialDeriv3 j (g b)) x = L b (D j (D j u) x) := fun j x => by
      rw [h1]
      exact D_clm (L b) (D_contDiff hu j) j x
    rw [lap3, laplacian_eq hu]
    simp only [h2, ← map_sum]
    rfl
  refine ⟨WithLp.toLp 2 fun b => (fourierCoeff3D (g b) 0).re, fun x => ?_⟩
  have hb : ∀ b, (u x b - (fourierCoeff3D (g b) 0).re) ^ 2 ≤
      52 / (2 * Real.pi) ^ 4 * ∫ y in box 3, Δ u y b ^ 2 := fun b => by
    have h := osc_scalar (hg b) (hgp b) x
    simp only [hl, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    refine le_trans ?_ h
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      simpa [g, L] using Complex.abs_re_le_norm (g b x - fourierCoeff3D (g b) 0)) 2
  have hc : ∀ b ∈ (Finset.univ : Finset (Fin 3)), IntegrableOn (fun y => Δ u y b ^ 2) (box 3) := fun b _ => by
    have := (laplacian_contDiff hu).continuous
    exact integrableOn_box (by fun_prop)
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [integral_finsetSum _ hc, Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => hb b

/-- The number that decides the threshold. -/
theorem osc_const_le : 52 / (2 * Real.pi) ^ 4 ≤ (9 / 256 : ℝ) := by
  have h1 : (9.85 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
  have h2 : (97 : ℝ) ≤ Real.pi ^ 4 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end LeanBoard.Certificate
