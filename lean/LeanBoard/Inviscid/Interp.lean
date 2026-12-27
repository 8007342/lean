import LeanBoard.Inviscid.Parseval

/-!
# `V5`: small in the square mean and bounded in `H⁴` means small everywhere

The Cauchy–Schwarz inequality for the modes, and the sum of the modes as a bound of the maximum.
Plan: `plan/ns-after-bkm.md`.
-/

open Set MeasureTheory ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff

namespace LeanBoard.Inviscid

/-- **V5a.** Elementary integer-exponent Sobolev interpolation via Cauchy–Schwarz:
`‖w‖_{H^{k+2}}⁴ ≤ ‖w‖_{L²}² · ‖w‖_{H^{2k+4}}²`. -/
theorem sobolevNormSq3_interp {w : Mode3} (hw : RapidDecay3 w) (k : ℕ) :
    sobolevNormSq3 ((k + 2 : ℕ) : ℝ) w ^ 2 ≤
      sobolevNormSq3 0 w * sobolevNormSq3 ((2 * k + 4 : ℕ) : ℝ) w := by
  have h0 : MemH3 0 w := by simpa using hw 0
  have hA := sobolevNormSq3_nonneg 0 w
  have hB := sobolevNormSq3_nonneg ((2 * k + 4 : ℕ) : ℝ) w
  have key : sobolevNormSq3 ((k + 2 : ℕ) : ℝ) w ≤ √(sobolevNormSq3 0 w * sobolevNormSq3 ((2 * k + 4 : ℕ) : ℝ) w) := by
    refine Real.tsum_le_of_sum_le (sobolev_term3_nonneg _ w) fun s => Real.le_sqrt_of_sq_le ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun n => √(vecNormSq3 (w n)))
      fun n => sobolevWeight3 n ^ (k + 2) * √(vecNormSq3 (w n))
    have e1 : ∀ n, √(vecNormSq3 (w n)) * (sobolevWeight3 n ^ (k + 2) * √(vecNormSq3 (w n))) =
        sobolevWeight3 n ^ ((k + 2 : ℕ) : ℝ) * vecNormSq3 (w n) := fun n => by
      rw [Real.rpow_natCast]
      linear_combination sobolevWeight3 n ^ (k + 2) * Real.mul_self_sqrt (vecNormSq3_nonneg (w n))
    have e2 : ∀ n, √(vecNormSq3 (w n)) ^ 2 = sobolevWeight3 n ^ (0 : ℝ) * vecNormSq3 (w n) := fun n => by
      rw [Real.sq_sqrt (vecNormSq3_nonneg _), Real.rpow_zero, one_mul]
    have e3 : ∀ n, (sobolevWeight3 n ^ (k + 2) * √(vecNormSq3 (w n))) ^ 2 =
        sobolevWeight3 n ^ ((2 * k + 4 : ℕ) : ℝ) * vecNormSq3 (w n) := fun n => by
      rw [mul_pow, Real.sq_sqrt (vecNormSq3_nonneg _), Real.rpow_natCast, ← pow_mul]
      ring_nf
    simp only [e1, e2, e3] at h
    exact h.trans (mul_le_mul (h0.sum_le_tsum s fun n _ => sobolev_term3_nonneg _ w n)
      ((hw (2 * k + 4)).sum_le_tsum s fun n _ => sobolev_term3_nonneg _ w n)
      (Finset.sum_nonneg fun n _ => sobolev_term3_nonneg _ w n) hA)
  exact (pow_le_pow_left₀ (sobolevNormSq3_nonneg _ _) key 2).trans_eq (Real.sq_sqrt (mul_nonneg hA hB))

/-- A flow is nowhere larger than twice the sum of its modes. -/
private lemma sq_eval_le {d : Mode3} (hd : RapidDecay3 d) (x : Space 3) :
    ‖evalMode3 d x‖ ^ 2 ≤ 3 * (∑' k : Freq3, √(vecNormSq3 (d k))) ^ 2 := by
  have hs := summable_sqrt_vecNormSq3 (by simpa using hd 2)
  have h : ∀ i, ‖evalMode3 d x i‖ ^ 2 ≤ (∑' k : Freq3, √(vecNormSq3 (d k))) ^ 2 := fun i => by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [evalMode3_apply, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans (tsum_of_norm_bounded hs.hasSum fun k => ?_)
    rw [norm_mul, norm_wave3, mul_one]
    exact Real.le_sqrt_of_sq_le (norm_sq_le_vecNormSq3 (d k) i)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

/-- **V5b.** Pointwise `C⁰` bound on the difference of two rapid-decay real 3D mode fields in terms of their `L²`
distance and their `H⁴` norms (using `V4`, `V5a` at `k = 0`, and `l1_le_H2_3d`). -/
theorem evalMode3_sub_sup_le_L2_H4 : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (u w : Mode3), RapidDecay3 u → IsRealMode3 u → RapidDecay3 w → IsRealMode3 w →
      ∀ x : Space 3,
        ‖evalMode3 u x - evalMode3 w x‖ ^ 4 ≤
          C₀ * (∫ y in box 3, ‖evalMode3 u y - evalMode3 w y‖ ^ 2) *
            (sobolevNormSq3 4 u + sobolevNormSq3 4 w) := by
  obtain ⟨C, hC, hl⟩ := exists_l1_le_H2_3d
  refine ⟨18 * C ^ 2, by positivity, fun u w hu huR hw hwR x => ?_⟩
  have hd := rapidDecay_sub hu hw
  have hdR : IsRealMode3 (u - w) := fun k i => by
    simp only [Pi.sub_apply, huR k i, hwR k i, star_sub]
  have e : ∀ y, evalMode3 u y - evalMode3 w y = evalMode3 (u - w) y := fun y => by
    ext i
    change evalMode3 u y i - evalMode3 w y i = _
    rw [evalMode3_apply, evalMode3_apply, evalMode3_apply, ← Complex.sub_re]
    refine congrArg Complex.re ?_
    unfold evalScalar3
    rw [← ((rapidScalar_of_rapidDecay hu i).summable y).tsum_sub ((rapidScalar_of_rapidDecay hw i).summable y)]
    exact tsum_congr fun k => by simp only [Pi.sub_apply]; ring
  simp only [e]
  rw [← parseval_mode3_L2 hd hdR]
  have h1 := sq_eval_le hd x
  have h2 := hl (u - w) (by simpa using hd 2)
  have h3 := sobolevNormSq3_interp hd 0
  have h4 := (sobolev_sub (s := 4) (by simpa using hu 4) (by simpa using hw 4)).2
  norm_num at h3
  have hA := sobolevNormSq3_nonneg 0 (u - w)
  have h5 : ‖evalMode3 (u - w) x‖ ^ 2 ≤ 3 * C * sobolevNormSq3 2 (u - w) := by linarith
  calc ‖evalMode3 (u - w) x‖ ^ 4 = (‖evalMode3 (u - w) x‖ ^ 2) ^ 2 := by ring
    _ ≤ (3 * C * sobolevNormSq3 2 (u - w)) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
    _ = 9 * C ^ 2 * sobolevNormSq3 2 (u - w) ^ 2 := by ring
    _ ≤ 9 * C ^ 2 * (sobolevNormSq3 0 (u - w) * (2 * (sobolevNormSq3 4 u + sobolevNormSq3 4 w))) := by
        gcongr
        exact h3.trans (mul_le_mul_of_nonneg_left h4 hA)
    _ = _ := by ring

end LeanBoard.Inviscid
