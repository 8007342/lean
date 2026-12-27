import LeanBoard.HeightIndep.Horizontal
import LeanBoard.BKM.Third
import LeanBoard.BKM.LogBound

/-!
# `D4`: uniform spin and third-derivative bounds for height-independent 3D flows (`ν ≥ 0`)

Combines `D1` (`D 2 (v · t) = 0`), `D2` (`S`-independent bounds `M_U, W_2D` on horizontal velocity and
2D vorticity, plus the vertical advection-diffusion PDE), and `D3` (`vertical_grad_bound`) to obtain:
1. `curl_heightIndep`: exact Pythagorean decomposition `‖curl u x‖² = (∂₀ w)² + (∂₁ w)² + (ω_2D(U))²`.
2. `spin_uniform_bound`: a single `W ≥ 0` depending only on `(nu, u₀, T)` bounding `‖curl (v · t) x‖ ≤ W`
   for every solution on `[0, S]` with `0 < S ≤ T`.
3. `third_uniform_bound`: via `BKM.gradient_log_bound3` and `BKM.third_growth`, a single `B ≥ 0`
   depending only on `(nu, u₀, T)` bounding `third (v · t) ≤ B` for all `0 < S ≤ T` and `t ∈ [0, S]`.

Plan: `plan/ns-after-bkm.md` (Section 6, Candidate (d)).
-/

open MeasureTheory Set Filter Topology InnerProductSpace ClayNavierStokes LeanBoard.NS3D LeanBoard.BKM
open scoped ContDiff Laplacian

namespace LeanBoard.HeightIndep

/-! ### Exact curl norm identity for height-independent 3D fields -/

/-- For a smooth height-independent 3D field `u`, `fderiv ℝ u x` depends only on `proj2L x`. -/
private lemma fderiv_eq_lift2L_proj2L {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Space 3 → F} (hhi : IsHeightIndep u) (x : Space 3) :
    fderiv ℝ u x = fderiv ℝ u (lift2L (proj2L x)) := by
  have hfn : (fun z => u (z + x 2 • EuclideanSpace.single 2 (1 : ℝ))) = u :=
    funext fun z => hhi z (x 2)
  have h1 : fderiv ℝ (fun z => u (z + x 2 • EuclideanSpace.single 2 (1 : ℝ))) (lift2L (proj2L x)) =
      fderiv ℝ u (lift2L (proj2L x) + x 2 • EuclideanSpace.single 2 (1 : ℝ)) :=
    fderiv_comp_add_right (x 2 • EuclideanSpace.single 2 (1 : ℝ))
  rw [hfn, lift2L_proj2L_add] at h1
  exact h1.symm

/-- Exact decomposition of `‖curl u x‖²` for a smooth height-independent 3D velocity field `u`. -/
theorem curl_norm_sq_heightIndep {u : Space 3 → Space 3} (hu : ContDiff ℝ ∞ u) (hhi : IsHeightIndep u)
    (x : Space 3) :
    ‖curl u x‖ ^ 2 =
      D2 0 (fun y => u (lift2L y) 2) (proj2L x) ^ 2 +
      D2 1 (fun y => u (lift2L y) 2) (proj2L x) ^ 2 +
      (D2 0 (fun y => proj2L (u (lift2L y)) 1) (proj2L x) -
        D2 1 (fun y => proj2L (u (lift2L y)) 0) (proj2L x)) ^ 2 := by
  let y : Space 2 := proj2L x
  have hfd : fderiv ℝ u x = fderiv ℝ u (lift2L y) := fderiv_eq_lift2L_proj2L hhi x
  have h2z : fderiv ℝ u (lift2L y) (EuclideanSpace.single 2 1) = 0 :=
    D2_eq_zero_of_heightIndep hu hhi (lift2L y)
  have hcomp_w : ∀ i : Fin 2,
      fderiv ℝ u (lift2L y) (EuclideanSpace.single i.castSucc 1) 2 =
        D2 i (fun z => u (lift2L z) 2) y := fun i => by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp y
      ((hu.comp lift2L.contDiff).differentiable (by simp) y).hasFDerivAt).fderiv
    have h2 := congrArg (fun L => L (EuclideanSpace.single i 1)) h1
    change D2 i (fun z => u (lift2L z) 2) y =
      fderiv ℝ (fun z => u (lift2L z)) y (EuclideanSpace.single i 1) 2 at h2
    rw [h2, fderiv_comp_lift2L hu y (EuclideanSpace.single i 1), lift2L_single]
  have hcomp_U : ∀ i j : Fin 2,
      fderiv ℝ u (lift2L y) (EuclideanSpace.single i.castSucc 1) j.castSucc =
        D2 i (fun z => proj2L (u (lift2L z)) j) y := fun i j => by
    have h1 := (((EuclideanSpace.proj (𝕜 := ℝ) j).comp proj2L).hasFDerivAt.comp y
      ((hu.comp lift2L.contDiff).differentiable (by simp) y).hasFDerivAt).fderiv
    have h2 := congrArg (fun L => L (EuclideanSpace.single i 1)) h1
    change D2 i (fun z => proj2L (u (lift2L z)) j) y =
      proj2L (fderiv ℝ (fun z => u (lift2L z)) y (EuclideanSpace.single i 1)) j at h2
    rw [h2, proj2L_apply, fderiv_comp_lift2L hu y (EuclideanSpace.single i 1), lift2L_single]
  have hw0 := hcomp_w 0
  have hw1 := hcomp_w 1
  have hU01 := hcomp_U 0 1
  have hU10 := hcomp_U 1 0
  simp only [Fin.castSucc_zero, Fin.castSucc_one] at hw0 hw1 hU01 hU10
  rw [curl, hfd, h2z, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    PiLp.zero_apply, sub_zero, zero_sub, hw0, hw1, hU01, hU10, Real.norm_eq_abs, sq_abs, y]
  ring

/-! ### `D4a`: `S`-independent spin bound on `[0, S]` for `0 < S ≤ T` -/

/-- Compact-box upper bound for a continuous 1-periodic real function on `Space 2`. -/
private lemma exists_max_periodic_space2 {g : Space 2 → ℝ} (hg : Continuous g) (hper : IsOnePeriodic g) :
    ∃ B : ℝ, ∀ y : Space 2, g y ≤ B := by
  have hne : (cube 2).Nonempty := ⟨0, fun i => by simp⟩
  obtain ⟨y₀, -, hmax⟩ := (isCompact_cube (n := 2)).exists_isMaxOn hne hg.continuousOn
  refine ⟨g y₀, fun y => ?_⟩
  obtain ⟨m, hm⟩ := exists_add_int_mem_box y
  have h1 : g (y + ∑ i, m i • EuclideanSpace.single i (1 : ℝ)) ≤ g y₀ :=
    isMaxOn_iff.1 hmax _ (box_subset_cube hm)
  rwa [hper.add_int m y] at h1

/-- **D4a (`S`-independent spin bound, `0 ≤ nu`).** Given `nu ≥ 0`, `T > 0`, and a smooth periodic
height-independent initial velocity `u₀`, there exists `W ≥ 0` (independent of `S ≤ T`) such that for every
`0 < S ≤ T` and every `NSOn nu (Icc 0 S) v p` starting at `u₀`, `‖curl (v · t) x‖ ≤ W` for all `t ∈ [0, S]`
and `x : Space 3`. -/
theorem spin_uniform_bound {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T)
    {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀) (hhi : IsHeightIndep u₀) :
    ∃ W : ℝ, 0 ≤ W ∧
      ∀ (S : ℝ), 0 < S → S ≤ T →
        ∀ (v : Space 3 → ℝ → Space 3) (p : Space 3 → ℝ → ℝ),
          NSOn nu (Icc 0 S) v p → (∀ x, v x 0 = u₀ x) →
          ∀ t ∈ Icc 0 S, ∀ x : Space 3, ‖curl (v · t) x‖ ≤ W := by
  obtain ⟨M_U, W_2D, hM_nn, hW2_nn, hU_bds⟩ := horizVel_uniform_bounds hnu hT hu₀ hhi
  -- Bound `(∂₀ w₀)² + (∂₁ w₀)² ≤ B₀` on `Space 2`:
  let w₀ : Space 2 → ℝ := fun y => u₀ (lift2L y) 2
  have hw₀_smooth : ContDiff ℝ ∞ w₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (hu₀.smooth.comp lift2L.contDiff)
  have hw₀_per : IsOnePeriodic w₀ := fun y i => by
    simp only [w₀, map_add, lift2L_single]
    exact congrArg (fun z : Space 3 => z 2) (hu₀.isOnePeriodic (lift2L y) i.castSucc)
  have hD0_cont : Continuous (D2 0 w₀) :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Space 2)).contDiff.comp
      (hw₀_smooth.fderiv_right (m := ∞) (by simp))).continuous
  have hD1_cont : Continuous (D2 1 w₀) :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : Space 2)).contDiff.comp
      (hw₀_smooth.fderiv_right (m := ∞) (by simp))).continuous
  have hgrad0_cont : Continuous fun y : Space 2 => D2 0 w₀ y ^ 2 + D2 1 w₀ y ^ 2 :=
    (hD0_cont.pow 2).add (hD1_cont.pow 2)
  have hgrad0_per : IsOnePeriodic fun y : Space 2 => D2 0 w₀ y ^ 2 + D2 1 w₀ y ^ 2 := fun y i => by
    simp only [D2, hw₀_per.fderiv y i]
  obtain ⟨B₀, hB₀⟩ := exists_max_periodic_space2 hgrad0_cont hgrad0_per
  have hB₀_nn : 0 ≤ B₀ := le_trans (by positivity) (hB₀ 0)
  let W : ℝ := Real.sqrt (Real.exp (2 * M_U * T) * B₀ + W_2D ^ 2)
  refine ⟨W, Real.sqrt_nonneg _, fun S hS hST v p hv hv0 t ht x => ?_⟩
  have hv0_hi : IsHeightIndep (v · 0) := fun z h => by dsimp only; rw [hv0, hv0]; exact hhi z h
  have hhi_v := velocity_height_indep hnu hS hv hv0_hi
  obtain ⟨hM, hW2⟩ := hU_bds S hS hST v p hv hv0
  have hU_on := horizVel_nsOn hnu hS hv hv0_hi
  have hU_smooth : ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => horizVel v z.1 z.2) (univ ×ˢ Icc 0 S) :=
    fun z hz => (hU_on z.2 hz.2).vel z.1
  have hlift_smooth : ContDiff ℝ ∞ fun z : Space 2 × ℝ => ((lift2L z.1, z.2) : Space 3 × ℝ) :=
    (lift2L.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hw_smooth : ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => vertVel v z.1 z.2) (univ ×ˢ Icc 0 S) := fun z hz =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffWithinAt.comp z
      (ContDiffWithinAt.comp (t := univ ×ˢ Icc 0 S) (g := fun q : Space 3 × ℝ => v q.1 q.2) z
        ((hv z.2 hz.2).vel (lift2L z.1)) hlift_smooth.contDiffWithinAt fun q hq => ⟨mem_univ _, hq.2⟩)
      (mapsTo_univ _ _)
  have hw_per : ∀ s ∈ Icc 0 S, IsOnePeriodic (vertVel v · s) := fun s hs y i => by
    simp only [vertVel, map_add, lift2L_single]
    exact congrArg (fun z : Space 3 => z 2) ((hv s hs).per_v (lift2L y) i.castSucc)
  have hw0_eq : (vertVel v · 0) = w₀ := funext fun y => by simp only [vertVel, w₀, hv0]
  have hgrad_bd := vertical_grad_bound hnu hS hB₀_nn hU_smooth hw_smooth hw_per hM
    (fun y => by rw [hw0_eq]; exact hB₀ y) (vertVel_pde hnu hS hv hv0_hi) t ht (proj2L x)
  have hexp_le : Real.exp (2 * M_U * t) * B₀ ≤ Real.exp (2 * M_U * T) * B₀ := by
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hB₀_nn
    nlinarith [ht.2, hST]
  have hsv : ContDiff ℝ ∞ (v · t) := contDiffOn_univ.1 fun z _ => ContDiffWithinAt.comp (t := univ ×ˢ Icc 0 S)
    (g := fun q : Space 3 × ℝ => v q.1 q.2) (f := fun q : Space 3 => (q, t)) z ((hv t ht).vel z)
    (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩
  have hcurl_sq := curl_norm_sq_heightIndep hsv (hhi_v t ht) x
  have hω2_sq : (D2 0 (fun z => horizVel v z t 1) (proj2L x) - D2 1 (fun z => horizVel v z t 0) (proj2L x)) ^ 2 ≤
      W_2D ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hW2 t ht (proj2L x)) 2
  have hsq : ‖curl (v · t) x‖ ^ 2 ≤ W ^ 2 := by
    have hnn : 0 ≤ Real.exp (2 * M_U * T) * B₀ + W_2D ^ 2 := by positivity
    rw [Real.sq_sqrt hnn]
    change ‖curl (v · t) x‖ ^ 2 ≤ Real.exp (2 * M_U * T) * B₀ + W_2D ^ 2
    rw [hcurl_sq]
    have hg' : D2 0 (fun y => v (lift2L y) t 2) (proj2L x) ^ 2 + D2 1 (fun y => v (lift2L y) t 2) (proj2L x) ^ 2 ≤
        Real.exp (2 * M_U * T) * B₀ := hgrad_bd.trans hexp_le
    dsimp only [horizVel] at hω2_sq
    linarith
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

/-! ### `D4b`: `S`-independent third-derivative bound via BKM (`gradient_log_bound3` + `third_growth`) -/

/-- **D4b (`S`-independent `third` bound, `0 ≤ nu`).** Given `nu ≥ 0`, `T > 0`, and a smooth periodic
height-independent initial velocity `u₀`, there exists `B ≥ 0` (independent of `S ≤ T`) such that:
- `third u₀ ≤ B`, and
- for every `0 < S ≤ T` and every `NSOn nu (Icc 0 S) v p` starting at `u₀`,
  `third (v · t) ≤ B` for all `t ∈ [0, S]`. -/
theorem third_uniform_bound {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T)
    {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀) (hhi : IsHeightIndep u₀) :
    ∃ B : ℝ, third u₀ ≤ B ∧
      ∀ (S : ℝ), 0 < S → S ≤ T →
        ∀ (v : Space 3 → ℝ → Space 3) (p : Space 3 → ℝ → ℝ),
          NSOn nu (Icc 0 S) v p → (∀ x, v x 0 = u₀ x) →
          ∀ t ∈ Icc 0 S, third (v · t) ≤ B := by
  obtain ⟨W, hW_nn, hW⟩ := spin_uniform_bound hnu hT hu₀ hhi
  obtain ⟨C₁, hC₁, log_bound⟩ := gradient_log_bound3
  obtain ⟨C₂, hC₂, growth⟩ := third_growth
  let L₀ : ℝ := 1 + Real.log (1 + third u₀)
  let c : ℝ := C₂ * C₁ * (1 + W)
  let B : ℝ := Real.exp (Real.exp (Real.log L₀ + T * c))
  have hc_nn : 0 ≤ c := by positivity
  have hY₀ : 0 ≤ third u₀ := third_nonneg u₀
  have hL₀ : 1 ≤ L₀ := by
    have : 0 ≤ Real.log (1 + third u₀) := Real.log_nonneg (by linarith)
    simp only [L₀]; linarith
  have hB0 : third u₀ ≤ B := by
    have h1 : 1 + third u₀ = Real.exp (L₀ - 1) := by
      simp only [L₀]; rw [add_sub_cancel_left, Real.exp_log (by linarith)]
    have h2 : L₀ ≤ Real.exp (Real.log L₀ + T * c) := by
      conv_lhs => rw [← Real.exp_log (by linarith : 0 < L₀)]
      exact Real.exp_le_exp.2 (by nlinarith)
    have h3 : Real.exp (L₀ - 1) ≤ B := Real.exp_le_exp.2 (by linarith)
    linarith
  refine ⟨B, hB0, fun S hS hST v p hv hv0 t ht => ?_⟩
  let Y : ℝ → ℝ := fun s => third (v · s)
  let L : ℝ → ℝ := fun s => 1 + Real.log (1 + Y s)
  have hY : ∀ s, 0 ≤ Y s := fun s => third_nonneg _
  have hL : ∀ s, 1 ≤ L s := fun s => by
    have : 0 ≤ Real.log (1 + Y s) := Real.log_nonneg (by linarith [hY s])
    simp only [L]; linarith
  have hL_zero : L 0 = L₀ := by
    have hv0_fn : (v · 0) = u₀ := funext hv0
    simp only [L, L₀, Y, hv0_fn]
  have key : Real.log (L t) ≤ Real.log L₀ + T * c := by
    rcases ht.1.eq_or_lt with h0 | ht_pos
    · rw [← h0, hL_zero]
      nlinarith
    have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
    have hv' := hv.mono (uniqueDiffOn_Icc ht_pos) hsub
    obtain ⟨hc, hd⟩ := growth nu t v p hnu ht_pos hv'
    have hc2 : ContinuousOn (fun s => Real.log (L s)) (Icc 0 t) :=
      (continuousOn_const.add ((continuousOn_const.add hc).log fun s _ => by
        have := hY s; change 1 + Y s ≠ 0; linarith)).log fun s _ => by
          have := hL s; change L s ≠ 0; linarith
    choose! d hd1 hd2 using hd
    have hder : ∀ s ∈ Ioo 0 t, HasDerivWithinAt (fun s => Real.log (L s)) (d s / (1 + Y s) / L s) (Ioi s) s :=
      fun s hs => ((((hd1 s hs).const_add 1).log (by have := hY s; change 1 + Y s ≠ 0; linarith)).const_add 1 |>.log
        (by have := hL s; change L s ≠ 0; linarith)).hasDerivWithinAt
    have hle : ∀ s ∈ Ioo 0 t, d s / (1 + Y s) / L s ≤ c := fun s hs => by
      have hsS : s ∈ Icc 0 S := hsub (Ioo_subset_Icc_self hs)
      have hYs := hY s
      have hLs := hL s
      have hU : InitialVelocityConditionPeriodic (v · s) :=
        ⟨⟨(hv s hsS).div_free, contDiffOn_univ.1 fun x _ => ContDiffWithinAt.comp (t := univ ×ˢ Icc 0 S)
          (g := fun z : Space 3 × ℝ => v z.1 z.2) (f := fun y : Space 3 => (y, s)) x ((hv s hsS).vel x)
          (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, hsS⟩⟩, (hv s hsS).per_v⟩
      have h1 := hd2 s hs (C₁ * ((1 + W) * L s)) (by positivity) (log_bound _ hU W (hW S hS hST v p hv hv0 s hsS))
      rw [div_div, div_le_iff₀ (by positivity)]
      refine h1.trans ?_
      change C₂ * (C₁ * ((1 + W) * L s) * Y s) ≤ _
      have h2 : 0 ≤ C₂ * C₁ * (1 + W) * L s := by positivity
      simp only [c]
      nlinarith
    have hmain := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht_pos.le hc2 hder
      (integrableOn_const (by simp)) hle
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hL_zero] at hmain
    have htT : t ≤ T := ht.2.trans hST
    nlinarith
  have hLt : L t ≤ Real.exp (Real.log L₀ + T * c) := by
    rw [← Real.exp_log (show 0 < L t by linarith [hL t])]
    exact Real.exp_le_exp.2 key
  have hYt := hY t
  change Y t ≤ B
  have h1 : 1 + Y t = Real.exp (L t - 1) := by
    simp only [L]; rw [add_sub_cancel_left, Real.exp_log (by linarith)]
  have h2 : Real.exp (L t - 1) ≤ B := Real.exp_le_exp.2 (by linarith)
  linarith

end LeanBoard.HeightIndep
