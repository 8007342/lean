import LeanBoard.BKM.Third

/-!
# `K3`: with an integrable bound of the spin the third derivatives stay bounded

`L = 1 + log(1 + Y)` obeys `(log L)' ≤ C (1 + b)`. So `L` stays bounded on `[0, T)` if `b` has a finite integral; `b`
need not be continuous. Plan: `plan/bkm.md`.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff

namespace LeanBoard.BKM

/-- **K3.** With an integrable bound of the spin the third derivatives stay bounded up to `T`. -/
theorem third_bounded {nu T : ℝ} (hnu : 0 ≤ nu) {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ}
    (hv : NSOn nu (Ico 0 T) v p) {b : ℝ → ℝ} (hb : IntegrableOn b (Ico 0 T))
    (hω : ∀ t ∈ Ico 0 T, ∀ x, ‖curl (v · t) x‖ ≤ b t) : ∃ B : ℝ, ∀ t ∈ Ico 0 T, third (v · t) ≤ B := by
  obtain ⟨C₁, hC₁, log_bound⟩ := gradient_log_bound3
  obtain ⟨C₂, hC₂, growth⟩ := third_growth
  let Y : ℝ → ℝ := fun t => third (v · t)
  let L : ℝ → ℝ := fun t => 1 + Real.log (1 + Y t)
  let φ : ℝ → ℝ := fun t => C₂ * C₁ * (1 + b t)
  have hY : ∀ t, 0 ≤ Y t := fun t => third_nonneg _
  have hL : ∀ t, 1 ≤ L t := fun t => by
    have : 0 ≤ Real.log (1 + Y t) := Real.log_nonneg (by linarith [hY t])
    simp only [L]
    linarith
  have hb0 : ∀ t ∈ Ico 0 T, 0 ≤ b t := fun t ht => (norm_nonneg _).trans (hω t ht 0)
  have hφ0 : ∀ t ∈ Ico 0 T, 0 ≤ φ t := fun t ht => by
    have := hb0 t ht
    simp only [φ]
    positivity
  have hφ : IntegrableOn φ (Ico 0 T) := ((integrable_const (1 : ℝ)).add hb).const_mul (C₂ * C₁)
  set I := ∫ t in Ico 0 T, φ t with hI
  refine ⟨Real.exp (Real.exp (Real.log (L 0) + I)), fun t ht => ?_⟩
  have key : Real.log (L t) ≤ Real.log (L 0) + I := by
    have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ico hφ0
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]
      linarith
    have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
    have hv' := hv.mono (uniqueDiffOn_Icc h) hsub
    obtain ⟨hc, hd⟩ := growth nu t v p hnu h hv'
    have hc2 : ContinuousOn (fun s => Real.log (L s)) (Icc 0 t) :=
      (continuousOn_const.add ((continuousOn_const.add hc).log fun s _ => by
        have := hY s
        change 1 + Y s ≠ 0
        linarith)).log fun s _ => by
          have := hL s
          change L s ≠ 0
          linarith
    choose! d hd1 hd2 using hd
    have hder : ∀ s ∈ Ioo 0 t, HasDerivWithinAt (fun s => Real.log (L s)) (d s / (1 + Y s) / L s) (Ioi s) s :=
      fun s hs => ((((hd1 s hs).const_add 1).log (by have := hY s; change 1 + Y s ≠ 0; linarith)).const_add 1 |>.log
        (by have := hL s; change L s ≠ 0; linarith)).hasDerivWithinAt
    have hle : ∀ s ∈ Ioo 0 t, d s / (1 + Y s) / L s ≤ φ s := fun s hs => by
      have hsT := hsub (Ioo_subset_Icc_self hs)
      have hbs := hb0 s hsT
      have hYs := hY s
      have hLs := hL s
      have hL0 : 0 < L s := by linarith
      have hU : InitialVelocityConditionPeriodic (v · s) :=
        ⟨⟨(hv s hsT).div_free, contDiffOn_univ.1 fun x _ => ContDiffWithinAt.comp (t := univ ×ˢ Ico 0 T)
          (g := fun z : Space 3 × ℝ => v z.1 z.2) (f := fun y : Space 3 => (y, s)) x ((hv s hsT).vel x)
          (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, hsT⟩⟩, (hv s hsT).per_v⟩
      have h1 := hd2 s hs (C₁ * ((1 + b s) * L s)) (by positivity) (log_bound _ hU _ (hω s hsT))
      rw [div_div, div_le_iff₀ (by positivity)]
      refine h1.trans ?_
      change C₂ * (C₁ * ((1 + b s) * L s) * Y s) ≤ _
      have h2 : 0 ≤ C₂ * C₁ * (1 + b s) * L s := by positivity
      simp only [φ]
      nlinarith
    have hmain := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le h.le hc2 hder (hφ.mono_set hsub) hle
    have h3 : ∫ s in (0 : ℝ)..t, φ s ≤ I := by
      rw [intervalIntegral.integral_of_le h.le]
      exact setIntegral_mono_set hφ ((ae_restrict_iff' measurableSet_Ico).2 (.of_forall hφ0))
        (ae_of_all _ fun s hs => hsub (Ioc_subset_Icc_self hs))
    linarith
  have hLt : L t ≤ Real.exp (Real.log (L 0) + I) := by
    rw [← Real.exp_log (show 0 < L t by linarith [hL t])]
    exact Real.exp_le_exp.2 key
  have hYt := hY t
  change Y t ≤ _
  have h1 : 1 + Y t = Real.exp (L t - 1) := by
    simp only [L]
    rw [add_sub_cancel_left, Real.exp_log (by linarith)]
  have h2 : Real.exp (L t - 1) ≤ Real.exp (Real.exp (Real.log (L 0) + I)) := Real.exp_le_exp.2 (by linarith)
  linarith

end LeanBoard.BKM
