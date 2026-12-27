import Mathlib
import LeanBoard.Decay.Rest
import LeanBoard.NS3D.SlowFlow
import LeanBoard.NS3D.Continuation

/-!
# Trouble can only come early

For a viscosity `ν > 0` and a start `u₀` in space, let `E = ∫ ‖u₀‖²` over the unit box. A smooth periodic solution
without force that is smooth for all times before some `T > E / (2 ν³)` goes on for ever.

**This does not settle the prize problem.** Nothing here says that a smooth solution lasts until `E / (2 ν³)`. The
theorem says that a breakdown, if there is one, comes no later than that. The mathematics is Leray's (1934).

"Smooth for all times before `T`" is `HalfOpenNavierStokesPeriodic ν T u₀ v p`: a smooth solution on `[0, T)`. Nothing
is assumed at the time `T` itself, not even a bound near it.

Proof: friction takes `2 ν ∑ᵢ ∫ ‖∂ᵢ v‖²` per unit of time from the energy (`energy_balance`). If the steepness stayed
above `ν²` until after `E / (2 ν³)`, more than the whole energy would be gone. So there is a slow moment. From there
`ns3d_slow_global` gives a solution for ever, and `glue_restart` joins the two.

With `comes_to_rest` the time becomes much shorter for a fast start (`trouble_only_early_log`):
`(1 + log (max 1 (4 π² E' / ν²))) / (8 π² ν)`, where `E' = ∫ ‖u₀ - mean‖²`.
-/

open MeasureTheory Set ClayNavierStokes LeanBoard.NS3D

namespace LeanBoard.Decay

variable {n : ℕ}

/-! ### Two norms -/

private lemma opNorm_sq_le (A : Space n →L[ℝ] Space n) : ‖A‖ ^ 2 ≤ ∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2 := by
  have h0 : 0 ≤ ∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  refine (Real.le_sqrt (norm_nonneg _) h0).1 (A.opNorm_le_bound (Real.sqrt_nonneg _) fun y => ?_)
  have hy : y = ∑ i, y i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc ‖A y‖ = ‖∑ i, y i • A (EuclideanSpace.single i 1)‖ := by
        conv_lhs => rw [hy, map_sum]
        simp only [map_smul]
    _ ≤ ∑ i, ‖A (EuclideanSpace.single i 1)‖ * ‖y i‖ := (norm_sum_le _ _).trans_eq
        (Finset.sum_congr rfl fun i _ => by rw [norm_smul, mul_comm])
    _ ≤ √(∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2) * √(∑ i, ‖y i‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2) * ‖y‖ := by rw [EuclideanSpace.norm_eq y]

/-- The operator norm of the gradient is at most the sum of squares of the partial derivatives. -/
theorem integral_fderiv_sq_le_steepness {v : Space n → Space n} (hv : ContDiff ℝ 1 v) :
    ∫ x in box n, ‖fderiv ℝ v x‖ ^ 2 ≤ steepness v := by
  have hc := hv.continuous_fderiv one_ne_zero
  have hi : ∀ i ∈ Finset.univ, IntegrableOn (fun x => ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ ^ 2) (box n) :=
    fun i _ => integrableOn_box ((hc.clm_apply continuous_const).norm.pow 2)
  rw [steepness, ← integral_finsetSum _ hi]
  exact integral_mono (integrableOn_box (hc.norm.pow 2)) (integrable_finsetSum _ hi) fun x => opNorm_sq_le _

/-! ### A slow moment -/

/-- Friction cannot take more than there is: between `a` and `b` the steepness is at most `K` at some time, if the
energy at the time `a`, for an observer with constant velocity `c`, is less than `2 ν K (b - a)`. -/
theorem exists_slow_moment {nu T a b K : ℝ} {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ} (hnu : 0 < nu)
    (h : NSOn nu (Icc 0 T) v p) (ha : 0 ≤ a) (hab : a < b) (hbT : b ≤ T) (c : Space n)
    (hE : ∫ x in box n, ‖v x a - c‖ ^ 2 < 2 * nu * K * (b - a)) : ∃ s ∈ Icc a b, steepness (v · s) ≤ K := by
  by_contra! hK
  have hT : 0 < T := by linarith
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hbT
  have hder : ∀ s ∈ Icc a b, HasDerivWithinAt (fun s => (∫ x in box n, ‖v x s - c‖ ^ 2) + 2 * nu * K * s)
      (-(2 * nu * steepness (v · s)) + 2 * nu * K) (Icc a b) s := fun s hs =>
    ((energy_balance hT h c (hsub hs)).mono hsub).add
      (by simpa using (hasDerivWithinAt_id s (Icc a b)).const_mul (2 * nu * K))
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) (fun s hs => (hder s hs).continuousWithinAt)
    (fun s hs => (hder s (interior_subset hs)).mono interior_subset) fun s hs => by
      nlinarith [hK s (interior_subset hs)]
  have h1 := hanti ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  have h2 : 0 ≤ ∫ x in box n, ‖v x b - c‖ ^ 2 := integral_nonneg fun x => by positivity
  simp only at h1
  linarith

/-! ### From a slow moment on, for ever -/

/-- A solution on `[0, T)` with a slow moment goes on for ever, and does not change before `T`. -/
theorem global_of_slow_moment {nu T s : ℝ} (hnu : 0 < nu) {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (h : HalfOpenNavierStokesPeriodic nu T u₀ v p) (hs : s ∈ Ico 0 T)
    (hslow : steepness (v · s) ≤ nu ^ 2) :
    ∃ v' p', NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t := by
  have hT : 0 < T := hs.1.trans_lt hs.2
  have hsl := halfOpen_slice h hs
  obtain ⟨w, q, hw⟩ := ns3d_slow_global hnu hsl
    ((integral_fderiv_sq_le_steepness (hsl.smooth.of_le (by simp))).trans hslow)
  have hw' := periodicSolutionOn_Ici.2 hw
  have hwon : NSOn nu (Ici 0) w q := fun t ht =>
    ⟨fun x => hw'.navier_stokes x t ht, fun x => hw'.div_free x t ht,
      fun x => hw'.velocity_smooth (x, t) ⟨mem_univ _, ht⟩, fun x => hw'.pressure_smooth (x, t) ⟨mem_univ _, ht⟩,
      hw'.isOnePeriodic_velocity t ht, hw'.isOnePeriodic_pressure t ht⟩
  obtain ⟨v', p', hv'⟩ := global_of_every_time hnu.le (u₀ := u₀) fun S hS => by
    have hτ : 0 < S + T - s := by linarith [hs.2]
    obtain ⟨v₁, p₁, h1, -⟩ := glue_restart hnu.le hs (by linarith : T < s + (S + T - s)) h
      ((hwon.mono (uniqueDiffOn_Icc hτ) Icc_subset_Ici_self).toLocal hw'.initial_condition)
    exact ⟨v₁, p₁, (h1.nsOn.mono (uniqueDiffOn_Icc hS) (Icc_subset_Icc_right (by linarith))).toLocal
      h1.initial_condition⟩
  refine ⟨v', p', hv', fun x t ht => ?_⟩
  have h2 := periodicSolutionOn_Ici.2 hv'
  have hon : NSOn nu (Ici 0) v' p' := fun t ht =>
    ⟨fun x => h2.navier_stokes x t ht, fun x => h2.div_free x t ht, fun x => h2.velocity_smooth (x, t) ⟨mem_univ _, ht⟩,
      fun x => h2.pressure_smooth (x, t) ⟨mem_univ _, ht⟩, h2.isOnePeriodic_velocity t ht,
      h2.isOnePeriodic_pressure t ht⟩
  obtain ⟨b, hb1, hb2⟩ := exists_between ht.2
  have hb : 0 < b := ht.1.trans_lt hb1
  exact (hon.mono (uniqueDiffOn_Icc hb) Icc_subset_Ici_self).unique hnu.le hb
    (h.nsOn.mono (uniqueDiffOn_Icc hb) (Icc_subset_Ico_right hb2))
    (fun y => (h2.initial_condition y).trans (h.initial_condition y).symm) t ⟨ht.1, hb1.le⟩ x

/-- The general form: wait until a time `a`, then allow friction the time to use up what is left. -/
theorem trouble_only_early_of_wait {nu T a : ℝ} (hnu : 0 < nu) (ha : 0 ≤ a) {u₀ : Space 3 → Space 3}
    {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (h : HalfOpenNavierStokesPeriodic nu T u₀ v p)
    (hT : a + Real.exp (-(8 * Real.pi ^ 2 * nu * a)) * (∫ x in box 3, ‖u₀ x - ∫ y in box 3, u₀ y‖ ^ 2) /
      (2 * nu ^ 3) < T) :
    ∃ v' p', NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t := by
  have e : (v · 0) = u₀ := funext h.initial_condition
  obtain ⟨b, hb1, hb2⟩ := exists_between hT
  have hE' : 0 ≤ ∫ x in box 3, ‖u₀ x - ∫ y in box 3, u₀ y‖ ^ 2 := integral_nonneg fun x => by positivity
  have hq : 0 ≤ Real.exp (-(8 * Real.pi ^ 2 * nu * a)) * (∫ x in box 3, ‖u₀ x - ∫ y in box 3, u₀ y‖ ^ 2) /
      (2 * nu ^ 3) := by positivity
  have hab : a < b := by linarith
  have hb : 0 < b := ha.trans_lt hab
  have hon : NSOn nu (Icc 0 b) v p := h.nsOn.mono (uniqueDiffOn_Icc hb) (Icc_subset_Ico_right hb2)
  have hrest := comes_to_rest hnu.le hb hon ⟨ha, hab.le⟩
  rw [e] at hrest
  simp only [h.initial_condition] at hrest
  have hlt : Real.exp (-(8 * Real.pi ^ 2 * nu * a)) * (∫ x in box 3, ‖u₀ x - ∫ y in box 3, u₀ y‖ ^ 2) <
      2 * nu * nu ^ 2 * (b - a) := ((div_lt_iff₀ (by positivity)).1 (by linarith)).trans_eq
        (show (b - a) * (2 * nu ^ 3) = _ by ring)
  obtain ⟨s, hs, hslow⟩ := exists_slow_moment (K := nu ^ 2) hnu hon ha hab le_rfl (∫ y in box 3, u₀ y)
    (hrest.trans_lt hlt)
  exact global_of_slow_moment hnu h ⟨ha.trans hs.1, hs.2.trans_lt hb2⟩ hslow

/-! ### The theorems -/

/-- **Trouble can only come early.** Let `ν > 0`, and let `(v, p)` be a smooth periodic solution in space without force
on `[0, T)`, with start `u₀`, where `T > (∫ ‖u₀‖²) / (2 ν³)`. Then there is a smooth periodic solution for all
times `t ≥ 0`, in Clay's own sense, with the same start and the same velocity before `T`.

This does not settle the prize problem: that a smooth solution lasts until `(∫ ‖u₀‖²) / (2 ν³)` is assumed, not
proved. -/
theorem trouble_only_early {nu T : ℝ} (hnu : 0 < nu) {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (h : HalfOpenNavierStokesPeriodic nu T u₀ v p)
    (hT : (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖u₀ x‖ ^ 2) / (2 * nu ^ 3) < T) :
    ∃ v' p', NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t := by
  change (∫ x in box 3, ‖u₀ x‖ ^ 2) / (2 * nu ^ 3) < T at hT
  have hE : 0 ≤ ∫ x in box 3, ‖u₀ x‖ ^ 2 := integral_nonneg fun x => by positivity
  obtain ⟨b, hb1, hb2⟩ := exists_between hT
  have hb : 0 < b := lt_of_le_of_lt (by positivity) hb1
  have e : (v · 0) = u₀ := funext h.initial_condition
  have hlt := (div_lt_iff₀ (by positivity : 0 < 2 * nu ^ 3)).1 hb1
  obtain ⟨s, hs, hslow⟩ := exists_slow_moment (K := nu ^ 2) hnu
    (h.nsOn.mono (uniqueDiffOn_Icc hb) (Icc_subset_Ico_right hb2)) le_rfl hb le_rfl 0 (by
      simp only [sub_zero, h.initial_condition]
      exact hlt.trans_eq (by ring))
  exact global_of_slow_moment hnu h ⟨hs.1, hs.2.trans_lt hb2⟩ hslow

/-- **The same with a much earlier time for a fast start.** With `E' = ∫ ‖u₀ - mean‖²`, the time
`(1 + log (max 1 (4 π² E' / ν²))) / (8 π² ν)` serves too. The mean velocity does not count, and the energy counts only
by its logarithm. This does not settle the prize problem either. -/
theorem trouble_only_early_log {nu T : ℝ} (hnu : 0 < nu) {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (h : HalfOpenNavierStokesPeriodic nu T u₀ v p)
    (hT : (1 + Real.log (max 1 (4 * Real.pi ^ 2 * (∫ x in box 3, ‖u₀ x - ∫ y in box 3, u₀ y‖ ^ 2) / nu ^ 2))) /
      (8 * Real.pi ^ 2 * nu) < T) :
    ∃ v' p', NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t := by
  set E := ∫ x in box 3, ‖u₀ x - ∫ y in box 3, u₀ y‖ ^ 2 with hE
  set L := max 1 (4 * Real.pi ^ 2 * E / nu ^ 2) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hpi := Real.pi_pos
  refine trouble_only_early_of_wait (a := Real.log L / (8 * Real.pi ^ 2 * nu)) hnu
    (div_nonneg (Real.log_nonneg hL1) (by positivity)) h (lt_of_le_of_lt ?_ hT)
  have h1 : Real.exp (-(8 * Real.pi ^ 2 * nu * (Real.log L / (8 * Real.pi ^ 2 * nu)))) = L⁻¹ := by
    rw [mul_div_cancel₀ _ (by positivity), Real.exp_neg, Real.exp_log hL0]
  have h2 : 4 * Real.pi ^ 2 * E ≤ L * nu ^ 2 := (div_le_iff₀ (by positivity)).1 (le_max_right _ _)
  rw [h1, ← hE, add_comm (1 : ℝ), add_div]
  refine add_le_add le_rfl ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hL0]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * nu)]

/-- For one start: a smooth solution for ever exists exactly if one exists on some `[0, T)` with
`T > (∫ ‖u₀‖²) / (2 ν³)`. So for this start the question is about a finite stretch of time. Whether every
start has one is not settled. -/
theorem global_iff_past_early {nu : ℝ} (hnu : 0 < nu) (u₀ : Space 3 → Space 3) :
    (∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p) ↔
      ∃ T v p, (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖u₀ x‖ ^ 2) / (2 * nu ^ 3) < T ∧
        HalfOpenNavierStokesPeriodic nu T u₀ v p := by
  constructor
  · rintro ⟨v, p, h⟩
    have h2 := periodicSolutionOn_Ici.2 h
    have hon : NSOn nu (Ici 0) v p := fun t ht =>
      ⟨fun x => h2.navier_stokes x t ht, fun x => h2.div_free x t ht,
        fun x => h2.velocity_smooth (x, t) ⟨mem_univ _, ht⟩, fun x => h2.pressure_smooth (x, t) ⟨mem_univ _, ht⟩,
        h2.isOnePeriodic_velocity t ht, h2.isOnePeriodic_pressure t ht⟩
    exact ⟨_, v, p, lt_add_one _, (hon.mono (uniqueDiffOn_Ico _ _) Ico_subset_Ici_self).toHalfOpen
      h2.initial_condition⟩
  · rintro ⟨T, v, p, hT, h⟩
    obtain ⟨v', p', h', -⟩ := trouble_only_early hnu h hT
    exact ⟨v', p', h'⟩

end LeanBoard.Decay
