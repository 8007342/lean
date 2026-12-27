import Mathlib
import LeanBoard.Certificate.Time
import LeanBoard.Decay.Early

/-!
# An approximate flow as a certificate

Let `(w, q)` be an approximate flow on `[0, T]` (`IsApprox`): smooth, periodic, without divergence, but it need not
solve the equations. If it misses them by little (`residual`) and starts close to `u₀`, then the true flow from `u₀` is
smooth on all of `[0, T]` and stays close to `w`. All constants are explicit.

* `certificate`: the condition is a function `B` with `size (u₀ - w(0)) < B(0)`, `B' > (4G + 2H + ν) B + 3R/ν` and
  `B ≤ 16 ν²`. Here `G`, `H` bound `∇w` and `∇²w` at every point, and `R` bounds `∫ ‖residual‖²`, all as functions of
  time.
* `certificate_const`: with constants, `exp ((4G + 2H + ν) T) (size (u₀ - w(0)) + 3RT/ν) < 16 ν²` is enough.
* `certificate_global`, `certificate_global_log`: if `T` is also beyond the time of `trouble_only_early`, the true flow
  is smooth for ever.

**This does not settle the prize problem.** A certificate speaks about one start and the starts near it. Nothing here
says that every start has one. 
**Known, not new.** The idea is of Chernyshenko, Constantin, Robinson and Titi (2007). In Lean, *Toromi* by Adam Hyland
(10 December 2026, https://github.com/Protonk/toromi) already has such a certificate and its converse: a flow that lasts
for ever has one. It is for viscosity 1 and mean velocity 0, in another norm. The theorem here is for every viscosity
and every mean velocity, with Clay's definitions. Nothing was copied. Plan: `plan/certificate.md`.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D LeanBoard.BKM LeanBoard.Decay
open scoped ContDiff Laplacian

namespace LeanBoard.Certificate

/-! ### `T3`: a bound on every `[0, S]` gives a solution on `[0, T]` -/

/-- If one number bounds the squared gradient of every solution from `u₀` on every `[0, S]`, `S ≤ T`, then there is a
solution on `[0, T]`. -/
theorem extend_to {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T) {u₀ : Space 3 → Space 3}
    (hu₀ : InitialVelocityConditionPeriodic u₀) (M : ℝ)
    (hM : ∀ S, 0 < S → S ≤ T → ∀ v p, NSOn nu (Icc 0 S) v p → (∀ x, v x 0 = u₀ x) →
      ∀ t ∈ Icc 0 S, ∫ x in box 3, ‖fderiv ℝ (v · t) x‖ ^ 2 ≤ M) :
    ∃ v p, LocalNavierStokesPeriodic nu T u₀ v p := by
  set M' := max M (∫ x in box 3, ‖fderiv ℝ u₀ x‖ ^ 2) with hM'
  obtain ⟨τ, hτ, hloc⟩ := ns3d_local_regularity_uniform hnu ((∫ x in box 3, ‖u₀ x‖ ^ 2) + M')
  have key : ∀ n : ℕ, ∃ S, 0 < S ∧ S ≤ T ∧ min T ((n + 1) * (τ / 2)) ≤ S ∧
      ∃ v p, NSOn nu (Icc 0 S) v p ∧ ∀ x, v x 0 = u₀ x := by
    intro n
    induction n with
    | zero =>
      obtain ⟨v, p, h⟩ := hloc u₀ hu₀ (add_le_add le_rfl (le_max_right _ _))
      have hm : 0 < min T (τ / 2) := lt_min hT (by linarith)
      exact ⟨min T (τ / 2), hm, min_le_left _ _, by simp, v, p,
        h.nsOn.mono (uniqueDiffOn_Icc hm) (Icc_subset_Icc_right ((min_le_right _ _).trans (by linarith))),
        h.initial_condition⟩
    | succ n ih =>
      obtain ⟨S, hS, hST, hle, v, p, h, h0⟩ := ih
      have ht₀ : max 0 (S - τ / 2) ∈ Ico 0 S := ⟨le_max_left _ _, max_lt hS (by linarith)⟩
      have hle2 : S + τ / 2 ≤ max 0 (S - τ / 2) + τ := by linarith [le_max_right 0 (S - τ / 2)]
      have hlt : S < max 0 (S - τ / 2) + τ := by linarith
      have hs : HalfOpenNavierStokesPeriodic nu S u₀ v p :=
        (h.mono (uniqueDiffOn_Ico 0 S) Ico_subset_Icc_self).toHalfOpen h0
      obtain ⟨w, q, hw⟩ := hloc _ (halfOpen_slice hs ht₀) (add_le_add (halfOpen_energy_le hnu.le hs ht₀)
        ((hM S hS hST v p h h0 _ (Ico_subset_Icc_self ht₀)).trans (le_max_left _ _)))
      obtain ⟨v', p', h1, -⟩ := glue_restart hnu.le ht₀ hlt hs hw
      have hm : 0 < min T (S + τ / 2) := lt_min hT (by linarith)
      refine ⟨min T (S + τ / 2), hm, min_le_left _ _, le_min (min_le_left _ _) ?_, v', p',
        h1.nsOn.mono (uniqueDiffOn_Icc hm) (Icc_subset_Icc_right ((min_le_right _ _).trans hle2)),
        h1.initial_condition⟩
      push_cast
      rcases min_le_iff.1 hle with h4 | h4
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_ge (T / (τ / 2))
  obtain ⟨S, hS, hST, hle, v, p, h, h0⟩ := key n
  have h1 : T ≤ (n + 1) * (τ / 2) := by
    rw [div_le_iff₀ (by linarith)] at hn
    linarith
  rw [min_eq_left h1] at hle
  exact ⟨v, p, (le_antisymm hST hle ▸ h).toLocal h0⟩

/-- The steepness of a sum. -/
private lemma steepness_le {v w : Space 3 → Space 3} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    steepness v ≤ 2 * steepness (fun x => v x - w x) + 2 * steepness w := by
  simp only [steepness, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have c0 := (D_contDiff hv i).continuous
  have c1 := (D_contDiff (hv.sub hw) i).continuous
  have c2 := (D_contDiff hw i).continuous
  have k1 : Continuous fun x => 2 * ‖D i (fun x => v x - w x) x‖ ^ 2 := (c1.norm.pow 2).const_mul 2
  have k2 : Continuous fun x => 2 * ‖D i w x‖ ^ 2 := by fun_prop
  rw [← integral_const_mul, ← integral_const_mul]
  refine le_trans (integral_mono (integrableOn_box (c0.norm.pow 2)) (integrableOn_box (k1.add k2)) fun x => ?_)
    (integral_add (integrableOn_box k1) (integrableOn_box k2)).le
  have e : D i v x = D i (fun x => v x - w x) x + D i w x := by
    rw [D_sub hv hw]
    simp
  have h1 : ‖D i v x‖ ≤ ‖D i (fun x => v x - w x) x‖ + ‖D i w x‖ := by
    rw [e]
    exact norm_add_le _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  change _ ≤ 2 * ‖D i (fun x => v x - w x) x‖ ^ 2 + 2 * ‖D i w x‖ ^ 2
  nlinarith [sq_nonneg (‖D i (fun x => v x - w x) x‖ - ‖D i w x‖)]

/-! ### The theorem -/

/-- **An approximate flow as a certificate.** Let `ν > 0`, `T > 0`, let `u₀` be an allowed start, and `(w, q)` an
approximate flow on `[0, T]`. Let `G`, `H` bound the first and the second derivative of `w` at every point, and `R` the
integral of the squared residual over one box, at each time. If a function `B` starts above the H¹ distance of `u₀` and
`w(0)`, grows faster than `(4G + 2H + ν) B + 3R/ν`, and is never above `16 ν²`, then the smooth solution from `u₀`
exists on all of `[0, T]`, and its squared H¹ distance to `w` is at most `B`. -/
theorem certificate {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T) {u₀ : Space 3 → Space 3}
    (hu₀ : InitialVelocityConditionPeriodic u₀) {w : Space 3 → ℝ → Space 3} {q : Space 3 → ℝ → ℝ}
    (ha : IsApprox T w q) {G H R B B' : ℝ → ℝ}
    (hG : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (w · t) x‖ ≤ G t)
    (hH : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (fderiv ℝ (w · t)) x‖ ≤ H t)
    (hR : ∀ t ∈ Icc 0 T, ∫ x in box 3, ‖residual nu T w q x t‖ ^ 2 ≤ R t)
    (h0 : size (fun x => u₀ x - w x 0) < B 0)
    (hBc : ContinuousOn B (Icc 0 T)) (hBd : ∀ t ∈ Ioo 0 T, HasDerivAt B (B' t) t)
    (hB' : ∀ t ∈ Ioo 0 T, (4 * G t + 2 * H t + nu) * B t + 3 * R t / nu < B' t)
    (hBlt : ∀ t ∈ Icc 0 T, B t ≤ 16 * nu ^ 2) :
    ∃ v p, LocalNavierStokesPeriodic nu T u₀ v p ∧ ∀ t ∈ Icc 0 T, dist v w t ≤ B t := by
  have bar : ∀ S, 0 < S → S ≤ T → ∀ v p, NSOn nu (Icc 0 S) v p → (∀ x, v x 0 = u₀ x) →
      ∀ t ∈ Icc 0 S, dist v w t ≤ B t := fun S hS hST v p h hv0 =>
    dist_le_barrier hnu hS hST ha hG hH hR hBc hBd hB' hBlt h (by simpa only [dist, hv0] using h0)
  obtain ⟨M, hM⟩ := exists_fderiv_bound_Icc hT ha.smooth ha.periodic
  have hW : ∀ t ∈ Icc 0 T, steepness (w · t) ≤ 3 * M ^ 2 := fun t ht => by
    have sw := slice_contDiff (u := w) ht fun x => ha.smooth (x, t) ⟨mem_univ _, ht⟩
    refine (Finset.sum_le_sum fun i _ => (?_ : _ ≤ M ^ 2)).trans_eq (by simp)
    refine (integral_mono (integrableOn_box ((D_contDiff sw i).continuous.norm.pow 2))
      (integrableOn_box (continuous_const (y := M ^ 2))) fun x => ?_).trans_eq (integral_box_const _)
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_D_le (w · t) x (hM t ht x) i) 2
  obtain ⟨v, p, h⟩ := extend_to hnu hT hu₀ (2 * (16 * nu ^ 2) + 2 * (3 * M ^ 2)) fun S hS hST v p h hv0 t ht => by
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hST⟩
    have sv := slice_contDiff ht (h t ht).vel
    have sw := slice_contDiff (u := w) htT fun x => ha.smooth (x, t) ⟨mem_univ _, htT⟩
    have h1 := (bar S hS hST v p h hv0 t ht).trans (hBlt t htT)
    have h2 : 0 ≤ ∫ x in box 3, ‖v x t - w x t‖ ^ 2 := integral_nonneg fun x => by positivity
    have h3 := steepness_le sv sw
    have h4 := hW t htT
    simp only [dist, size_eq] at h1
    refine (integral_fderiv_sq_le_steepness (sv.of_le (by simp))).trans ?_
    linarith
  exact ⟨v, p, h, bar T hT le_rfl v p h.nsOn h.initial_condition⟩

/-- **The certificate with constants.** `G`, `H` and `R` are bounds for the whole time `[0, T]`. -/
theorem certificate_const {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T) {u₀ : Space 3 → Space 3}
    (hu₀ : InitialVelocityConditionPeriodic u₀) {w : Space 3 → ℝ → Space 3} {q : Space 3 → ℝ → ℝ}
    (ha : IsApprox T w q) {G H R : ℝ} (hG : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (w · t) x‖ ≤ G)
    (hH : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (fderiv ℝ (w · t)) x‖ ≤ H)
    (hR : ∀ t ∈ Icc 0 T, ∫ x in box 3, ‖residual nu T w q x t‖ ^ 2 ≤ R)
    (h : Real.exp ((4 * G + 2 * H + nu) * T) * (size (fun x => u₀ x - w x 0) + 3 * R / nu * T) < 16 * nu ^ 2) :
    ∃ v p, LocalNavierStokesPeriodic nu T u₀ v p ∧ ∀ t ∈ Icc 0 T, dist v w t < 16 * nu ^ 2 := by
  have z0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 z0 0)
  have hH0 : 0 ≤ H := (norm_nonneg (fderiv ℝ (fderiv ℝ (w · 0)) 0)).trans (hH 0 z0 0)
  have hR0 : 0 ≤ R := (integral_nonneg fun x => by positivity).trans (hR 0 z0)
  set a := 4 * G + 2 * H + nu with haa
  set Y := size (fun x => u₀ x - w x 0) with hY
  have hY0 : 0 ≤ Y := size_nonneg _
  have ha0 : 0 < a := by positivity
  set K := Real.exp (a * T) with hK
  have hK0 : 0 < K := Real.exp_pos _
  -- a little room
  set ε := (16 * nu ^ 2 - K * (Y + 3 * R / nu * T)) / (2 * (K * (1 + T))) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  have hroom : K * (Y + ε + (3 * R / nu + ε) * T) < 16 * nu ^ 2 := by
    have e : ε * (2 * (K * (1 + T))) = 16 * nu ^ 2 - K * (Y + 3 * R / nu * T) := div_mul_cancel₀ _ (by positivity)
    have : 0 < ε * (K * (1 + T)) := by positivity
    nlinarith
  have hc0 : 0 ≤ 3 * R / nu := by positivity
  let B : ℝ → ℝ := fun t => Real.exp (a * t) * (Y + ε + (3 * R / nu + ε) * t)
  have hBd : ∀ t, HasDerivAt B (a * B t + Real.exp (a * t) * (3 * R / nu + ε)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => a * t) a t := by simpa using (hasDerivAt_id t).const_mul a
    have h2 : HasDerivAt (fun t : ℝ => Y + ε + (3 * R / nu + ε) * t) (3 * R / nu + ε) t := by
      simpa using ((hasDerivAt_id t).const_mul (3 * R / nu + ε)).const_add (Y + ε)
    refine (h1.exp.mul h2).congr_deriv ?_
    simp only [B]
    ring
  have hB0 : B 0 = Y + ε := by simp [B]
  have hBlt : ∀ t ∈ Icc 0 T, B t < 16 * nu ^ 2 := fun t ht => by
    refine lt_of_le_of_lt ?_ hroom
    have h1 : Real.exp (a * t) ≤ K := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 ha0.le)
    have h2 : (3 * R / nu + ε) * t ≤ (3 * R / nu + ε) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have h3 : 0 ≤ (3 * R / nu + ε) * t := mul_nonneg (by positivity) ht.1
    exact mul_le_mul h1 (by linarith) (by positivity) hK0.le
  obtain ⟨v, p, h1, h2⟩ := certificate hnu hT hu₀ ha (G := fun _ => G) (H := fun _ => H) (R := fun _ => R) hG hH hR
    (B := B) (hB0 ▸ lt_add_of_pos_right _ hε0) (fun t _ => (hBd t).continuousAt.continuousWithinAt) (fun t _ => hBd t)
    (fun t ht => by
      have h3 : 1 ≤ Real.exp (a * t) := Real.one_le_exp (mul_nonneg ha0.le ht.1.le)
      have h4 : 3 * R / nu + ε ≤ Real.exp (a * t) * (3 * R / nu + ε) := le_mul_of_one_le_left (by positivity) h3
      linarith) fun t ht => (hBlt t ht).le
  exact ⟨v, p, h1, fun t ht => (h2 t ht).trans_lt (hBlt t ht)⟩

/-! ### For ever -/

/-- A solution on `[0, T]` with `T` beyond `(∫ ‖u₀‖²) / (2 ν³)` goes on for ever. -/
theorem global_of_local {nu T : ℝ} (hnu : 0 < nu) {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (h : LocalNavierStokesPeriodic nu T u₀ v p)
    (hT : (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖u₀ x‖ ^ 2) / (2 * nu ^ 3) < T) :
    ∃ v' p', NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t :=
  trouble_only_early hnu ((h.nsOn.mono (uniqueDiffOn_Ico 0 T) Ico_subset_Icc_self).toHalfOpen h.initial_condition) hT

/-- **A certificate for ever.** If the conditions of `certificate_const` hold up to a time `T` beyond
`(∫ ‖u₀‖²) / (2 ν³)`, then there is a smooth periodic solution from `u₀` for all times, in Clay's own sense. -/
theorem certificate_global {nu T : ℝ} (hnu : 0 < nu) {u₀ : Space 3 → Space 3}
    (hu₀ : InitialVelocityConditionPeriodic u₀) {w : Space 3 → ℝ → Space 3} {q : Space 3 → ℝ → ℝ}
    (ha : IsApprox T w q) {G H R : ℝ} (hG : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (w · t) x‖ ≤ G)
    (hH : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (fderiv ℝ (w · t)) x‖ ≤ H)
    (hR : ∀ t ∈ Icc 0 T, ∫ x in box 3, ‖residual nu T w q x t‖ ^ 2 ≤ R)
    (h : Real.exp ((4 * G + 2 * H + nu) * T) * (size (fun x => u₀ x - w x 0) + 3 * R / nu * T) < 16 * nu ^ 2)
    (hT : (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖u₀ x‖ ^ 2) / (2 * nu ^ 3) < T) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p := by
  have hT0 : 0 < T := lt_of_le_of_lt (div_nonneg (integral_nonneg fun x => by positivity) (by positivity)) hT
  obtain ⟨v, p, h1, -⟩ := certificate_const hnu hT0 hu₀ ha hG hH hR h
  obtain ⟨v', p', h2, -⟩ := global_of_local hnu h1 hT
  exact ⟨v', p', h2⟩

/-- The same in the barrier form, with the shorter time `(1 + log (max 1 (4 π² E' / ν²))) / (8 π² ν)`, where
`E' = ∫ ‖u₀ - mean‖²`. This is the form for use: `G`, `H` and `R` may fade with time. -/
theorem certificate_global_log {nu T : ℝ} (hnu : 0 < nu) {u₀ : Space 3 → Space 3}
    (hu₀ : InitialVelocityConditionPeriodic u₀) {w : Space 3 → ℝ → Space 3} {q : Space 3 → ℝ → ℝ}
    (ha : IsApprox T w q) {G H R B B' : ℝ → ℝ}
    (hG : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (w · t) x‖ ≤ G t)
    (hH : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (fderiv ℝ (w · t)) x‖ ≤ H t)
    (hR : ∀ t ∈ Icc 0 T, ∫ x in box 3, ‖residual nu T w q x t‖ ^ 2 ≤ R t)
    (h0 : size (fun x => u₀ x - w x 0) < B 0)
    (hBc : ContinuousOn B (Icc 0 T)) (hBd : ∀ t ∈ Ioo 0 T, HasDerivAt B (B' t) t)
    (hB' : ∀ t ∈ Ioo 0 T, (4 * G t + 2 * H t + nu) * B t + 3 * R t / nu < B' t)
    (hBlt : ∀ t ∈ Icc 0 T, B t ≤ 16 * nu ^ 2)
    (hT : (1 + Real.log (max 1 (4 * Real.pi ^ 2 * (∫ x in box 3, ‖u₀ x - ∫ y in box 3, u₀ y‖ ^ 2) / nu ^ 2))) /
      (8 * Real.pi ^ 2 * nu) < T) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p := by
  have hT0 : 0 < T := by
    refine lt_of_le_of_lt (div_nonneg ?_ (by positivity)) hT
    have := Real.log_nonneg (le_max_left 1 (4 * Real.pi ^ 2 * (∫ x in box 3, ‖u₀ x - ∫ y in box 3, u₀ y‖ ^ 2) / nu ^ 2))
    linarith
  obtain ⟨v, p, h1, -⟩ := certificate hnu hT0 hu₀ ha hG hH hR h0 hBc hBd hB' hBlt
  obtain ⟨v', p', h2, -⟩ := trouble_only_early_log hnu
    ((h1.nsOn.mono (uniqueDiffOn_Ico 0 T) Ico_subset_Icc_self).toHalfOpen h1.initial_condition) hT
  exact ⟨v', p', h2⟩

end LeanBoard.Certificate
