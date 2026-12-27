import LeanBoard.NS3D.SlowModes
import LeanBoard.NS3D.InitialH1
import LeanBoard.NS3D.TimeSet
import LeanBoard.NS3D.Compactness
import LeanBoard.NS3D.Reconstruct
import LeanBoard.NS3D.ClayTimes

/-!
# Slow periodic flows in space stay smooth for ever

`SlowModes.lean` bounds the cut-off solutions on every interval `[0, T]`. So the short-time construction gives a smooth
solution on every `[0, T]`, and by uniqueness these are pieces of one solution for all times. This says nothing about
flows above the bound. Statement: `LeanBoard/Drafts/NS3DSmall.lean`.
-/

open MeasureTheory Set

namespace LeanBoard.NS3D

open ClayNavierStokes

/-- Solutions on every `[0, T]` with one start are pieces of a solution for all times, in Clay's own sense. -/
theorem global_of_every_time {nu : ℝ} (hnu : 0 ≤ nu) {u₀ : Space 3 → Space 3}
    (h : ∀ T : ℝ, 0 < T → ∃ v p, LocalNavierStokesPeriodic nu T u₀ v p) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p := by
  choose V P hVP using fun n : ℕ => h ((n : ℝ) + 1) (by positivity)
  have hns := fun n => (hVP n).nsOn
  -- an earlier piece agrees with a later one
  have hv : ∀ m n : ℕ, m ≤ n → ∀ s ∈ Icc (0 : ℝ) (m + 1), ∀ x, V m x s = V n x s := fun m n hmn => by
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hc : (m : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    exact (hns m).unique hnu hm ((hns n).mono (uniqueDiffOn_Icc hm) (Icc_subset_Icc_right hc))
      fun x => ((hVP m).initial_condition x).trans ((hVP n).initial_condition x).symm
  have hp : ∀ m n : ℕ, m ≤ n → ∀ s ∈ Icc (0 : ℝ) (m + 1), ∀ x, P m x s - P m 0 s = P n x s - P n 0 s :=
    fun m n hmn s hs x => by
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hc : (m : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hmn
      exact (hns m).pressure_eq ((hns n).mono (uniqueDiffOn_Icc hm) (Icc_subset_Icc_right hc)) (hv m n hmn) hs x
  let v : Space 3 → ℝ → Space 3 := fun x t => V ⌊t⌋₊ x t
  let p : Space 3 → ℝ → ℝ := fun x t => P ⌊t⌋₊ x t - P ⌊t⌋₊ 0 t
  have hon : NSOn nu (Ici 0) v p := fun t ht => by
    have ht0 : (0 : ℝ) ≤ t := ht
    have hlt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have hfl : ∀ s ∈ Iio ((⌊t⌋₊ : ℝ) + 1), 0 ≤ s → ⌊s⌋₊ ≤ ⌊t⌋₊ := fun s hs h0 =>
      Nat.lt_succ_iff.1 ((Nat.floor_lt h0).2 (by exact_mod_cast hs))
    have hmem : ∀ s, 0 ≤ s → s ∈ Icc (0 : ℝ) ((⌊s⌋₊ : ℝ) + 1) := fun s h0 => ⟨h0, (Nat.lt_floor_add_one s).le⟩
    exact ((hns ⌊t⌋₊).normalize t (hmem t ht0)).congr isOpen_Iio hlt (hmem t ht0)
      (fun s hs => ⟨fun h => h.1, fun h => ⟨h, le_of_lt hs⟩⟩)
      (fun s hs hsJ x => hv _ _ (hfl s hs hsJ.1) s (hmem s hsJ.1) x)
      fun s hs hsJ x => hp _ _ (hfl s hs hsJ.1) s (hmem s hsJ.1) x
  refine ⟨v, p, periodicSolutionOn_Ici.1 ⟨fun x t ht => (hon t ht).eqn x, fun x t ht => (hon t ht).div_free x,
    fun x => ?_, fun z hz => (hon z.2 hz.2).vel z.1, fun z hz => (hon z.2 hz.2).pre z.1,
    fun t ht => (hon t ht).per_v, fun t ht => (hon t ht).per_p⟩⟩
  exact (hVP _).initial_condition x

/-- **Slow flows in space stay smooth for ever.** If the integral of the squared gradient of a smooth, divergence-free
start with period 1 over one box is at most `nu ^ 2`, then a smooth periodic solution without force starts from it, for
all times `t ≥ 0`. The mean velocity needs no bound. -/
theorem ns3d_slow_global {nu : ℝ} (hnu : 0 < nu) {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀)
    (hslow : (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ u₀ x‖ ^ 2) ≤ nu ^ 2) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p := by
  obtain ⟨m₀, hdec, hreal, hdiv, heval, hm⟩ := initial_data_to_modes3_grad hu₀
  have h0 : MemH3 0 m₀ := by simpa using hdec 0
  have h2 : MemH3 2 m₀ := by simpa using hdec 2
  have hG : ∀ N : ℕ, ∑ k ∈ freqBox3 N, freqNormSq3 k * vecNormSq3 (m₀ k) ≤ Real.pi ^ 2 * nu ^ 2 / 52 := fun N => by
    have h := (hm (freqBox3 N)).trans (mul_le_mul_of_nonneg_left hslow (by norm_num))
    generalize ∑ k ∈ freqBox3 N, freqNormSq3 k * vecNormSq3 (m₀ k) = G at h ⊢
    have h9 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hn : 0 ≤ nu ^ 2 := sq_nonneg nu
    have h1 : 12 * G ≤ nu ^ 2 := by
      rcases le_or_gt G 0 with hG | hG
      · linarith
      · nlinarith
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  refine global_of_every_time hnu.le fun T hT => ?_
  obtain ⟨vHat, hv_reg, hv_init, hv_smooth, hv_dt, hv_ode⟩ := diagonal_limit_modes3_on hnu hT hdec hreal hdiv
    (galerkin3_H2_bound_of_H1 hnu hT.le h2 (galerkin3_slow_H1_bound hnu hT.le h0 hG))
  exact reconstruct_local_solution3 hnu hT heval hv_reg hv_init hv_smooth hv_dt hv_ode

/-- The same with a constant that is chosen first: one `c > 0` serves for every viscosity and every start. -/
theorem ns3d_slow_global_exists_const : ∃ c : ℝ, 0 < c ∧ ∀ nu : ℝ, 0 < nu → ∀ u₀ : Space 3 → Space 3,
    InitialVelocityConditionPeriodic u₀ →
    (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ u₀ x‖ ^ 2) ≤ c * nu ^ 2 →
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p :=
  ⟨1, one_pos, fun _ hnu _ hu₀ h => ns3d_slow_global hnu hu₀ (by rwa [one_mul] at h)⟩

end LeanBoard.NS3D
