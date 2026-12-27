import LeanBoard.Inviscid.L2Rate
import LeanBoard.NS2D.Global
import LeanBoard.Euler2D.Global

/-!
# `V2`: global-in-time vanishing-viscosity limit (`ν → 0⁺`) for smooth periodic flows in the plane

In two dimensions both Navier–Stokes (`NS2D.ns2d_global_regularity`) and Euler (`Euler2D.plane_euler_global`) have
global smooth periodic solutions without force for every smooth periodic divergence-free initial velocity `u₀`.
Combining those with `V1` (`inviscid_l2_rate`) and uniqueness (`NSOn.unique`) shows that on every `[0, T]` (`T > 0`)
there is a constant `C ≥ 0` (independent of `nu`) such that every global Navier–Stokes solution `(v, p)` and every
global Euler solution `(v₀, p₀)` starting from `u₀` satisfy `∫_{box 2} ‖v x t - v₀ x t‖² ≤ C · nu²` for all
`t ∈ [0, T]`. Plan: `plan/ns-after-bkm.md`. Statements: `LeanBoard/Drafts/InviscidLimit.lean`.
-/

open MeasureTheory Set Filter Topology ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff Laplacian

namespace LeanBoard.Inviscid

/-- A global smooth periodic solution without force gives `NSOn nu (Ici 0) v p`. -/
theorem globalPeriodic_to_nsOn {n : ℕ} {nu : ℝ} {u₀ : Space n → Space n}
    {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ}
    (h : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p) :
    NSOn nu (Ici 0) v p := fun t ht =>
  ⟨fun x => by simpa using h.navier_stokes x t ht,
   fun x => h.div_free x t ht,
   fun x => h.velocity_smooth (x, t) ⟨mem_univ _, ht⟩,
   fun x => h.pressure_smooth (x, t) ⟨mem_univ _, ht⟩,
   h.isOnePeriodic_velocity t ht,
   h.isOnePeriodic_pressure t ht⟩

/-- **V2 (2D global inviscid limit).** For every smooth 1-periodic divergence-free start `u₀` in the plane (without
force): global smooth periodic solutions exist for `nu = 0` and for every `nu > 0`, and on every finite time interval
`[0, T]` (`T > 0`) there is a constant `C ≥ 0` (independent of `nu`) such that every global Navier–Stokes solution
`(v, p)` and every global Euler solution `(v₀, p₀)` starting from `u₀` satisfy
`∫_{box 2} ‖v x t - v₀ x t‖² ≤ C * nu²` for all `t ∈ [0, T]`. -/
theorem inviscid_limit_2d_global {u₀ : Space 2 → Space 2} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    (∃ v₀ p₀, NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v₀ p₀) ∧
    (∀ nu > 0, ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p) ∧
    ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {nu : ℝ}, 0 ≤ nu →
        ∀ {v v₀ : Space 2 → ℝ → Space 2} {p p₀ : Space 2 → ℝ → ℝ},
          NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p →
          NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v₀ p₀ →
          ∀ t ∈ Icc 0 T, (∫ x in box 2, ‖v x t - v₀ x t‖ ^ 2) ≤ C * nu ^ 2 := by
  refine ⟨LeanBoard.Euler2D.plane_euler_global hu₀, fun _ hnu => LeanBoard.NS2D.ns2d_global_regularity hnu hu₀, ?_⟩
  intro T hT
  obtain ⟨v₀_ref, p₀_ref, h₀_ref⟩ := LeanBoard.Euler2D.plane_euler_global hu₀
  have hns₀_ref : NSOn 0 (Icc 0 T) v₀_ref p₀_ref :=
    (globalPeriodic_to_nsOn h₀_ref).mono (uniqueDiffOn_Icc hT) fun _ ht => ht.1
  obtain ⟨C, hC0, hrate⟩ := inviscid_l2_rate hT hns₀_ref
  refine ⟨C, hC0, fun {nu} hnu {v v₀} {p p₀} hv hv₀ t ht => ?_⟩
  have hnsv : NSOn nu (Icc 0 T) v p := (globalPeriodic_to_nsOn hv).mono (uniqueDiffOn_Icc hT) fun _ hs => hs.1
  have hnsv₀ : NSOn 0 (Icc 0 T) v₀ p₀ := (globalPeriodic_to_nsOn hv₀).mono (uniqueDiffOn_Icc hT) fun _ hs => hs.1
  have hv₀_eq : ∀ s ∈ Icc 0 T, ∀ x, v₀ x s = v₀_ref x s :=
    hnsv₀.unique le_rfl hT hns₀_ref fun x => (hv₀.initial_condition x).trans (h₀_ref.initial_condition x).symm
  have hEq : (fun x => ‖v x t - v₀ x t‖ ^ 2) = fun x => ‖v x t - v₀_ref x t‖ ^ 2 := by
    funext x
    rw [hv₀_eq t ht x]
  rw [hEq]
  exact hrate hnu hnsv (fun x => (hv.initial_condition x).trans (h₀_ref.initial_condition x).symm) t ht

end LeanBoard.Inviscid
