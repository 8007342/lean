import LeanBoard.NS3D.TimeSet
import LeanBoard.NS3D.ClayTimes
import LeanBoard.NS3D.Defs
import LeanBoard.NS2D.Global
import LeanBoard.Euler2D.Global

/-!
# DRAFT: vanishing viscosity (the inviscid limit `ν → 0⁺`) for smooth periodic flows

**Status: DRAFT, not trusted.** The proposed board statements are `inviscid_limit_3d_local`,
`inviscid_limit_3d_tendsto`, and `inviscid_limit_2d_global` (all unforced, without outside force).
The milestones `V1`, `V3`, `V4`, `V5` have `sorry` here; the end proofs (`V2`, `V6`) from them have none.
Plan: `plan/ns-after-bkm.md`. Known mathematics (Swann 1971, Kato 1972, Masmoudi 2007).
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff Laplacian

namespace LeanBoard.Inviscid

/-! ### Helper: global smooth periodic solutions restrict to `NSOn` -/

/-- A global smooth periodic solution without force gives `NSOn nu (Ici 0) v p`. -/
theorem globalPeriodic_to_nsOn {n : ℕ} {nu : ℝ} {u₀ : Space n → Space n}
    {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ}
    (h : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p) :
    NSOn nu (Ici 0) v p := by
  exact fun t ht =>
    ⟨fun x => by simpa using h.navier_stokes x t ht,
     fun x => h.div_free x t ht,
     fun x => h.velocity_smooth (x, t) ⟨mem_univ _, ht⟩,
     fun x => h.pressure_smooth (x, t) ⟨mem_univ _, ht⟩,
     h.isOnePeriodic_velocity t ht,
     h.isOnePeriodic_pressure t ht⟩

/-! ### Milestones `V1`, `V3`, `V4`, `V5` -/

/-- **V1.** Dimension-free `O(ν)` rate in `L²` on any `[0, T]`: given a smooth periodic Euler solution `(v₀, p₀)` on
`[0, T]`, there is a constant `C ≥ 0` depending only on `(v₀, T)` such that every smooth periodic solution `(v, p)` of
viscosity `nu ≥ 0` starting from the same velocity satisfies `∫_{box n} ‖v x t - v₀ x t‖² ≤ C * nu²`. -/
theorem inviscid_l2_rate {n : ℕ} {T : ℝ} (hT : 0 < T)
    {v₀ : Space n → ℝ → Space n} {p₀ : Space n → ℝ → ℝ} (hv₀ : NSOn 0 (Icc 0 T) v₀ p₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {nu : ℝ}, 0 ≤ nu → ∀ {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ},
      NSOn nu (Icc 0 T) v p → (∀ x, v x 0 = v₀ x 0) →
      ∀ t ∈ Icc 0 T, (∫ x in box n, ‖v x t - v₀ x t‖ ^ 2) ≤ C * nu ^ 2 := by
  sorry

/-- **V3.** Uniform-in-`nu` local 3D existence with uniform `H^m` bounds: for every smooth 1-periodic divergence-free
start `u₀` in space, there is one positive time `T > 0` and one sequence of bounds `M : ℕ → ℝ` (independent of `nu`)
such that for every `nu ≥ 0` there is a smooth periodic solution `(v, p)` on `[0, T]` given by Fourier modes `vHat`
satisfying `sobolevNormSq3 m (vHat t) ≤ M m`. -/
theorem uniform_local_modes3 {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∃ (T : ℝ) (M : ℕ → ℝ), 0 < T ∧ (∀ m, 0 ≤ M m) ∧ ∀ (nu : ℝ), 0 ≤ nu →
      ∃ (vHat : ℝ → Mode3) (v : Space 3 → ℝ → Space 3) (p : Space 3 → ℝ → ℝ),
        LocalNavierStokesPeriodic nu T u₀ v p ∧
        (∀ t ∈ Icc 0 T, RapidDecay3 (vHat t) ∧ IsRealMode3 (vHat t)) ∧
        (∀ x, ∀ t ∈ Icc 0 T, v x t = evalMode3 (vHat t) x) ∧
        (∀ m : ℕ, ∀ t ∈ Icc 0 T, MemH3 (m : ℝ) (vHat t) ∧ sobolevNormSq3 (m : ℝ) (vHat t) ≤ M m) := by
  sorry

/-- **V4.** Parseval `L²` identity for rapid-decay real 3D modes. -/
theorem parseval_mode3_L2 {w : Mode3} (hw : RapidDecay3 w) (hwR : IsRealMode3 w) :
    sobolevNormSq3 0 w = ∫ x in box 3, ‖evalMode3 w x‖ ^ 2 := by
  sorry

/-- **V5a.** Elementary integer-exponent Sobolev interpolation via Cauchy–Schwarz:
`‖w‖_{H^{k+2}}⁴ ≤ ‖w‖_{L²}² · ‖w‖_{H^{2k+4}}²`. -/
theorem sobolevNormSq3_interp {w : Mode3} (hw : RapidDecay3 w) (k : ℕ) :
    sobolevNormSq3 ((k + 2 : ℕ) : ℝ) w ^ 2 ≤
      sobolevNormSq3 0 w * sobolevNormSq3 ((2 * k + 4 : ℕ) : ℝ) w := by
  sorry

/-- **V5b.** Pointwise `C⁰` bound on the difference of two rapid-decay real 3D mode fields in terms of their `L²`
distance and their `H⁴` norms (using `V4`, `V5a` at `k = 0`, and `l1_le_H2_3d`). -/
theorem evalMode3_sub_sup_le_L2_H4 : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (u w : Mode3), RapidDecay3 u → IsRealMode3 u → RapidDecay3 w → IsRealMode3 w →
      ∀ x : Space 3,
        ‖evalMode3 u x - evalMode3 w x‖ ^ 4 ≤
          C₀ * (∫ y in box 3, ‖evalMode3 u y - evalMode3 w y‖ ^ 2) *
            (sobolevNormSq3 4 u + sobolevNormSq3 4 w) := by
  sorry

/-! ### Assembled end theorems (no `sorry` below this line) -/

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

/-- **V6a (3D local inviscid limit, quantitative `L²` and uniform `C⁰`).** For every smooth 1-periodic divergence-free
start `u₀` in space (without force), there is a single time `T > 0` and a single constant `C ≥ 0` (both independent of
`nu`) such that:
1. Smooth periodic solutions on `[0, T]` exist for every viscosity `nu ≥ 0` (including Euler at `nu = 0`).
2. For every `nu ≥ 0`, every smooth periodic solution `(v, p)` of viscosity `nu` on `[0, T]` and every smooth periodic
   Euler solution `(v₀, p₀)` on `[0, T]` starting from `u₀` satisfy, for all `t ∈ [0, T]` and all `x ∈ ℝ³`:
   - `∫_{box 3} ‖v x t - v₀ x t‖² ≤ C * nu²` (`O(ν)` in `L²`), and
   - `‖v x t - v₀ x t‖ ≤ C * √nu` (uniform `O(√ν)` convergence in `C⁰`). -/
theorem inviscid_limit_3d_local {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∃ T : ℝ, 0 < T ∧
      (∀ nu : ℝ, 0 ≤ nu → ∃ v p, PeriodicSolutionOn (Icc 0 T) nu u₀ v p) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {nu : ℝ}, 0 ≤ nu →
        ∀ {v v₀ : Space 3 → ℝ → Space 3} {p p₀ : Space 3 → ℝ → ℝ},
          PeriodicSolutionOn (Icc 0 T) nu u₀ v p →
          PeriodicSolutionOn (Icc 0 T) 0 u₀ v₀ p₀ →
          (∀ t ∈ Icc 0 T, (∫ x in box 3, ‖v x t - v₀ x t‖ ^ 2) ≤ C * nu ^ 2) ∧
          (∀ t ∈ Icc 0 T, ∀ x : Space 3, ‖v x t - v₀ x t‖ ≤ C * Real.sqrt nu) := by
  obtain ⟨T, M, hT, hM0, hex⟩ := uniform_local_modes3 hu₀
  obtain ⟨vHat₀, v₀_ref, p₀_ref, hloc₀, hreg₀, heval₀, hbd₀⟩ := hex 0 le_rfl
  obtain ⟨C_L2, hCL2, hrate⟩ := inviscid_l2_rate hT hloc₀.nsOn
  obtain ⟨C₀, hC₀, hsup⟩ := evalMode3_sub_sup_le_L2_H4
  let C_unif : ℝ := Real.sqrt (Real.sqrt (C₀ * C_L2 * (2 * M 4)))
  let C : ℝ := max C_L2 C_unif
  have hC0 : 0 ≤ C := le_trans hCL2 (le_max_left _ _)
  refine ⟨T, hT, fun nu hnu => ?_, C, hC0, ?_⟩
  · obtain ⟨_, v, p, hloc, -, -, -⟩ := hex nu hnu
    exact ⟨v, p, periodicSolutionOn_Icc.2 hloc⟩
  · intro nu hnu v v₀ p p₀ hv hv₀
    have hlv := periodicSolutionOn_Icc.1 hv
    have hlv₀ := periodicSolutionOn_Icc.1 hv₀
    obtain ⟨vHat, v_ref, p_ref, hloc, hreg, heval, hbd⟩ := hex nu hnu
    have hv_eq : ∀ s ∈ Icc 0 T, ∀ x, v x s = v_ref x s :=
      hlv.nsOn.unique hnu hT hloc.nsOn fun x => (hlv.initial_condition x).trans (hloc.initial_condition x).symm
    have hv₀_eq : ∀ s ∈ Icc 0 T, ∀ x, v₀ x s = v₀_ref x s :=
      hlv₀.nsOn.unique le_rfl hT hloc₀.nsOn fun x => (hlv₀.initial_condition x).trans (hloc₀.initial_condition x).symm
    have hL2 : ∀ t ∈ Icc 0 T, (∫ x in box 3, ‖v x t - v₀ x t‖ ^ 2) ≤ C_L2 * nu ^ 2 := by
      intro t ht
      have hEq : (fun x => ‖v x t - v₀ x t‖ ^ 2) = fun x => ‖v x t - v₀_ref x t‖ ^ 2 := by
        funext x; rw [hv₀_eq t ht x]
      rw [hEq]
      exact hrate hnu hlv.nsOn (fun x => (hlv.initial_condition x).trans (hloc₀.initial_condition x).symm) t ht
    refine ⟨fun t ht => (hL2 t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg nu)), fun t ht x => ?_⟩
    have hpt : ‖v x t - v₀ x t‖ ^ 4 ≤ C₀ * C_L2 * (2 * M 4) * nu ^ 2 := by
      rw [hv_eq t ht x, hv₀_eq t ht x, heval x t ht, heval₀ x t ht]
      have h4 := hsup (vHat t) (vHat₀ t) (hreg t ht).1 (hreg t ht).2 (hreg₀ t ht).1 (hreg₀ t ht).2 x
      have hInt : (∫ y in box 3, ‖evalMode3 (vHat t) y - evalMode3 (vHat₀ t) y‖ ^ 2) ≤ C_L2 * nu ^ 2 := by
        have hEq : (fun y => ‖evalMode3 (vHat t) y - evalMode3 (vHat₀ t) y‖ ^ 2) =
            fun y => ‖v y t - v₀ y t‖ ^ 2 := by
          funext y; rw [hv_eq t ht y, hv₀_eq t ht y, heval y t ht, heval₀ y t ht]
        rw [hEq]
        exact hL2 t ht
      have hH4 : sobolevNormSq3 4 (vHat t) + sobolevNormSq3 4 (vHat₀ t) ≤ 2 * M 4 := by
        have h1 := (hbd 4 t ht).2
        have h2 := (hbd₀ 4 t ht).2
        norm_num at h1 h2
        linarith
      have hInt0 : 0 ≤ ∫ y in box 3, ‖evalMode3 (vHat t) y - evalMode3 (vHat₀ t) y‖ ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have hH4_0 : 0 ≤ sobolevNormSq3 4 (vHat t) + sobolevNormSq3 4 (vHat₀ t) :=
        add_nonneg (sobolevNormSq3_nonneg _ _) (sobolevNormSq3_nonneg _ _)
      calc ‖evalMode3 (vHat t) x - evalMode3 (vHat₀ t) x‖ ^ 4
          ≤ C₀ * (∫ y in box 3, ‖evalMode3 (vHat t) y - evalMode3 (vHat₀ t) y‖ ^ 2) *
              (sobolevNormSq3 4 (vHat t) + sobolevNormSq3 4 (vHat₀ t)) := h4
        _ ≤ C₀ * (C_L2 * nu ^ 2) * (2 * M 4) := by
            have hstep : C₀ * (∫ y in box 3, ‖evalMode3 (vHat t) y - evalMode3 (vHat₀ t) y‖ ^ 2) ≤
                C₀ * (C_L2 * nu ^ 2) := mul_le_mul_of_nonneg_left hInt hC₀.le
            exact mul_le_mul hstep hH4 hH4_0 (by positivity)
        _ = C₀ * C_L2 * (2 * M 4) * nu ^ 2 := by ring
    have hK0 : 0 ≤ C₀ * C_L2 * (2 * M 4) := by have := hM0 4; positivity
    have hsq : ‖v x t - v₀ x t‖ ^ 2 ≤ Real.sqrt (C₀ * C_L2 * (2 * M 4)) * nu := by
      have hle : (‖v x t - v₀ x t‖ ^ 2) ^ 2 ≤ (Real.sqrt (C₀ * C_L2 * (2 * M 4)) * nu) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hK0, ← pow_mul]
        exact hpt
      exact le_of_sq_le_sq hle (by positivity)
    have h1 : ‖v x t - v₀ x t‖ ≤ C_unif * Real.sqrt nu := by
      have hle : ‖v x t - v₀ x t‖ ^ 2 ≤ (C_unif * Real.sqrt nu) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hnu]
        exact hsq
      exact le_of_sq_le_sq hle (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg nu))

/-- **V6b (Uniform `ε–δ` convergence in space-time).** On the common short time `[0, T]`, smooth 3D periodic
Navier–Stokes flows converge uniformly on `ℝ³ × [0, T]` to the smooth Euler flow as `nu → 0⁺`. -/
theorem inviscid_limit_3d_tendsto {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∃ T : ℝ, 0 < T ∧
      (∀ nu : ℝ, 0 ≤ nu → ∃ v p, PeriodicSolutionOn (Icc 0 T) nu u₀ v p) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {nu : ℝ}, 0 ≤ nu → nu < δ →
        ∀ {v v₀ : Space 3 → ℝ → Space 3} {p p₀ : Space 3 → ℝ → ℝ},
          PeriodicSolutionOn (Icc 0 T) nu u₀ v p →
          PeriodicSolutionOn (Icc 0 T) 0 u₀ v₀ p₀ →
          ∀ t ∈ Icc 0 T, ∀ x : Space 3, ‖v x t - v₀ x t‖ < ε := by
  obtain ⟨T, hT, hex, C, hC0, hbd⟩ := inviscid_limit_3d_local hu₀
  refine ⟨T, hT, hex, fun ε hε => ?_⟩
  refine ⟨(ε / (C + 1)) ^ 2, by positivity, fun {nu} hnu hδ {v v₀} {p p₀} hv hv₀ t ht x => ?_⟩
  have h1 := (hbd hnu hv hv₀).2 t ht x
  have hsq : Real.sqrt nu < ε / (C + 1) := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hδ
  calc ‖v x t - v₀ x t‖ ≤ C * Real.sqrt nu := h1
    _ ≤ (C + 1) * Real.sqrt nu := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg nu)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hsq (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

end LeanBoard.Inviscid
