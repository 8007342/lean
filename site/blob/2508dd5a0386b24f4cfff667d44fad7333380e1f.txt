import LeanBoard.Inviscid.L2Rate
import LeanBoard.Inviscid.Interp
import LeanBoard.Inviscid.UniformModes
import LeanBoard.NS3D.ClayTimes

/-!
# `V6`: as friction goes to zero, smooth periodic flows in space tend to the flow without friction, for a short time

Known mathematics (Swann 1971, Kato 1972). The time `T` comes from `V3` and is the same for every viscosity. The square
mean of the difference is of order `nu` by `V1`; with the bounds of `V3` in `H⁴` and the inequality `V5` the difference
is at most of order `√nu` everywhere. All this is without outside force, and nothing is said about times after `T`.
Plan: `plan/ns-after-bkm.md`. Statements: `LeanBoard/Drafts/InviscidLimit.lean`.
-/

open Set MeasureTheory ClayNavierStokes LeanBoard.NS3D

namespace LeanBoard.Inviscid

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
    refine ⟨fun t ht => (hL2 t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg nu)),
      fun t ht x => ?_⟩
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
