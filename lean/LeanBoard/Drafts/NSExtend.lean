import Mathlib
import LeanBoard.Defs.ClayNavierStokes
import LeanBoard.NS3D.Defs

/-!
# DRAFT: Phase 2 of `plan/ns-next.md` — bounded enstrophy gives a smooth continuation past `T`

**Status: DRAFT**, kept as the list of planned statements. The statements `X1` to `X5` and `X7` to `X9` are here with
`sorry`; the two assemblies (`X6` and `E4`) follow from them. The proofs are in `lean/LeanBoard/NS3D/`.

The route does not need the limit of the solution at `T`, nor its Fourier modes at later times, nor `H^m` bounds up
to `T`. A smooth start with `|u₀|²_{L²} + |∇u₀|²_{L²} ≤ R` has a smooth solution up to a time `τ` that depends only on
`ν` and `R`. The energy never grows and the enstrophy is bounded, so one `R` serves for every `t₀ < T`. Restart at some
`t₀ > T - τ`. The new solution equals the old one on `[t₀, T)` (uniqueness), so the two can be glued.
The two pressures differ on the overlap by a function of time alone; subtract the value at the origin from both.
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.Drafts.NS3D

open LeanBoard.NS3D

/-! ## Modes: one existence time for all starts with a bounded norm -/

/-- **X1:** M6 with one time and one bound for all starts with `|u₀|²_{H²} ≤ R`. -/
theorem galerkin3_local_H2_bound_uniform {nu : ℝ} (hnu : 0 < nu) (R : ℝ) :
    ∃ T M : ℝ, 0 < T ∧ 0 ≤ M ∧ ∀ u₀ : Mode3, MemH3 2 u₀ → sobolevNormSq3 2 u₀ ≤ R →
      ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
        (∀ t ∈ Icc 0 T, sobolevNormSq3 2 (u t) ≤ M) ∧
        (∫ t in Icc 0 T, sobolevNormSq3 3 (u t)) ≤ M := by
  sorry

/-- **X2:** the same one level lower: the time depends only on `ν` and a bound of `|u₀|²_{H¹}`. -/
theorem galerkin3_local_H1_bound_uniform {nu : ℝ} (hnu : 0 < nu) (R : ℝ) :
    ∃ T M : ℝ, 0 < T ∧ 0 ≤ M ∧ ∀ u₀ : Mode3, MemH3 1 u₀ → sobolevNormSq3 1 u₀ ≤ R →
      ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
        (∀ t ∈ Icc 0 T, sobolevNormSq3 1 (u t) ≤ M) ∧
        (∫ t in Icc 0 T, sobolevNormSq3 2 (u t)) ≤ M := by
  sorry

/-- **X3:** as long as the `H¹` bound holds, the `H²` bound holds. The conclusion is the hypothesis of M7. -/
theorem galerkin3_H2_bound_of_H1 {nu T : ℝ} (hnu : 0 < nu) (hT : 0 ≤ T) {u₀ : Mode3} (hu₀ : MemH3 2 u₀)
    (hH1 : ∃ M₁ : ℝ, ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq3 1 (u t) ≤ M₁) ∧
      (∫ t in Icc 0 T, sobolevNormSq3 2 (u t)) ≤ M₁) :
    ∃ M₂ : ℝ, ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq3 2 (u t) ≤ M₂) ∧
      (∫ t in Icc 0 T, sobolevNormSq3 3 (u t)) ≤ M₂ := by
  sorry

/-- **X4:** M9 on a given interval `[0, T]` on which the `H²` bound holds. M9 is this with the time of M6. -/
theorem diagonal_limit_modes3_on {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T) {u₀ : Mode3}
    (hu₀ : RapidDecay3 u₀) (hu₀R : IsRealMode3 u₀) (hu₀D : IsDivFreeMode3 u₀)
    (hH2 : ∃ M₂ : ℝ, ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq3 2 (u t) ≤ M₂) ∧
      (∫ t in Icc 0 T, sobolevNormSq3 3 (u t)) ≤ M₂) :
    ∃ v : ℝ → Mode3,
      (∀ t ∈ Icc 0 T, RapidDecay3 (v t) ∧ IsRealMode3 (v t) ∧ IsDivFreeMode3 (v t)) ∧
      v 0 = u₀ ∧
      (∀ k i, ContDiffOn ℝ ∞ (fun τ => v τ k i) (Icc 0 T)) ∧
      (∀ j m : ℕ, ∃ M : ℝ, ∀ t ∈ Icc 0 T,
        MemH3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Icc 0 T) t) ∧
        sobolevNormSq3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Icc 0 T) t) ≤ M) ∧
      ∀ t ∈ Icc 0 T, ∀ k : Freq3, ∀ i : Fin 3,
        HasDerivWithinAt (fun τ => v τ k i)
          ((nu : ℂ) * laplacianMode3 (v t) k i - lerayMode3 (advectMode3 (v t) (v t)) k i)
          (Icc 0 T) t := by
  sorry

/-- **X5:** M8 with a bound: the `H¹` norm of the modes comes from the energy and the gradient of the flow. -/
theorem initial_data_to_modes3_H1 {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    (hu₀ : ClayNavierStokes.InitialVelocityConditionPeriodic u₀) :
    ∃ m₀ : Mode3, RapidDecay3 m₀ ∧ IsRealMode3 m₀ ∧ IsDivFreeMode3 m₀ ∧ (∀ x, evalMode3 m₀ x = u₀ x) ∧
      sobolevNormSq3 1 m₀ ≤
        3 * ((∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖u₀ x‖ ^ 2) +
          ∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ u₀ x‖ ^ 2) := by
  sorry

/-- M11, already proved in `NS3D/Reconstruct.lean`; repeated so that the draft builds from the definitions alone. -/
theorem reconstruct_local_solution3 {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T)
    {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    {m₀ : Mode3} (hm₀ : ∀ x, evalMode3 m₀ x = u₀ x)
    {vHat : ℝ → Mode3}
    (hv_reg : ∀ t ∈ Icc 0 T, RapidDecay3 (vHat t) ∧ IsRealMode3 (vHat t) ∧ IsDivFreeMode3 (vHat t))
    (hv_init : vHat 0 = m₀)
    (hv_smooth : ∀ k i, ContDiffOn ℝ ∞ (fun τ => vHat τ k i) (Icc 0 T))
    (hv_dt : ∀ j m : ℕ, ∃ M : ℝ, ∀ t ∈ Icc 0 T,
      MemH3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => vHat τ k i) (Icc 0 T) t) ∧
      sobolevNormSq3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => vHat τ k i) (Icc 0 T) t) ≤ M)
    (hv_ode : ∀ t ∈ Icc 0 T, ∀ k : Freq3, ∀ i : Fin 3,
      HasDerivWithinAt (fun τ => vHat τ k i)
        ((nu : ℂ) * laplacianMode3 (vHat t) k i - lerayMode3 (advectMode3 (vHat t) (vHat t)) k i)
        (Icc 0 T) t) :
    ∃ v p, LocalNavierStokesPeriodic nu T u₀ v p := by
  sorry

/-- **X6:** M12 in the uniform form that a restart needs: one time for all smooth starts whose energy and squared
gradient add up to at most `R`. -/
theorem ns3d_local_regularity_uniform {nu : ℝ} (hnu : 0 < nu) (R : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3,
      ClayNavierStokes.InitialVelocityConditionPeriodic u₀ →
      ((∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖u₀ x‖ ^ 2) +
        ∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ u₀ x‖ ^ 2) ≤ R →
      ∃ v p, LocalNavierStokesPeriodic nu T u₀ v p := by
  obtain ⟨T, M, hT, -, hH1⟩ := galerkin3_local_H1_bound_uniform hnu (3 * R)
  refine ⟨T, hT, fun u₀ hu₀ hR => ?_⟩
  obtain ⟨m₀, hdec, hreal, hdiv, heval, hm⟩ := initial_data_to_modes3_H1 hu₀
  have h1 : MemH3 1 m₀ := by simpa using hdec 1
  have h2 : MemH3 2 m₀ := by simpa using hdec 2
  have hH2 := galerkin3_H2_bound_of_H1 hnu hT.le h2 ⟨M, hH1 m₀ h1 (hm.trans (by linarith))⟩
  obtain ⟨vHat, hv_reg, hv_init, hv_smooth, hv_dt, hv_ode⟩ :=
    diagonal_limit_modes3_on hnu hT hdec hreal hdiv hH2
  exact reconstruct_local_solution3 hnu hT heval hv_reg hv_init hv_smooth hv_dt hv_ode

/-! ## Physical space: energy, uniqueness, restart, glue -/

/-- **X7:** the energy of a smooth periodic solution on `[0, T)` never exceeds that of the start. -/
theorem halfOpen_energy_le {nu T : ℝ} (hnu : 0 ≤ nu)
    {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    {v : ClayNavierStokes.Space 3 → ℝ → ClayNavierStokes.Space 3} {p : ClayNavierStokes.Space 3 → ℝ → ℝ}
    (hsol : HalfOpenNavierStokesPeriodic nu T u₀ v p) {t : ℝ} (ht : t ∈ Ico 0 T) :
    (∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖v x t‖ ^ 2) ≤
      ∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖u₀ x‖ ^ 2 := by
  sorry

/-- **X8:** two smooth periodic solutions on `[0, T]` with the same start have the same velocity. -/
theorem local_uniqueness {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T)
    {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    {v w : ClayNavierStokes.Space 3 → ℝ → ClayNavierStokes.Space 3} {p q : ClayNavierStokes.Space 3 → ℝ → ℝ}
    (hv : LocalNavierStokesPeriodic nu T u₀ v p) (hw : LocalNavierStokesPeriodic nu T u₀ w q) :
    ∀ t ∈ Icc 0 T, ∀ x, v x t = w x t := by
  sorry

/-- **X9:** a solution on `[0, T)` and a solution on `[0, τ]` that starts from it at the time `t₀`, with
`t₀ < T < t₀ + τ`, together give a solution on `[0, t₀ + τ]`. -/
theorem glue_restart {nu T t₀ τ : ℝ} (hnu : 0 ≤ nu) (ht₀ : t₀ ∈ Ico 0 T) (hτ : T < t₀ + τ)
    {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    {v w : ClayNavierStokes.Space 3 → ℝ → ClayNavierStokes.Space 3} {p q : ClayNavierStokes.Space 3 → ℝ → ℝ}
    (hv : HalfOpenNavierStokesPeriodic nu T u₀ v p) (hw : LocalNavierStokesPeriodic nu τ (v · t₀) w q) :
    ∃ v' p', LocalNavierStokesPeriodic nu (t₀ + τ) u₀ v' p' ∧ ∀ x, ∀ t ∈ Ico (0 : ℝ) T, v' x t = v x t := by
  sorry

/-- A solution at a fixed time is an allowed start. -/
theorem halfOpen_slice {nu T : ℝ} {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    {v : ClayNavierStokes.Space 3 → ℝ → ClayNavierStokes.Space 3} {p : ClayNavierStokes.Space 3 → ℝ → ℝ}
    (hsol : HalfOpenNavierStokesPeriodic nu T u₀ v p) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ClayNavierStokes.InitialVelocityConditionPeriodic (v · t) := by
  refine ⟨⟨fun x => hsol.div_free x t ht, ?_⟩, hsol.isOnePeriodic_velocity t ht⟩
  exact contDiffOn_univ.1 (hsol.velocity_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    fun _ _ => ⟨mem_univ _, ht⟩)

/-- **E4 (Phase 2 Target):** Bounded enstrophy on `[0, T)` implies smooth continuation past `T`
for 3D periodic Navier–Stokes. -/
theorem ns3d_bounded_enstrophy_extends {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T)
    {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    (hu₀ : ClayNavierStokes.InitialVelocityConditionPeriodic u₀)
    {v : ClayNavierStokes.Space 3 → ℝ → ClayNavierStokes.Space 3}
    {p : ClayNavierStokes.Space 3 → ℝ → ℝ}
    (hsol : HalfOpenNavierStokesPeriodic nu T u₀ v p)
    (henst : ∃ E : ℝ, ∀ t ∈ Ico (0 : ℝ) T,
      (∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1},
        ‖fderiv ℝ (v · t) x‖ ^ 2) ≤ E) :
    ∃ δ v' p', 0 < δ ∧ LocalNavierStokesPeriodic nu (T + δ) u₀ v' p' ∧
      (∀ x, ∀ t ∈ Ico (0 : ℝ) T, v' x t = v x t) := by
  have _ := hu₀
  obtain ⟨E, hE⟩ := henst
  obtain ⟨τ, hτ, hloc⟩ := ns3d_local_regularity_uniform hnu
    ((∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖u₀ x‖ ^ 2) + E)
  have ht₀ : max 0 (T - τ / 2) ∈ Ico 0 T := ⟨le_max_left _ _, max_lt hT (by linarith)⟩
  have hlt : T < max 0 (T - τ / 2) + τ := by linarith [le_max_right 0 (T - τ / 2)]
  obtain ⟨w, q, hw⟩ := hloc _ (halfOpen_slice hsol ht₀)
    (add_le_add (halfOpen_energy_le hnu.le hsol ht₀) (hE _ ht₀))
  obtain ⟨v', p', h1, h2⟩ := glue_restart hnu.le ht₀ hlt hsol hw
  refine ⟨max 0 (T - τ / 2) + τ - T, v', p', by linarith, ?_, h2⟩
  rwa [add_sub_cancel]

end LeanBoard.Drafts.NS3D
