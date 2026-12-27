import LeanBoard.BKM.LogBound
import LeanBoard.Euler2D.Local

/-!
# `K4`: a local solution whose time depends only on the energy and the third derivatives

For every viscosity `ν ≥ 0`, with one time for all of them. `Euler2D/Local.lean` has the bound for the cut-off waves.
The size of the start in `H³` comes from Parseval. Plan: `plan/bkm.md`.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D LeanBoard.NS3D.FourierBridge3
open scoped ContDiff

namespace LeanBoard.BKM

private lemma entry_le {u : Space 3 → Space 3} (hu : ContDiff ℝ ∞ u) (a j : Fin 3) :
    ∫ x in box 3, ‖partialDeriv3 j (lap3 fun x => (u x a : ℂ)) x‖ ^ 2 ≤ 9 * third u := by
  have ha : ContDiff ℝ ∞ fun x => u x a := (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp hu
  have h2 := fun l => D_contDiff (D_contDiff hu l) l
  have hs : ContDiff ℝ ∞ fun x => ∑ l, D l (D l fun x => u x a) x :=
    ContDiff.sum fun l _ => D_contDiff (D_contDiff ha l) l
  have e : ∀ x, ‖partialDeriv3 j (lap3 fun x => (u x a : ℂ)) x‖ ^ 2 = (∑ l, D j (D l (D l u)) x a) ^ 2 := fun x => by
    rw [lap3_ofReal ha, partialDeriv3_ofReal hs, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      D_sum _ fun l => D_contDiff (D_contDiff ha l) l]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [funext fun x => D_apply hu l a x, funext fun x => D_apply (D_contDiff hu l) l a x, D_apply (h2 l)]
  have hc : ∀ l, Continuous (D j (D l (D l u))) := fun l => (D_contDiff (h2 l) j).continuous
  simp only [e]
  calc ∫ x in box 3, (∑ l, D j (D l (D l u)) x a) ^ 2 ≤ ∫ x in box 3, 3 * ∑ l, ‖D j (D l (D l u)) x‖ ^ 2 := by
        refine integral_mono (integrableOn_box (by fun_prop)) (integrableOn_box (by fun_prop)) fun x => ?_
        have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3))) (f := fun l => D j (D l (D l u)) x a)
        simp only [Finset.card_univ, Fintype.card_fin] at h
        push_cast at h
        refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (by norm_num))
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le _ a) 2
    _ = 3 * ∑ l, ∫ x in box 3, ‖D j (D l (D l u)) x‖ ^ 2 := by
        have hi : ∀ l, IntegrableOn (fun x => ‖D j (D l (D l u)) x‖ ^ 2) (box 3) := fun l =>
          integrableOn_box ((hc l).norm.pow 2)
        rw [integral_const_mul, integral_finsetSum _ fun l _ => hi l]
    _ ≤ 3 * ∑ _l : Fin 3, third u := by
        gcongr
        exact le_third u _ _ _
    _ = _ := by simp; ring

/-- **K4.** A local solution for every viscosity `nu ≥ 0`, for a time that depends only on the energy and the size of
the third derivatives. -/
theorem local_of_third (R : ℝ) : ∃ τ : ℝ, 0 < τ ∧ ∀ (nu : ℝ) (u₀ : Space 3 → Space 3), 0 ≤ nu →
    InitialVelocityConditionPeriodic u₀ → (∫ x in box 3, ‖u₀ x‖ ^ 2) + third u₀ ≤ R →
    ∃ v p, LocalNavierStokesPeriodic nu τ u₀ v p := by
  obtain ⟨τ, hτ, h⟩ := Euler2D.galerkin3_Hm_local (324 * R)
  refine ⟨τ, hτ, fun nu u₀ hnu hu₀ hR => ?_⟩
  obtain ⟨m₀, hm, hdec, hreal, hdiv, heval⟩ := initial_data_to_modes3_coeff hu₀
  have hE : 0 ≤ ∫ x in box 3, ‖u₀ x‖ ^ 2 := integral_nonneg fun x => by positivity
  have hsize : sobolevNormSq3 3 m₀ ≤ 324 * R := by
    refine (sobolevNormSq3_three_le hu₀ hm).trans ?_
    have h1 := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin 3))) =>
      Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => entry_le hu₀.smooth a j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    linarith
  obtain ⟨vHat, hv_reg, hv_init, hv_smooth, hv_dt, hv_ode⟩ := diagonal_limit_modes3_of_Hm hnu hτ hdec hreal hdiv
    fun m => (h m₀ hdec hsize m).imp fun M hM N u hu => hM nu N u hnu hu
  exact reconstruct_solution3 hτ heval hv_reg hv_init hv_smooth hv_dt hv_ode

end LeanBoard.BKM
