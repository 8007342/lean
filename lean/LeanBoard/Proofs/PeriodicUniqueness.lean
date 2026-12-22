import LeanBoard.Proofs.PeriodicUniqueness.EnergyDeriv
import LeanBoard.Proofs.PeriodicUniqueness.EnergyEstimate
import LeanBoard.Proofs.PeriodicUniqueness.GradientBound
import LeanBoard.Proofs.PeriodicUniqueness.Gronwall
import LeanBoard.Proofs.PeriodicUniqueness.ZeroIntegral

/-!
# Uniqueness of smooth periodic Navier–Stokes solutions

The energy `E` of the difference of two solutions has `E' ≤ 2 M E`, where `M` bounds the gradient of one of them.
Since `E 0 = 0`, Grönwall gives `E = 0`.
-/

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- Two smooth periodic solutions with the same viscosity `ν ≥ 0`, the same starting flow and the same force have
the same velocity at all times. This holds in every dimension. It does not say that a solution exists. -/
theorem periodic_uniqueness {nu : ℝ} (hnu : 0 ≤ nu) {u₀ : Space n → Space n}
    {f v w : Space n → ℝ → Space n} {p q : Space n → ℝ → ℝ}
    (hv : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ f v p)
    (hw : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ f w q) :
    ∀ t ≥ 0, ∀ x, v x t = w x t := by
  intro t ht x
  obtain ⟨M, -, hM⟩ := exists_fderiv_bound hw.velocity_smooth hw.isOnePeriodic_velocity t
  let d : Space n → ℝ → Space n := fun x s => v x s - w x s
  have hd : ContDiffOn ℝ ∞ (↿d) (univ ×ˢ Ici 0) := hv.velocity_smooth.sub hw.velocity_smooth
  let E : ℝ → ℝ := fun s => ∫ x in box n, ‖d x s‖ ^ 2
  let E' : ℝ → ℝ := fun s => ∫ x in box n, 2 * inner ℝ (derivWithin (d x ·) (Ici 0) s) (d x s)
  have hdE : ∀ s ≥ 0, HasDerivWithinAt E (E' s) (Ici 0) s := fun s hs => hasDerivWithinAt_energy hd hs
  have h0 : E 0 = 0 := by simp [E, d, hv.initial_condition, hw.initial_condition]
  have hnn : ∀ s, 0 ≤ E s := fun s => integral_nonneg fun x => by positivity
  have hle : ∀ s ∈ Icc 0 t, E' s ≤ 2 * M * E s := fun s hs => energy_deriv_le hnu hv hw hs.1 (hM s hs)
  have hE : E t = 0 := eq_zero_of_deriv_le hdE h0 hnn hle t ⟨ht, le_rfl⟩
  have hmk : ContDiffOn ℝ ∞ (fun x : Space n => ((x, t) : Space n × ℝ)) univ :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hc : Continuous (fun x => d x t) := by
    have h := hd.continuousOn.comp hmk.continuousOn (fun x _ => ⟨mem_univ _, ht⟩)
    exact continuousOn_univ.mp h
  have hper : IsOnePeriodic (fun x => d x t) := fun y i => by
    have h1 := hv.isOnePeriodic_velocity t ht y i
    have h2 := hw.isOnePeriodic_velocity t ht y i
    simp only [d] at h1 h2 ⊢
    rw [h1, h2]
  exact sub_eq_zero.mp (eq_zero_of_integral_box hc hper hE x)

end ClayNavierStokes
