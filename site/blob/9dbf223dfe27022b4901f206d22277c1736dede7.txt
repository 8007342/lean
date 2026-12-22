import LeanBoard.Proofs.PeriodicUniqueness.Basic

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- If `E' ≤ K E`, `E 0 = 0` and `E ≥ 0`, then `E = 0`. -/
theorem eq_zero_of_deriv_le {E E' : ℝ → ℝ} {K T : ℝ} (hE : ∀ t ≥ 0, HasDerivWithinAt E (E' t) (Ici 0) t)
    (h0 : E 0 = 0) (hnn : ∀ t, 0 ≤ E t) (hle : ∀ t ∈ Icc 0 T, E' t ≤ K * E t) :
    ∀ t ∈ Icc 0 T, E t = 0 := by
  intro t ht
  have h := le_gronwallBound_of_liminf_deriv_right_le (f := E) (f' := E') (δ := 0) (K := K) (ε := 0)
    (a := 0) (b := T) (fun s hs => (hE s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs r hr => ((hE s hs.1).mono (Ici_subset_Ici.mpr hs.1)).liminf_right_slope_le hr)
    h0.le (fun s hs => by simpa using hle s ⟨hs.1, hs.2.le⟩) t ht
  have : gronwallBound 0 K 0 (t - 0) = 0 := by simp [gronwallBound_ε0]
  exact le_antisymm (h.trans this.le) (hnn t)

end ClayNavierStokes
