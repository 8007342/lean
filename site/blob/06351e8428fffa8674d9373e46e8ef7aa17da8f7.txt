import LeanBoard.Defs.Vorticity
import LeanBoard.Proofs.PeriodicUniqueness.Basic

open ContDiff Set

namespace ClayNavierStokes

/-- Reads the vorticity off the joint derivative in space and time. -/
noncomputable def spin : (Space 2 × ℝ →L[ℝ] Space 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ (Space 2) ((EuclideanSpace.single 0 1, 0) : Space 2 × ℝ)) -
    (EuclideanSpace.proj 0 : Space 2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ (Space 2) ((EuclideanSpace.single 1 1, 0) : Space 2 × ℝ))

theorem spin_apply (A : Space 2 × ℝ →L[ℝ] Space 2) :
    spin A = A (EuclideanSpace.single 0 1, 0) 1 - A (EuclideanSpace.single 1 1, 0) 0 := rfl

theorem uniqueDiffOn_halfSpace (n : ℕ) : UniqueDiffOn ℝ (halfSpace n) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

theorem vorticity_eq_spin {v : Space 2 → ℝ → Space 2} (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ici 0))
    (x : Space 2) {t : ℝ} (ht : 0 ≤ t) :
    vorticity (v · t) x = spin (fderivWithin ℝ (↿v) (halfSpace 2) (x, t)) := by
  rw [vorticity, (hasFDerivAt_space hv x ht).fderiv, spin_apply]
  rfl

theorem contDiffOn_fderivWithin_joint {v : Space 2 → ℝ → Space 2} (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ici 0)) :
    ContDiffOn ℝ ∞ (fderivWithin ℝ (↿v) (halfSpace 2)) (halfSpace 2) :=
  hv.fderivWithin (uniqueDiffOn_halfSpace 2) (by simp)

/-- The vorticity of a smooth flow is smooth in space and time together. -/
theorem contDiffOn_vorticity {v : Space 2 → ℝ → Space 2} (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ici 0)) :
    ContDiffOn ℝ ∞ (↿fun (x : Space 2) (t : ℝ) => vorticity (v · t) x) (univ ×ˢ Ici 0) :=
  (spin.contDiff.comp_contDiffOn (contDiffOn_fderivWithin_joint hv)).congr
    fun z hz => vorticity_eq_spin hv z.1 hz.2

/-- The vorticity of a periodic flow is periodic. -/
theorem IsOnePeriodic.vorticity {v : Space 2 → Space 2} (hv : IsOnePeriodic v) :
    IsOnePeriodic (vorticity v) := by
  intro x i
  simp only [ClayNavierStokes.vorticity, hv.fderiv x i]

end ClayNavierStokes
