import LeanBoard.Proofs.PeriodicUniqueness.Basic

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- A continuous periodic field with zero energy in the box is zero everywhere. -/
theorem eq_zero_of_integral_box {g : Space n → Space n} (hg : Continuous g) (hp : IsOnePeriodic g)
    (h : ∫ x in box n, ‖g x‖ ^ 2 = 0) : ∀ x, g x = 0 := by
  have hae : (fun x => ‖g x‖ ^ 2) =ᵐ[volume.restrict (box n)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun x => by positivity)
      (integrableOn_box (by fun_prop))).1 h
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have hbox : box n = e ⁻¹' pi univ fun _ => Ico (0 : ℝ) 1 := by ext x; simp [box, e]
  have hcl : box n ⊆ closure (interior (box n)) := by
    rw [hbox, ← e.preimage_interior, ← e.preimage_closure, interior_pi_set finite_univ, closure_pi_set]
    refine preimage_mono (pi_mono fun i _ => ?_)
    rw [interior_Ico, closure_Ioo zero_ne_one]
    exact Ico_subset_Icc_self
  have hz := Measure.eqOn_of_ae_eq hae (by fun_prop) continuousOn_const hcl
  intro x
  obtain ⟨m, hm⟩ := exists_add_int_mem_box x
  rw [← hp.add_int m x]
  simpa using hz hm

end ClayNavierStokes
