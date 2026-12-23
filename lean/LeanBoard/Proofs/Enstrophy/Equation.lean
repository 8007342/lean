import LeanBoard.Proofs.Enstrophy.Smooth
import LeanBoard.Proofs.Enstrophy.Curl

open ContDiff Set InnerProductSpace
open scoped Laplacian

namespace ClayNavierStokes

theorem vorticity_add {a b : Space 2 → Space 2} {x : Space 2} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) : vorticity (fun y => a y + b y) x = vorticity a x + vorticity b x := by
  simp only [vorticity, fderiv_fun_add ha hb, _root_.add_apply, PiLp.add_apply]
  ring

theorem vorticity_sub {a b : Space 2 → Space 2} {x : Space 2} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) : vorticity (fun y => a y - b y) x = vorticity a x - vorticity b x := by
  simp only [vorticity, fderiv_fun_sub ha hb, _root_.sub_apply, PiLp.sub_apply]
  ring

theorem vorticity_const_smul {a : Space 2 → Space 2} {x : Space 2} (c : ℝ) (ha : DifferentiableAt ℝ a x) :
    vorticity (fun y => c • a y) x = c * vorticity a x := by
  simp only [vorticity, fderiv_fun_const_smul ha, _root_.smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The space derivative of `∂ₜv`, read off the second joint derivative. -/
theorem hasFDerivAt_derivWithin {v : Space 2 → ℝ → Space 2} (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ici 0))
    {t : ℝ} (ht : 0 ≤ t) (x : Space 2) :
    HasFDerivAt (fun y => derivWithin (v y ·) (Ici 0) t)
      ((ContinuousLinearMap.apply ℝ (Space 2) ((0, 1) : Space 2 × ℝ)).comp
        ((fderivWithin ℝ (fderivWithin ℝ (↿v) (halfSpace 2)) (halfSpace 2) (x, t)).comp
          (.inl ℝ (Space 2) ℝ))) x := by
  have h := hasFDerivAt_space (u := fun y s => fderivWithin ℝ (↿v) (halfSpace 2) (y, s))
    (contDiffOn_fderivWithin_joint hv) x ht
  have e : (fun y => derivWithin (v y ·) (Ici 0) t) =
      fun y => ContinuousLinearMap.apply ℝ (Space 2) ((0, 1) : Space 2 × ℝ)
        (fderivWithin ℝ (↿v) (halfSpace 2) (y, t)) :=
    funext fun y => (hasDerivWithinAt_time hv y ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  rw [e]
  exact (ContinuousLinearMap.hasFDerivAt _).comp x h

/-- Space and time derivatives may be exchanged: the vorticity of `∂ₜv` is `∂ₜ` of the vorticity. -/
theorem vorticity_derivWithin {v : Space 2 → ℝ → Space 2} (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ici 0))
    {t : ℝ} (ht : 0 ≤ t) (x : Space 2) :
    vorticity (fun y => derivWithin (v y ·) (Ici 0) t) x =
      derivWithin (fun s => vorticity (v · s) x) (Ici 0) t := by
  have h := hasDerivWithinAt_time (u := fun y s => fderivWithin ℝ (↿v) (halfSpace 2) (y, s))
    (contDiffOn_fderivWithin_joint hv) x ht
  have hs : HasDerivWithinAt (fun s => vorticity (v · s) x) _ (Ici 0) t :=
    (spin.hasFDerivAt.comp_hasDerivWithinAt t h).congr (fun s hs => vorticity_eq_spin hv x hs)
      (vorticity_eq_spin hv x ht)
  have hmem : ((x, t) : Space 2 × ℝ) ∈ halfSpace 2 := ⟨mem_univ _, ht⟩
  have hcl : ((x, t) : Space 2 × ℝ) ∈ closure (interior (halfSpace 2)) := by
    rw [interior_prod_eq, closure_prod_eq, interior_univ, closure_univ, interior_Ici, closure_Ioi]
    exact hmem
  have sym : IsSymmSndFDerivWithinAt ℝ (↿v) (halfSpace 2) (x, t) :=
    (hv (x, t) hmem).isSymmSndFDerivWithinAt (by simp) (uniqueDiffOn_halfSpace 2) hcl hmem
  rw [hs.derivWithin (uniqueDiffOn_Ici 0 t ht), vorticity, (hasFDerivAt_derivWithin hv ht x).fderiv, spin_apply]
  exact congrArg₂ (fun a b : Space 2 => a 1 - b 0) (sym _ _) (sym _ _)

/-- The Laplacian of a smooth field is differentiable. -/
theorem differentiable_laplacian {v : Space 2 → Space 2} (hv : ContDiff ℝ ∞ v) : Differentiable ℝ (Δ v) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have h : Differentiable ℝ (iteratedFDeriv ℝ 2 v) :=
    ((contDiff_infty.1 hv 3).iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).differentiable one_ne_zero
  fun_prop

/-- The gradient of a smooth function is differentiable. -/
theorem differentiable_gradient {p : Space 2 → ℝ} (hp : ContDiff ℝ ∞ p) : Differentiable ℝ (gradient p) :=
  (toDual ℝ (Space 2)).symm.toContinuousLinearEquiv.differentiable.comp
    ((hp.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero)

/-- The vorticity equation in the plane: `∂ₜω + v·∇ω = νΔω`. -/
theorem vorticity_equation {nu : ℝ} {u₀ : Space 2 → Space 2} {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ}
    (hv : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p) {t : ℝ} (ht : 0 ≤ t) (x : Space 2) :
    derivWithin (fun s => vorticity (v · s) x) (Ici 0) t + fderiv ℝ (vorticity (v · t)) x (v x t) =
      nu * Δ (vorticity (v · t)) x := by
  have sv : ContDiff ℝ ∞ (v · t) := contDiff_slice hv.velocity_smooth ht
  have sp : ContDiff ℝ ∞ (p · t) := contDiff_slice hv.pressure_smooth ht
  have dt : DifferentiableAt ℝ (fun y => fderiv ℝ (v · t) y (v y t)) x :=
    (((sv.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) x).clm_apply
      (sv.differentiable (by simp) x)
  have dl := differentiable_laplacian sv x
  have e : (fun y => derivWithin (v y ·) (Ici 0) t + fderiv ℝ (v · t) y (v y t)) =
      fun y => nu • Δ (v · t) y - gradient (p · t) y := by
    funext y
    simpa using hv.navier_stokes y t ht
  have key := congrArg (vorticity · x) e
  simp only at key
  rw [vorticity_add (hasFDerivAt_derivWithin hv.velocity_smooth ht x).differentiableAt dt,
    vorticity_sub (a := fun y => nu • Δ (v · t) y) (dl.const_smul nu) (differentiable_gradient sp x),
    vorticity_const_smul nu dl,
    vorticity_derivWithin hv.velocity_smooth ht,
    vorticity_transport (contDiff_infty.1 sv 2) (fun y => hv.div_free y t ht),
    vorticity_laplacian (contDiff_infty.1 sv 3),
    vorticity_gradient (contDiff_infty.1 sp 2), sub_zero] at key
  exact key

end ClayNavierStokes
