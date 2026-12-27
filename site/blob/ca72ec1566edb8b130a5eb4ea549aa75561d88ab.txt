import Mathlib
import LeanBoard.Proofs.Enstrophy.Equation
import LeanBoard.HeightIndep.MaxPrinciple
import LeanBoard.BKM.Calculus

/-!
# In the plane, the greatest spin never grows (`ν ≥ 0`)

Row C of `research/lean/flow-candidates.md`: for every smooth periodic 2D flow solving the
unforced Navier–Stokes (`nu > 0`) or Euler (`nu = 0`) equations, the vorticity satisfies
`∂ₜω + (v · ∇)ω = ν Δω` (`ClayNavierStokes.vorticity_equation`). Applying the 2D parabolic
maximum principle (`LeanBoard.HeightIndep.parabolic_max_principle_torus2`) to `(ω - c)²`
shows that the range of the vorticity cannot widen, and in particular `sup_x |ω(x, t)|` is
non-increasing in time for every `nu ≥ 0`.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.HeightIndep
open scoped ContDiff Laplacian

namespace LeanBoard.PlaneSpin

/-! ### Calculus helpers -/

private lemma partialD_sub_const {g : Space 2 → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) (j : Fin 2) :
    partialD j (fun y => g y - c) = partialD j g := by
  have := partialD_sub (hg.of_le (by simp)) (contDiff_const (c := c)) j
  funext x
  have hx := congrFun this x
  simpa [partialD] using hx

private lemma laplacian_sub_const {g : Space 2 → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) (x : Space 2) :
    Δ (fun y => g y - c) x = Δ g x := by
  have h1 : ContDiff ℝ 2 (fun y => g y - c) := (hg.sub contDiff_const).of_le (by simp)
  have h2 : ContDiff ℝ 2 g := hg.of_le (by simp)
  rw [laplacian_eq_partialD h1, laplacian_eq_partialD h2,
    partialD_sub_const hg c 0, partialD_sub_const hg c 1]

private lemma partialD_sq_eq {g : Space 2 → ℝ} (hg : ContDiff ℝ ∞ g) (j : Fin 2) :
    partialD j (fun y => g y ^ 2) = fun y => 2 * g y * partialD j g y := by
  funext y
  have h := partialD_mul (hg.of_le (by simp)) (hg.of_le (by simp)) j y
  have hsq : (fun z => g z ^ 2) = fun z => g z * g z := funext fun z => sq (g z)
  rw [hsq, h]
  ring

/-- The Laplacian of the square of a smooth scalar field on `ℝ²`. -/
lemma laplacian_sq_2d {g : Space 2 → ℝ} (hg : ContDiff ℝ ∞ g) (x : Space 2) :
    Δ (fun y => g y ^ 2) x =
      2 * g x * Δ g x + 2 * (partialD 0 g x ^ 2 + partialD 1 g x ^ 2) := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hsq2 : ContDiff ℝ 2 (fun y => g y ^ 2) := (hg.pow 2).of_le (by simp)
  have hstep : ∀ j : Fin 2, partialD j (partialD j (fun y => g y ^ 2)) x =
      2 * g x * partialD j (partialD j g) x + 2 * partialD j g x ^ 2 := fun j => by
    rw [partialD_sq_eq hg j]
    have h2g : ContDiff ℝ 1 (fun y => 2 * g y) := (contDiff_const.mul hg).of_le (by simp)
    have hdg : ContDiff ℝ 1 (partialD j g) := contDiff_partialD hg (by simp) j
    have hm := partialD_mul h2g hdg j x
    have hd2g : partialD j (fun y => 2 * g y) x = 2 * partialD j g x := by
      rw [partialD_mul contDiff_const (hg.of_le (by simp)) j x]
      simp [partialD]
    rw [hm, hd2g]
    ring
  rw [laplacian_eq_partialD hsq2, laplacian_eq_partialD hg2]
  dsimp only
  rw [hstep 0, hstep 1]
  ring

private lemma fderiv_sq_sub_const {g : Space 2 → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) (y d : Space 2) :
    fderiv ℝ (fun z => (g z - c) ^ 2) y d = 2 * (g y - c) * fderiv ℝ g y d := by
  have hd : HasFDerivAt (fun z => g z - c) (fderiv ℝ g y) y :=
    (hg.differentiable (by simp) y).hasFDerivAt.sub_const c
  have hmul := (hd.fun_mul hd).fderiv
  have hsq : (fun z => (g z - c) ^ 2) = fun z => (g z - c) * (g z - c) := funext fun z => sq _
  rw [hsq, hmul]
  change (g y - c) * fderiv ℝ g y d + (g y - c) * fderiv ℝ g y d = _
  ring

private lemma deriv_sq_sub_const {g : ℝ → ℝ} {c s : ℝ} (hg : DifferentiableAt ℝ g s) :
    deriv (fun r => (g r - c) ^ 2) s = 2 * (g s - c) * deriv g s := by
  have hd : HasDerivAt (fun r => g r - c) (deriv g s) s := hg.hasDerivAt.sub_const c
  have hmul := (hd.fun_mul hd).deriv
  have hsq : (fun r => (g r - c) ^ 2) = fun r => (g r - c) * (g r - c) := funext fun r => sq _
  rw [hsq, hmul]
  ring

/-! ### Shifted vorticity bound via the 2D parabolic maximum principle -/

/-- For any `nu ≥ 0` and any center `c : ℝ`, if `|ω(x, 0) - c| ≤ M` everywhere, then
`|ω(x, t) - c| ≤ M` for all `t ≥ 0` and all `x : Space 2`. -/
theorem vorticity_shifted_bound {nu c M : ℝ} (hnu : 0 ≤ nu) (hM : 0 ≤ M)
    {u₀ : Space 2 → Space 2} {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ}
    (hv : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p)
    (h0 : ∀ x, |vorticity u₀ x - c| ≤ M) :
    ∀ t ≥ 0, ∀ x, |vorticity (v · t) x - c| ≤ M := by
  intro t ht x
  set S : ℝ := t + 1
  have hS : 0 < S := by linarith
  have hF_smooth : ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => (vorticity (v · z.2) z.1 - c) ^ 2)
      (univ ×ˢ Icc 0 S) :=
    (((contDiffOn_vorticity hv.velocity_smooth).mono (prod_mono_right Icc_subset_Ici_self)).sub
      contDiffOn_const).pow 2
  have hF_per : ∀ s ∈ Icc 0 S, IsOnePeriodic (fun y => (vorticity (v · s) y - c) ^ 2) :=
    fun s hs y i => by
      dsimp only
      rw [(hv.isOnePeriodic_velocity s hs.1).vorticity y i]
  have hF_nonneg : ∀ s ∈ Icc 0 S, ∀ y, 0 ≤ (vorticity (v · s) y - c) ^ 2 := fun _ _ _ => sq_nonneg _
  have hF0 : ∀ y, (vorticity (v · 0) y - c) ^ 2 ≤ M ^ 2 := fun y => by
    have heq : (v · 0) = u₀ := funext hv.initial_condition
    rw [heq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h0 y) 2
  have hPDE : ∀ s ∈ Ioo 0 S, ∀ y,
      deriv (fun r => (vorticity (v · r) y - c) ^ 2) s +
        fderiv ℝ (fun z => (vorticity (v · s) z - c) ^ 2) y (v y s) -
        nu * Δ (fun z => (vorticity (v · s) z - c) ^ 2) y ≤
      0 * (vorticity (v · s) y - c) ^ 2 := by
    intro s hs y
    have hs_nonneg : 0 ≤ s := hs.1.le
    have hvort_smooth : ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => vorticity (v · z.2) z.1)
        (univ ×ˢ Icc 0 S) :=
      (contDiffOn_vorticity hv.velocity_smooth).mono (prod_mono_right Icc_subset_Ici_self)
    have hvort_slice : ContDiff ℝ ∞ (vorticity (v · s)) :=
      contDiffOn_univ.1 (hvort_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun _ _ => ⟨mem_univ _, Ioo_subset_Icc_self hs⟩)
    have hvort_t_diff : DifferentiableAt ℝ (fun r => vorticity (v · r) y) s := by
      have hcomp : ContDiffOn ℝ ∞ (fun r => vorticity (v · r) y) (Icc 0 S) :=
        hvort_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun r hr => ⟨mem_univ _, hr⟩
      exact (hcomp.contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt (by simp)
    have hdt_F : deriv (fun r => (vorticity (v · r) y - c) ^ 2) s =
        2 * (vorticity (v · s) y - c) * derivWithin (fun r => vorticity (v · r) y) (Ici 0) s := by
      rw [deriv_sq_sub_const hvort_t_diff, derivWithin_of_mem_nhds (Ici_mem_nhds hs.1)]
    have hdx_F : fderiv ℝ (fun z => (vorticity (v · s) z - c) ^ 2) y (v y s) =
        2 * (vorticity (v · s) y - c) * fderiv ℝ (vorticity (v · s)) y (v y s) :=
      fderiv_sq_sub_const hvort_slice c y (v y s)
    have hlap_F : Δ (fun z => (vorticity (v · s) z - c) ^ 2) y =
        2 * (vorticity (v · s) y - c) * Δ (vorticity (v · s)) y +
        2 * (partialD 0 (fun z => vorticity (v · s) z - c) y ^ 2 +
             partialD 1 (fun z => vorticity (v · s) z - c) y ^ 2) := by
      rw [laplacian_sq_2d (hvort_slice.sub contDiff_const) y, laplacian_sub_const hvort_slice c y]
    have hvort_eq := vorticity_equation hv hs_nonneg y
    rw [hdt_F, hdx_F, hlap_F]
    have hgrad_nonneg : 0 ≤ partialD 0 (fun z => vorticity (v · s) z - c) y ^ 2 +
        partialD 1 (fun z => vorticity (v · s) z - c) y ^ 2 := by positivity
    have hcancel := congrArg (fun z => 2 * (vorticity (v · s) y - c) * z) hvort_eq
    linarith [mul_nonneg hnu hgrad_nonneg]
  have hbound := parabolic_max_principle_torus2 hnu hS (sq_nonneg M)
    hF_smooth hF_per hF_nonneg hF0 hPDE t ⟨ht, by linarith⟩ x
  have hsq : |vorticity (v · t) x - c| ^ 2 ≤ M ^ 2 := by
    rw [sq_abs]
    simpa using hbound
  exact (sq_le_sq₀ (abs_nonneg _) hM).1 hsq

/-! ### Main theorems -/

/-- **Row C:** In the plane, the maximum spin never exceeds its initial bound, for every `ν ≥ 0`. -/
theorem plane_max_spin_le {nu M : ℝ} (hnu : 0 ≤ nu) (hM : 0 ≤ M)
    {u₀ : Space 2 → Space 2} {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ}
    (hv : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p)
    (h0 : ∀ x, |vorticity u₀ x| ≤ M) :
    ∀ t ≥ 0, ∀ x, |vorticity (v · t) x| ≤ M := by
  simpa using vorticity_shifted_bound hnu hM hv (c := 0) (by simpa using h0)

/-- The full range `[m, M]` of the vorticity is preserved for all `t ≥ 0` and all `ν ≥ 0`. -/
theorem plane_spin_range_preserved {nu m M : ℝ} (hnu : 0 ≤ nu) (hmM : m ≤ M)
    {u₀ : Space 2 → Space 2} {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ}
    (hv : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p)
    (h0 : ∀ x, m ≤ vorticity u₀ x ∧ vorticity u₀ x ≤ M) :
    ∀ t ≥ 0, ∀ x, m ≤ vorticity (v · t) x ∧ vorticity (v · t) x ≤ M := by
  have hrad : 0 ≤ (M - m) / 2 := by linarith
  have hshift : ∀ x, |vorticity u₀ x - (m + M) / 2| ≤ (M - m) / 2 := fun x => by
    rw [abs_le]
    exact ⟨by linarith [(h0 x).1], by linarith [(h0 x).2]⟩
  intro t ht x
  have hres := abs_le.1 (vorticity_shifted_bound hnu hrad hv hshift t ht x)
  exact ⟨by linarith [hres.1], by linarith [hres.2]⟩

/-- Shifting a global unforced periodic solution forward in time by `s ≥ 0`. -/
theorem nsPeriodic_shift {nu s : ℝ} (hs : 0 ≤ s)
    {u₀ : Space 2 → Space 2} {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ}
    (hv : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p) :
    NavierStokesExistenceAndSmoothnessPeriodic nu (v · s) 0
      (fun x r => v x (s + r)) (fun x r => p x (s + r)) where
  navier_stokes x r hr := by
    have hshift_maps : MapsTo (fun u : ℝ => s + u) (Ici 0) (Ici 0) :=
      fun u hu => add_nonneg hs hu
    have hdt_eq : derivWithin (fun u => v x (s + u)) (Ici 0) r =
        derivWithin (v x ·) (Ici 0) (s + r) := by
      have hv_time : ContDiffOn ℝ ∞ (v x ·) (Ici 0) :=
        hv.velocity_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun u hu => ⟨mem_univ _, hu⟩
      have hsr : s + r ∈ Ici 0 := add_nonneg hs hr
      have hd : HasDerivWithinAt (v x ·) (derivWithin (v x ·) (Ici 0) (s + r)) (Ici 0) (s + r) :=
        ((hv_time.differentiableOn (by simp) (s + r) hsr).hasDerivWithinAt)
      have hadd : HasDerivWithinAt (fun u : ℝ => s + u) 1 (Ici 0) r := by
        simpa using (hasDerivWithinAt_id r (Ici 0)).const_add s
      have hcomp := hd.scomp r hadd hshift_maps
      simpa [Function.comp_def] using hcomp.derivWithin (uniqueDiffOn_Ici 0 r hr)
    rw [hdt_eq]
    exact hv.navier_stokes x (s + r) (add_nonneg hs hr)
  div_free x r hr := hv.div_free x (s + r) (add_nonneg hs hr)
  initial_condition x := by simp
  velocity_smooth :=
    hv.velocity_smooth.comp
      (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contDiffOn
      fun z hz => ⟨mem_univ _, add_nonneg hs hz.2⟩
  pressure_smooth :=
    hv.pressure_smooth.comp
      (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contDiffOn
      fun z hz => ⟨mem_univ _, add_nonneg hs hz.2⟩
  isOnePeriodic_velocity r hr := hv.isOnePeriodic_velocity (s + r) (add_nonneg hs hr)
  isOnePeriodic_pressure r hr := hv.isOnePeriodic_pressure (s + r) (add_nonneg hs hr)

/-- Any uniform bound on `|ω|` at time `s ≥ 0` continues to hold at every later time `t ≥ s`. -/
theorem plane_max_spin_antitone {nu s t M : ℝ} (hnu : 0 ≤ nu) (hs : 0 ≤ s) (hst : s ≤ t)
    (hM : 0 ≤ M) {u₀ : Space 2 → Space 2} {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ}
    (hv : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p)
    (hω : ∀ x, |vorticity (v · s) x| ≤ M) :
    ∀ x, |vorticity (v · t) x| ≤ M := by
  have h := plane_max_spin_le hnu hM (nsPeriodic_shift hs hv) hω (t - s) (by linarith)
  intro x
  simpa [add_sub_cancel] using h x

/-- The vorticity magnitude of a smooth periodic 2D vector field is bounded above. -/
theorem vorticity_bddAbove {u : Space 2 → Space 2} (hu : ContDiff ℝ ∞ u) (hp : IsOnePeriodic u) :
    BddAbove (range fun x => |vorticity u x|) := by
  have hcont : Continuous (vorticity u) := by
    rw [vorticity_eq (hu.of_le (by simp))]
    have hc : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y => u y i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu
    exact ((contDiff_partialD (m := ∞) (hc 1) (by simp) 0).continuous).sub
      ((contDiff_partialD (m := ∞) (hc 0) (by simp) 1).continuous)
  obtain ⟨A, -, hA⟩ := LeanBoard.BKM.exists_bound hcont hp.vorticity
  exact ⟨A, by rintro _ ⟨x, rfl⟩; simpa [Real.norm_eq_abs] using hA x⟩

/-- **In the plane, `sup_x |ω(x, t)|` is non-increasing in time**, for every `ν ≥ 0`. -/
theorem plane_iSup_spin_antitone {nu s t : ℝ} (hnu : 0 ≤ nu) (hs : 0 ≤ s) (hst : s ≤ t)
    {u₀ : Space 2 → Space 2} {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ}
    (hv : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p) :
    (⨆ x, |vorticity (v · t) x|) ≤ ⨆ x, |vorticity (v · s) x| := by
  have hslice_s : ContDiff ℝ ∞ (v · s) := contDiff_slice hv.velocity_smooth hs
  have hbdd_s : BddAbove (range fun x => |vorticity (v · s) x|) :=
    vorticity_bddAbove hslice_s (hv.isOnePeriodic_velocity s hs)
  have hM0 : 0 ≤ ⨆ x, |vorticity (v · s) x| :=
    (abs_nonneg _).trans (le_ciSup hbdd_s 0)
  have hpt : ∀ x, |vorticity (v · t) x| ≤ ⨆ y, |vorticity (v · s) y| :=
    plane_max_spin_antitone hnu hs hst hM0 hv (fun x => le_ciSup hbdd_s x)
  exact ciSup_le hpt

/-- In particular, `sup_x |ω(x, t)| ≤ sup_x |ω(x, 0)|` for every `t ≥ 0` and every `ν ≥ 0`. -/
theorem plane_iSup_spin_le_initial {nu t : ℝ} (hnu : 0 ≤ nu) (ht : 0 ≤ t)
    {u₀ : Space 2 → Space 2} {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ}
    (hv : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p) :
    (⨆ x, |vorticity (v · t) x|) ≤ ⨆ x, |vorticity u₀ x| := by
  have h := plane_iSup_spin_antitone hnu le_rfl ht hv
  have heq : (v · 0) = u₀ := funext hv.initial_condition
  simpa [heq] using h

end LeanBoard.PlaneSpin
