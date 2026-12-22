import LeanBoard.Defs.NavierStokes

/-!
# The scaling law of the Navier–Stokes equations

Every term of the momentum equation picks up the same factor `l³`. The energy follows from the change of
variables `y = lx`. Two checks of the definition come last: rest is a solution, `x ↦ x` is not.
-/

open MeasureTheory Set
open scoped Laplacian ContDiff

namespace NavierStokes

theorem laplacian_comp_smul {n : ℕ} (l : ℝ) (v : Space n → Space n) (hv : ContDiff ℝ 2 v)
    (x : Space n) : Δ (fun y => v (l • y)) x = l ^ 2 • Δ v (l • x) := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  rw [iteratedFDeriv_comp_const_smul l hv]
  simp [Finset.smul_sum]

theorem gradient_comp_smul {n : ℕ} (l : ℝ) (q : Space n → ℝ) (x : Space n) :
    gradient (fun y => q (l • y)) x = l • gradient q (l • x) := by
  have : fderiv ℝ (fun y => q (l • y)) x = l • fderiv ℝ q (l • x) := fderiv_comp_smul l
  simp [gradient, this]

/-- If `(u, p)` solves the unforced equations, so does `l u(l²t, lx)`, `l² p(l²t, lx)`, for every `l > 0`.
Its energy is `l^(2-n)` times the energy of `u` at time `l²t`: unchanged in the plane, and smaller
under zoom (`l > 1`) in space. (If the energy is infinite, Lean writes 0 for both sides.) -/
theorem scaling {n : ℕ} {ν l : ℝ} (hl : 0 < l) {u : ℝ → Space n → Space n}
    {p : ℝ → Space n → ℝ} (h : IsSolution ν u p) :
    IsSolution ν (fun t x => l • u (l ^ 2 * t) (l • x)) (fun t x => l ^ 2 * p (l ^ 2 * t) (l • x)) ∧
    ∀ t ≥ 0, ∫ x, ‖l • u (l ^ 2 * t) (l • x)‖ ^ 2 = l ^ (2 - (n : ℤ)) * ∫ x, ‖u (l ^ 2 * t) x‖ ^ 2 := by
  have hl2 : 0 < l ^ 2 := by positivity
  have hmap : ContDiff ℝ ∞ (fun z : ℝ × Space n => ((l ^ 2 * z.1, l • z.2) : ℝ × Space n)) := by
    fun_prop
  have hmaps : MapsTo (fun z : ℝ × Space n => ((l ^ 2 * z.1, l • z.2) : ℝ × Space n))
      (Ici 0 ×ˢ univ) (Ici 0 ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    exact ⟨mul_nonneg hl2.le ht, mem_univ _⟩
  have hslice : ∀ t ≥ 0, ContDiff ℝ ∞ (u t) := by
    intro t ht
    have : ContDiff ℝ ∞ (fun x : Space n => ((t, x) : ℝ × Space n)) := by fun_prop
    exact contDiffOn_univ.mp (h.smooth_u.comp this.contDiffOn (fun x _ => ⟨ht, mem_univ _⟩))
  have hf : ∀ (t : ℝ) (ht : 0 ≤ t) (x : Space n),
      fderiv ℝ (fun y => l • u t (l • y)) x = l ^ 2 • fderiv ℝ (u t) (l • x) := by
    intro t ht x
    have e : fderiv ℝ (fun y => u t (l • y)) x = l • fderiv ℝ (u t) (l • x) := fderiv_comp_smul l
    have hd : DifferentiableAt ℝ (fun y => u t (l • y)) x :=
      (((hslice t ht).differentiable (by simp)).comp (differentiable_id.const_smul l)) x
    rw [fderiv_fun_const_smul hd, e, smul_smul, sq]
  refine ⟨⟨(h.smooth_u.comp hmap.contDiffOn hmaps).const_smul l,
    contDiffOn_const.mul (h.smooth_p.comp hmap.contDiffOn hmaps), fun t ht x => ?_, fun t ht x => ?_⟩, fun t _ => ?_⟩
  · have ht' : 0 < l ^ 2 * t := by positivity
    have hm := h.momentum _ ht' (l • x)
    have e1 : deriv (fun s => l • u (l ^ 2 * s) (l • x)) t =
        l ^ 3 • deriv (fun s => u s (l • x)) (l ^ 2 * t) := by
      have hd : DifferentiableAt ℝ (fun s => u s (l • x)) (l ^ 2 * t) := by
        have hat : ContDiffAt ℝ ∞ (fun z : ℝ × Space n => u z.1 z.2) (l ^ 2 * t, l • x) :=
          h.smooth_u.contDiffAt (prod_mem_nhds (Ici_mem_nhds ht') Filter.univ_mem)
        have : ContDiffAt ℝ ∞ (fun s : ℝ => ((s, l • x) : ℝ × Space n)) (l ^ 2 * t) := by fun_prop
        exact (ContDiffAt.comp (l ^ 2 * t) hat this).differentiableAt (by simp)
      have h2 := (hd.hasDerivAt.scomp t (((hasDerivAt_id t).const_mul (l ^ 2)))).const_smul l
      have := h2.deriv
      simp only [Function.comp_def] at this
      refine this.trans ?_
      rw [smul_smul]; congr 1; ring
    have e3 : Δ (fun y => l • u (l ^ 2 * t) (l • y)) x = l ^ 3 • Δ (u (l ^ 2 * t)) (l • x) := by
      have hs2 : ContDiff ℝ 2 (u (l ^ 2 * t)) := (hslice _ ht'.le).of_le (by simp)
      have := InnerProductSpace.laplacian_smul (𝕜 := ℝ) l (f := fun y => u (l ^ 2 * t) (l • y)) (x := x)
        (hs2.comp (contDiff_id.const_smul l)).contDiffAt
      have e : (l • fun y => u (l ^ 2 * t) (l • y)) = fun y => l • u (l ^ 2 * t) (l • y) := rfl
      rw [e, laplacian_comp_smul l _ hs2, smul_smul] at this
      rw [this]; congr 1; ring
    have e4 : gradient (fun y => l ^ 2 * p (l ^ 2 * t) (l • y)) x =
        l ^ 3 • gradient (p (l ^ 2 * t)) (l • x) := by
      have hsp : ContDiff ℝ ∞ (p (l ^ 2 * t)) := by
        have : ContDiff ℝ ∞ (fun x : Space n => ((l ^ 2 * t, x) : ℝ × Space n)) := by fun_prop
        exact contDiffOn_univ.mp (h.smooth_p.comp this.contDiffOn (fun x _ => ⟨ht'.le, mem_univ _⟩))
      have hd : DifferentiableAt ℝ (fun y => p (l ^ 2 * t) (l • y)) x :=
        ((hsp.differentiable (by simp)).comp (differentiable_id.const_smul l)) x
      have e : fderiv ℝ (fun y => l ^ 2 * p (l ^ 2 * t) (l • y)) x =
          l ^ 2 • fderiv ℝ (fun y => p (l ^ 2 * t) (l • y)) x := fderiv_const_mul hd _
      have g := gradient_comp_smul l (p (l ^ 2 * t)) x
      simp only [gradient] at g ⊢
      rw [e, map_smul, g, smul_smul]; congr 1
      try ring
    rw [e1, hf _ ht'.le, e3, e4]
    have hx : (l ^ 2 • fderiv ℝ (u (l ^ 2 * t)) (l • x)) (l • u (l ^ 2 * t) (l • x)) =
        l ^ 3 • fderiv ℝ (u (l ^ 2 * t)) (l • x) (u (l ^ 2 * t) (l • x)) := by
      change l ^ 2 • fderiv ℝ (u (l ^ 2 * t)) (l • x) (l • u (l ^ 2 * t) (l • x)) = _
      rw [map_smul, smul_smul]; congr 1
    rw [hx, ← smul_add, hm, smul_sub, smul_comm ν]
  · have := h.incompressible (l ^ 2 * t) (mul_nonneg hl2.le ht) (l • x)
    simp only [divergence] at this ⊢
    rw [hf _ (mul_nonneg hl2.le ht)]
    simp [← Finset.mul_sum, this]
  · have := Measure.integral_comp_smul_of_nonneg volume (fun y => ‖u (l ^ 2 * t) y‖ ^ 2) l (hR := hl.le)
    simp only [norm_smul, mul_pow, integral_const_mul, this, finrank_euclideanSpace_fin, smul_eq_mul]
    rw [← mul_assoc, zpow_sub₀ hl.ne']
    simp [div_eq_mul_inv]
/-- Not vacuous: the fluid at rest is a solution. -/
theorem isSolution_zero {n : ℕ} (ν : ℝ) :
    IsSolution ν (fun _ _ => (0 : Space n)) (fun _ _ => 0) := by
  refine ⟨contDiffOn_const, contDiffOn_const, fun t _ x => ?_, fun t _ x => ?_⟩
  · have h1 : Δ (fun _ : Space n => (0 : Space n)) x = 0 := by simp
    have h2 : gradient (fun _ : Space n => (0 : ℝ)) x = 0 := by simp [gradient]
    rw [h1, h2]; simp
  · simp [divergence]

/-- Not everything is a solution: the flow `x ↦ x` has divergence `n`. -/
theorem not_isSolution_id {n : ℕ} (hn : 0 < n) (ν : ℝ) (p : ℝ → Space n → ℝ) :
    ¬ IsSolution ν (fun _ x => x) p := by
  intro h
  have := h.incompressible 0 le_rfl 0
  simp [divergence] at this
  omega
end NavierStokes
