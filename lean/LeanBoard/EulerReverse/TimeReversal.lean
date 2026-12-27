import LeanBoard.Defs.PeriodicSolutionOn

/-!
# Row N: without friction (`ν = 0`), the film can run backwards (any dimension `n`)

If `(v, p)` is a smooth periodic unforced Euler solution (`ν = 0`) on `[0, T]` (`0 < T`),
then running the film backwards with reversed velocity and unchanged pressure,
`(x, t) ↦ (-v x (T - t), p x (T - t))`,
is again a smooth periodic unforced Euler solution on `[0, T]`, starting at `-v(·, T)`.
Reversing twice recovers `(v, p)` identically.

Works uniformly in every dimension `n : ℕ` (`euler_reverse_periodic`).
See `LeanBoard/EulerReverse/Test.lean` for a non-vacuous example (`ν = 0`) and a proof that
the same reversal fails as soon as `ν > 0` (friction gives time its direction).
-/

open Set ClayNavierStokes
open scoped ContDiff Laplacian

namespace LeanBoard.EulerReverse

private lemma time_reverse_mem_Icc {T t : ℝ} (ht : t ∈ Icc 0 T) : T - t ∈ Icc 0 T :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma derivWithin_reverse {n : ℕ} {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {f : ℝ → Space n} (hf : ContDiffOn ℝ ∞ f (Icc 0 T)) :
    derivWithin (fun s => -f (T - s)) (Icc 0 T) t = derivWithin f (Icc 0 T) (T - t) := by
  have hmaps : MapsTo (fun s : ℝ => T - s) (Icc 0 T) (Icc 0 T) := fun s hs => time_reverse_mem_Icc hs
  have hsub : HasDerivWithinAt (fun s : ℝ => T - s) (-1) (Icc 0 T) t := by
    simpa using (hasDerivWithinAt_id t (Icc 0 T)).const_sub T
  have hdf : HasDerivWithinAt f (derivWithin f (Icc 0 T) (T - t)) (Icc 0 T) (T - t) :=
    (hf.differentiableOn (by simp) (T - t) (time_reverse_mem_Icc ht)).hasDerivWithinAt
  have hcomp := (hdf.scomp t hsub hmaps).neg
  have heq : (-(fun s => f (T - s))) = fun s => -f (T - s) := rfl
  have h := hcomp.derivWithin (uniqueDiffOn_Icc hT t ht)
  simpa [Function.comp_def, heq] using h

/-- **Row N (any dimension `n : ℕ`):** Reversing time and velocity (keeping pressure unchanged)
preserves smooth periodic unforced Euler solutions (`ν = 0`) on `[0, T]`. -/
theorem euler_reverse_periodic {n : ℕ} {T : ℝ} (hT : 0 < T)
    {u₀ : Space n → Space n} {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ}
    (hsol : PeriodicSolutionOn (Icc 0 T) 0 u₀ v p) :
    PeriodicSolutionOn (Icc 0 T) 0 (fun x => -v x T)
      (fun x t => -v x (T - t)) (fun x t => p x (T - t)) where
  navier_stokes x t ht := by
    have hrt : T - t ∈ Icc 0 T := time_reverse_mem_Icc ht
    have hv_time : ContDiffOn ℝ ∞ (v x ·) (Icc 0 T) :=
      hsol.velocity_smooth.comp (t := univ ×ˢ Icc 0 T)
        (contDiff_const.prodMk contDiff_id).contDiffOn
        fun s hs => ⟨mem_univ _, hs⟩
    have hdt := derivWithin_reverse hT ht hv_time
    have hfd : fderiv ℝ (fun y => -v y (T - t)) x = -fderiv ℝ (v · (T - t)) x := fderiv_neg
    rw [hdt, hfd]
    simpa [map_neg, neg_neg] using hsol.navier_stokes x (T - t) hrt
  div_free x t ht := by
    have hrt : T - t ∈ Icc 0 T := time_reverse_mem_Icc ht
    have hfd : fderiv ℝ (fun y => -v y (T - t)) x = -fderiv ℝ (v · (T - t)) x := fderiv_neg
    rw [divergence, hfd]
    change (LinearMap.trace ℝ (Space n)) (-(fderiv ℝ (v · (T - t)) x).toLinearMap) = 0
    rw [map_neg]
    change -divergence (v · (T - t)) x = 0
    rw [hsol.div_free x (T - t) hrt, neg_zero]
  initial_condition x := by simp
  velocity_smooth :=
    (hsol.velocity_smooth.comp (t := univ ×ˢ Icc 0 T)
      (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contDiffOn
      (fun (z : Space n × ℝ) (hz : z ∈ univ ×ˢ Icc 0 T) => ⟨mem_univ _, time_reverse_mem_Icc hz.2⟩)).neg
  pressure_smooth :=
    hsol.pressure_smooth.comp (t := univ ×ˢ Icc 0 T)
      (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contDiffOn
      (fun (z : Space n × ℝ) (hz : z ∈ univ ×ˢ Icc 0 T) => ⟨mem_univ _, time_reverse_mem_Icc hz.2⟩)
  isOnePeriodic_velocity t ht x i :=
    congrArg Neg.neg (hsol.isOnePeriodic_velocity (T - t) (time_reverse_mem_Icc ht) x i)
  isOnePeriodic_pressure t ht x i :=
    hsol.isOnePeriodic_pressure (T - t) (time_reverse_mem_Icc ht) x i

/-- Time reversal is an involution: reversing twice restores the exact original velocity and pressure. -/
theorem euler_reverse_involution {n : ℕ} (T : ℝ)
    (v : Space n → ℝ → Space n) (p : Space n → ℝ → ℝ) :
    (fun x t => -(-v x (T - (T - t)))) = v ∧ (fun x t => p x (T - (T - t))) = p := by
  constructor <;> funext x t <;> simp

end LeanBoard.EulerReverse
