import LeanBoard.Helicity.Calculus
import LeanBoard.BKM.Third
import LeanBoard.NS3D.TimeSet
import LeanBoard.NS3D.ClayTimes

/-!
# The helicity of a flow without friction does not change

The helicity is the integral of `v · curl v` over one period. Its rate of change is `2 ∫ ∂ₜv · curl v`, because the curl
moves from one factor to the other. Put in the equation: transport and pressure give nothing, and friction gives
`-2ν ∫ curl v · curl curl v`. Known mathematics (Moreau 1961, Moffatt 1969).
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D LeanBoard.BKM
open scoped ContDiff Laplacian

namespace LeanBoard.Helicity

private lemma slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {J : Set ℝ} {u : Space 3 → ℝ → F}
    (hu : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => u z.1 z.2) (univ ×ˢ J)) {t : ℝ} (ht : t ∈ J) : ContDiff ℝ ∞ (u · t) :=
  contDiffOn_univ.1 (hu.comp (f := fun y : Space 3 => (y, t)) (contDiff_id.prodMk contDiff_const).contDiffOn
    fun _ _ => ⟨mem_univ _, ht⟩)

/-- The integral below is a true one: at every time the function has an integral over the unit cell. So the theorem does
not live on Lean's rule that a missing integral is 0. -/
theorem helicity_integrable {J : Set ℝ} {nu : ℝ} {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (h : PeriodicSolutionOn J nu u₀ v p) : ∀ t ∈ J,
    IntegrableOn (fun x => inner ℝ (v x t) (curl (v · t) x)) {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1} := fun t ht => by
  have hv : ContDiff ℝ ∞ (v · t) := slice h.velocity_smooth ht
  have h1 := hv.continuous
  have h2 := (curl_contDiff hv).continuous
  exact integrableOn_box (f := fun x => inner ℝ (v x t) (curl (v · t) x)) (by fun_prop)

/-- The curl is smooth in space and time together. -/
private lemma curl_joint {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {v : Space 3 → ℝ → Space 3}
    (hv : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => v z.1 z.2) (univ ×ˢ J)) :
    ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => curl (v · z.2) z.1) (univ ×ˢ J) := by
  have hD : ∀ i a, ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => D i (v · z.2) z.1 a) (univ ×ˢ J) := fun i a =>
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp_contDiffOn (D_joint hJ hv i)
  refine contDiffOn_euclidean.2 fun a => ?_
  fin_cases a
  exacts [(hD 1 2).sub (hD 2 1), (hD 2 0).sub (hD 0 2), (hD 0 1).sub (hD 1 0)]

private lemma polar (a b : Space 3) : inner ℝ a b = (‖a + b‖ ^ 2 - ‖a - b‖ ^ 2) / 4 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

/-- The integral of a product as a difference of two square means. -/
private lemma inner_polar {a b : Space 3 → Space 3} (ha : Continuous a) (hb : Continuous b) :
    ∫ x in box 3, inner ℝ (a x) (b x) =
      ((∫ x in box 3, ‖a x + b x‖ ^ 2) - ∫ x in box 3, ‖a x - b x‖ ^ 2) / 4 := by
  rw [← integral_sub (integrableOn_box (by fun_prop)) (integrableOn_box (by fun_prop)), ← integral_div]
  exact integral_congr_ae (.of_forall fun x => polar _ _)

section Law

variable {nu T : ℝ} {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ}

/-- The product rule under the integral, at every time of `[0, T]`, one-sided at the ends. -/
private lemma hasDerivWithinAt_inner {f g : Space 3 → ℝ → Space 3} (hT : 0 < T)
    (hf : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => f z.1 z.2) (univ ×ˢ Icc 0 T))
    (hg : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => g z.1 z.2) (univ ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => ∫ x in box 3, inner ℝ (f x s) (g x s))
      ((∫ x in box 3, inner ℝ (derivWithin (f x ·) (Icc 0 T) t) (g x t)) +
        ∫ x in box 3, inner ℝ (f x t) (derivWithin (g x ·) (Icc 0 T) t)) (Icc 0 T) t := by
  have hJ := uniqueDiffOn_Icc hT
  have line : ∀ {f : Space 3 → ℝ → Space 3}, ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => f z.1 z.2) (univ ×ˢ Icc 0 T) →
      ∀ x, DifferentiableWithinAt ℝ (f x ·) (Icc 0 T) t := fun {f} hf x =>
    ((hf.comp (f := fun s : ℝ => (x, s)) (contDiff_const.prodMk contDiff_id).contDiffOn
      fun s hs => ⟨mem_univ _, hs⟩).differentiableOn (by simp)) t ht
  have cont : ∀ {f : Space 3 → ℝ → Space 3}, ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => f z.1 z.2) (univ ×ˢ Icc 0 T) →
      Continuous fun x => derivWithin (f x ·) (Icc 0 T) t := fun {f} hf => by
    have h1 : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ =>
        fderivWithin ℝ (fun z : Space 3 × ℝ => f z.1 z.2) (univ ×ˢ Icc 0 T) z (0, 1)) (univ ×ˢ Icc 0 T) :=
      (hf.fderivWithin (m := ∞) (uniqueDiffOn_univ.prod hJ) (by simp)).clm_apply contDiffOn_const
    refine (slice (u := fun x s => fderivWithin ℝ (fun z : Space 3 × ℝ => f z.1 z.2) (univ ×ˢ Icc 0 T) (x, s) (0, 1))
      h1 ht).continuous.congr fun x => ?_
    have h2 := (hf.differentiableOn (by simp) (x, t) ⟨mem_univ _, ht⟩).hasFDerivWithinAt
    exact ((h2.comp_hasDerivWithinAt (t := univ ×ˢ Icc 0 T) (f := fun s : ℝ => (x, s)) t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)).hasDerivWithinAt
        fun s hs => ⟨mem_univ _, hs⟩).derivWithin (hJ t ht)).symm
  have cf := (slice hf ht).continuous
  have cg := (slice hg ht).continuous
  have cf' := cont hf
  have cg' := cont hg
  have e1 := hasDerivWithinAt_energy_Icc hT (d := fun x s => f x s + g x s) (hf.add hg) ht
  have e2 := hasDerivWithinAt_energy_Icc hT (d := fun x s => f x s - g x s) (hf.sub hg) ht
  have f1 : ∀ x, derivWithin (fun s => f x s + g x s) (Icc 0 T) t =
      derivWithin (f x ·) (Icc 0 T) t + derivWithin (g x ·) (Icc 0 T) t := fun x =>
    derivWithin_fun_add (line hf x) (line hg x)
  have f2 : ∀ x, derivWithin (fun s => f x s - g x s) (Icc 0 T) t =
      derivWithin (f x ·) (Icc 0 T) t - derivWithin (g x ·) (Icc 0 T) t := fun x =>
    derivWithin_fun_sub (line hf x) (line hg x)
  simp only [f1] at e1
  simp only [f2] at e2
  refine (((e1.sub e2).div_const 4).congr_of_mem (fun s hs => ?_) ht).congr_deriv ?_
  · exact inner_polar (slice hf hs).continuous (slice hg hs).continuous
  · rw [← integral_sub (integrableOn_box (by fun_prop)) (integrableOn_box (by fun_prop)), ← integral_div,
      ← integral_add (integrableOn_box (by fun_prop)) (integrableOn_box (by fun_prop))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_comm (f x t) (derivWithin (g x ·) (Icc 0 T) t)]
    ring

/-- The law with friction and without outside force, at every time from 0 to `T`, one-sided at the two ends: the
helicity changes at the rate `-2ν ∫ curl v · curl curl v`. -/
theorem helicity_law {nu T : ℝ} (hT : 0 < T) {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (h : PeriodicSolutionOn (Icc 0 T) nu u₀ v p) : ∀ t ∈ Icc 0 T,
    HasDerivWithinAt (fun s => ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x s) (curl (v · s) x))
      (-2 * nu * ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1},
        inner ℝ (curl (v · t) x) (curl (curl (v · t)) x)) (Icc 0 T) t := by
  intro t ht
  have hJ := uniqueDiffOn_Icc hT
  have sv : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => v z.1 z.2) (univ ×ˢ Icc 0 T) := h.velocity_smooth
  have sp : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => p z.1 z.2) (univ ×ˢ Icc 0 T) := h.pressure_smooth
  have sc := curl_joint hJ sv
  have hv : ContDiff ℝ ∞ (v · t) := slice sv ht
  have hp : ContDiff ℝ ∞ (p · t) := slice sp ht
  have hw := curl_contDiff hv
  have pv := h.isOnePeriodic_velocity t ht
  have pp := h.isOnePeriodic_pressure t ht
  have hdiv : ∀ x, divergence (v · t) x = 0 := fun x => h.div_free x t ht
  have fix : ∀ {f : Space 3 → Space 3}, ContDiff ℝ ∞ f →
      ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => (fun x _ => f x : Space 3 → ℝ → Space 3) z.1 z.2) (univ ×ˢ Icc 0 T) :=
    fun hf => (hf.comp contDiff_fst).contDiffOn
  -- the two halves of the product rule are equal: `∫ v(t) · curl v(s) = ∫ curl v(t) · v(s)` for every `s`
  have half : ∫ x in box 3, inner ℝ (v x t) (derivWithin (fun s => curl (v · s) x) (Icc 0 T) t) =
      ∫ x in box 3, inner ℝ (curl (v · t) x) (derivWithin (v x ·) (Icc 0 T) t) := by
    have a1 := hasDerivWithinAt_inner hT (f := fun x _ => v x t) (g := fun x s => curl (v · s) x) (fix hv) sc ht
    have a2 := hasDerivWithinAt_inner hT (f := fun x _ => curl (v · t) x) (g := v) (fix hw) sv ht
    have a3 := (hJ t ht).eq_deriv _ a1 (a2.congr_of_mem (fun s hs =>
      (integral_curl_inner hv (slice sv hs) pv (h.isOnePeriodic_velocity s hs)).symm) ht)
    simpa using a3
  refine (hasDerivWithinAt_inner hT sv sc ht).congr_deriv ?_
  rw [half]
  change _ = -2 * nu * ∫ x in box 3, inner ℝ (curl (v · t) x) (curl (curl (v · t)) x)
  have hsym : ∫ x in box 3, inner ℝ (curl (v · t) x) (derivWithin (v x ·) (Icc 0 T) t) =
      ∫ x in box 3, inner ℝ (derivWithin (v x ·) (Icc 0 T) t) (curl (v · t) x) :=
    integral_congr_ae (.of_forall fun x => real_inner_comm _ _)
  rw [hsym]
  -- the acceleration, from the equation: friction, pressure, transport
  have ea : ∀ x, derivWithin (v x ·) (Icc 0 T) t =
      nu • Δ (v · t) x - gradient (p · t) x - adv (v · t) (v · t) x := fun x =>
    eq_sub_of_add_eq (h.navier_stokes x t ht)
  have cw := hw.continuous
  have cL := (laplacian_contDiff hv).continuous
  have cg := (gradient_contDiff hp).continuous
  have cA := (adv_contDiff hv hv).continuous
  have j1 : IntegrableOn (fun x => nu * inner ℝ (Δ (v · t) x) (curl (v · t) x)) (box 3) :=
    integrableOn_box (by fun_prop)
  have j2 : IntegrableOn (fun x => inner ℝ (gradient (p · t) x) (curl (v · t) x)) (box 3) :=
    integrableOn_box (by fun_prop)
  have j3 : IntegrableOn (fun x => inner ℝ (adv (v · t) (v · t) x) (curl (v · t) x)) (box 3) :=
    integrableOn_box (by fun_prop)
  have j12 : IntegrableOn (fun x => nu * inner ℝ (Δ (v · t) x) (curl (v · t) x) -
    inner ℝ (gradient (p · t) x) (curl (v · t) x)) (box 3) := j1.sub j2
  have eF : ∫ x in box 3, inner ℝ (Δ (v · t) x) (curl (v · t) x) =
      -∫ x in box 3, inner ℝ (curl (v · t) x) (curl (curl (v · t)) x) := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [curl_curl hv hdiv x, inner_neg_right, neg_neg]
    exact real_inner_comm _ _
  simp only [ea, inner_sub_left, real_inner_smul_left]
  rw [integral_sub j12 j3, integral_sub j1 j2, integral_adv_curl hv pv, integral_box_pressure (hp.of_le (by simp))
    (hw.of_le (by simp)) pp (curl_periodic pv) (divergence_curl hv), integral_const_mul, eF]
  ring

/-- **Helicity is conserved.** For a smooth periodic flow in space without friction (viscosity 0) and without outside
force, for the times from 0 to `T`, the integral of `v · curl v` over the unit cell is the same at every time as at the
start. -/
theorem helicity_conserved {T : ℝ} (hT : 0 < T) {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (h : PeriodicSolutionOn (Icc 0 T) 0 u₀ v p) : ∀ t ∈ Icc 0 T,
    ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x t) (curl (v · t) x) =
      ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x 0) (curl (v · 0) x) := by
  intro t ht
  have hl := fun s hs => (helicity_law hT h s hs).congr_deriv (by simp : _ = (0 : ℝ))
  have hc := fun s hs => (hl s hs).continuousWithinAt
  have hd := fun s hs => (hl s (interior_subset hs)).mono interior_subset
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  exact le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hc hd (fun _ _ => le_rfl) h0 ht ht.1)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hc hd (fun _ _ => le_rfl) h0 ht ht.1)

/-- The same for every stretch of time `J` from 0 on: `[0, T)`, or all times from 0 on. -/
theorem helicity_conserved_on {J : Set ℝ} (hJ : J.OrdConnected) (h0 : 0 ∈ J) (hpos : J ⊆ Ici 0)
    (h : PeriodicSolutionOn J 0 u₀ v p) : ∀ t ∈ J,
    ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x t) (curl (v · t) x) =
      ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x 0) (curl (v · 0) x) := by
  intro t ht
  rcases (show 0 ≤ t from hpos ht).eq_or_lt with h1 | h1
  · rw [← h1]
  have hsub : Icc 0 t ⊆ J := hJ.out h0 ht
  have hn : NSOn 0 J v p := fun s hs => ⟨fun x => h.navier_stokes x s hs, fun x => h.div_free x s hs,
    fun x => h.velocity_smooth (x, s) ⟨mem_univ _, hs⟩, fun x => h.pressure_smooth (x, s) ⟨mem_univ _, hs⟩,
    h.isOnePeriodic_velocity s hs, h.isOnePeriodic_pressure s hs⟩
  exact helicity_conserved h1 (periodicSolutionOn_Icc.2 ((hn.mono (uniqueDiffOn_Icc h1) hsub).toLocal
    h.initial_condition)) t ⟨h1.le, le_rfl⟩

/-- For Clay's solutions, which live for all times from 0 on. -/
theorem helicity_conserved_forever (h : NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v p) : ∀ t, 0 ≤ t →
    ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x t) (curl (v · t) x) =
      ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x 0) (curl (v · 0) x) :=
  helicity_conserved_on ordConnected_Ici self_mem_Ici subset_rfl (periodicSolutionOn_Ici.2 h)

end Law

end LeanBoard.Helicity
