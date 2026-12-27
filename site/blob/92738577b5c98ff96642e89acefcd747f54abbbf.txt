import LeanBoard.BKM.Bounded
import LeanBoard.BKM.Local
import LeanBoard.NS3D.Continuation
import LeanBoard.NS3D.ClayTimes

/-!
# The criterion of Beale, Kato and Majda for smooth periodic flows in space

If the maximum of the spin (vorticity) has a finite integral over `[0, T)`, the smooth solution goes on beyond `T`: for
Euler (`nu = 0`) and for Navier–Stokes (`nu > 0`). Known mathematics (Beale, Kato, Majda 1984). For `nu > 0` the
periodic case was proved in Lean before, by B. Frohman. Plan and earlier work: `plan/bkm.md`.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff

namespace LeanBoard.BKM

/-- **The criterion of Beale, Kato and Majda.** Let a smooth periodic solution in space be given for the times
`0 ≤ t < T`, with viscosity `nu ≥ 0`, and let its spin be at most `b(t)` everywhere at the time `t`, where `b` has a
finite integral over `[0, T)`. Then there is a smooth periodic solution up to some later time `T' > T` with the same
velocity before `T`. With `nu = 0` this is about Euler's equations. It does not say that such a `b` always exists. -/
theorem beale_kato_majda {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) {u₀ : Space 3 → Space 3}
    {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (hsol : PeriodicSolutionOn (Ico 0 T) nu u₀ v p) {b : ℝ → ℝ}
    (hb : IntegrableOn b (Ico 0 T)) (hω : ∀ t ∈ Ico 0 T, ∀ x, ‖curl (v · t) x‖ ≤ b t) :
    ∃ T' > T, ∃ v' p', PeriodicSolutionOn (Icc 0 T') nu u₀ v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t := by
  have hs := periodicSolutionOn_Ico.1 hsol
  obtain ⟨B, hB⟩ := third_bounded hnu hs.nsOn hb hω
  obtain ⟨τ, hτ, hloc⟩ := local_of_third ((∫ x in box 3, ‖u₀ x‖ ^ 2) + B)
  have ht₀ : max 0 (T - τ / 2) ∈ Ico 0 T := ⟨le_max_left _ _, max_lt hT (by linarith)⟩
  have hlt : T < max 0 (T - τ / 2) + τ := by linarith [le_max_right 0 (T - τ / 2)]
  obtain ⟨w, q, hw⟩ := hloc nu _ hnu (halfOpen_slice hs ht₀) (add_le_add (halfOpen_energy_le hnu hs ht₀) (hB _ ht₀))
  obtain ⟨v', p', h1, h2⟩ := glue_restart hnu ht₀ hlt hs hw
  exact ⟨_, hlt, v', p', periodicSolutionOn_Icc.2 h1, h2⟩

/-- The special case of a spin that stays below one number. -/
theorem continues_of_bounded_spin {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) {u₀ : Space 3 → Space 3}
    {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (hsol : PeriodicSolutionOn (Ico 0 T) nu u₀ v p) {W : ℝ}
    (hω : ∀ t ∈ Ico 0 T, ∀ x, ‖curl (v · t) x‖ ≤ W) :
    ∃ T' > T, ∃ v' p', PeriodicSolutionOn (Icc 0 T') nu u₀ v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t :=
  beale_kato_majda hnu hT hsol (b := fun _ => W) (integrableOn_const (by simp)) hω

/-! ### The form of the textbook -/

private lemma iSup_dense {f : Space 3 → ENNReal} (hf : Continuous f) :
    ⨆ x, f x = ⨆ n, f (TopologicalSpace.denseSeq (Space 3) n) := by
  refine le_antisymm (iSup_le fun x => ?_) (iSup_le fun n => le_iSup f _)
  have hc : IsClosed {x | f x ≤ ⨆ n, f (TopologicalSpace.denseSeq (Space 3) n)} := isClosed_le hf continuous_const
  have hr : range (TopologicalSpace.denseSeq (Space 3)) ⊆ {x | f x ≤ ⨆ n, f (TopologicalSpace.denseSeq (Space 3) n)} :=
      by
    rintro _ ⟨n, rfl⟩
    exact le_iSup (fun n => f (TopologicalSpace.denseSeq (Space 3) n)) n
  exact hc.closure_subset_iff.2 hr (TopologicalSpace.denseRange_denseSeq (Space 3) x)

private lemma continuousOn_vec {X : Type*} [TopologicalSpace X] {s : Set X} {a b c : X → ℝ} (ha : ContinuousOn a s)
    (hb : ContinuousOn b s) (hc : ContinuousOn c s) : ContinuousOn (fun x => (!₂[a x, b x, c x] : Space 3)) s := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  exacts [ha, hb, hc]

/-- **The criterion in the form of the textbook:** `∫₀ᵀ maxₓ |ω(x, t)| dt < ∞` is enough. The integral is the one with
values in `[0, ∞]`, so nothing has to be assumed about the maximum as a function of time. -/
theorem beale_kato_majda_integral {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) {u₀ : Space 3 → Space 3}
    {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (hsol : PeriodicSolutionOn (Ico 0 T) nu u₀ v p)
    (hω : ∫⁻ t in Ico 0 T, ⨆ x, ‖curl (v · t) x‖ₑ ≠ ⊤) :
    ∃ T' > T, ∃ v' p', PeriodicSolutionOn (Icc 0 T') nu u₀ v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t := by
  have hJ : UniqueDiffOn ℝ (Ico 0 T) := uniqueDiffOn_Ico 0 T
  have hs : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => v z.1 z.2) (univ ×ˢ Ico 0 T) := hsol.velocity_smooth
  have hD : ∀ i a, ContinuousOn (fun z : Space 3 × ℝ => fderiv ℝ (v · z.2) z.1 (EuclideanSpace.single i 1) a)
      (univ ×ˢ Ico 0 T) := fun i a =>
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp_continuousOn (D_joint hJ hs i).continuousOn
  have hcurl : ContinuousOn (fun z : Space 3 × ℝ => curl (v · z.2) z.1) (univ ×ˢ Ico 0 T) :=
    continuousOn_vec ((hD 1 2).sub (hD 2 1)) ((hD 2 0).sub (hD 0 2)) ((hD 0 1).sub (hD 1 0))
  have hx : ∀ t ∈ Ico 0 T, Continuous (curl (v · t)) := fun t ht => continuousOn_univ.1
    (hcurl.comp (f := fun x : Space 3 => (x, t)) (by fun_prop) fun x _ => ⟨mem_univ _, ht⟩)
  have hp : ∀ t ∈ Ico 0 T, IsOnePeriodic (curl (v · t)) := fun t ht x i => by
    simp only [curl, (hsol.isOnePeriodic_velocity t ht).fderiv x i]
  -- the maximum is measurable in time and finite
  have hm : AEMeasurable (fun t => ⨆ x, ‖curl (v · t) x‖ₑ) (volume.restrict (Ico 0 T)) := by
    refine (AEMeasurable.iSup fun n => ((hcurl.comp (f := fun t : ℝ => (TopologicalSpace.denseSeq (Space 3) n, t))
      (by fun_prop) fun t ht => ⟨mem_univ _, ht⟩).enorm.aemeasurable measurableSet_Ico)).congr ?_
    refine (ae_restrict_iff' measurableSet_Ico).2 (.of_forall fun t ht => ?_)
    exact (iSup_dense (hx t ht).enorm).symm
  have hfin : ∀ t ∈ Ico 0 T, ⨆ x, ‖curl (v · t) x‖ₑ ≠ ⊤ := fun t ht => by
    obtain ⟨B, hB0, hB⟩ := exists_bound (hx t ht).norm fun x i => congrArg norm (hp t ht x i)
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) (iSup_le fun x => ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by simpa using hB x)
  refine beale_kato_majda hnu hT hsol (b := fun t => (⨆ x, ‖curl (v · t) x‖ₑ).toReal)
    (integrable_toReal_of_lintegral_ne_top hm hω) fun t ht x => ?_
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono (hfin t ht) (le_iSup (fun x => ‖curl (v · t) x‖ₑ) x)

end LeanBoard.BKM
