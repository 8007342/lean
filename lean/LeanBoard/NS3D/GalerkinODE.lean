import Mathlib
import LeanBoard.NS3D.GalerkinCancel

/-! M5: the 3D Galerkin system has a solution for all time.
Statements: `LeanBoard/Drafts/NSNext.lean`; plan: `plan/ns-next.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian NNReal

namespace LeanBoard.NS3D

section Abstract

variable {E : Type*} [NormedAddCommGroup E]

/-- A bounded, globally Lipschitz vector field has a solution on `[0, ∞)`. -/
private lemma global_ode_of_lipschitz [NormedSpace ℝ E] [CompleteSpace E] {G : E → E} {K L : ℝ≥0}
    (hK : LipschitzWith K G) (hL : ∀ x, ‖G x‖ ≤ L) (x₀ : E) :
    ∃ α : ℝ → E, α 0 = x₀ ∧ ∀ t ≥ 0, HasDerivWithinAt α (G (α t)) (Ici 0) t := by
  have loc : ∀ n : ℕ, ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Icc (0 : ℝ) (n + 1), HasDerivWithinAt α (G (α t)) (Icc 0 (n + 1)) t := by
    intro n
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (n + 1) := ⟨le_rfl, by positivity⟩
    have hp : IsPicardLindelof (fun _ => G) (⟨0, h0⟩ : Icc (0 : ℝ) (n + 1)) x₀ (L * (n + 1)) 0 L K := by
      refine IsPicardLindelof.of_time_independent (fun x _ => hL x) hK.lipschitzOnWith ?_
      have : (0 : ℝ) ≤ n + 1 := by positivity
      simp [max_eq_left this]
    exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α h0 hα using loc
  have uniq : ∀ n m : ℕ, n ≤ m → EqOn (α n) (α m) (Icc 0 (n + 1)) := by
    intro n m hnm
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have key : ∀ j : ℕ, n ≤ j → ∀ t ∈ Ico (0 : ℝ) (n + 1), HasDerivWithinAt (α j) (G (α j t)) (Ici t) t := by
      intro j hj t ht
      have hj' : (n : ℝ) ≤ j := by exact_mod_cast hj
      refine (hα j t ⟨ht.1, by linarith [ht.2]⟩).mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (Icc_mem_nhdsGE (show t < (j : ℝ) + 1 by linarith [ht.2]))
        (Icc_subset_Icc_left ht.1)
    refine ODE_solution_unique (v := fun _ => G) (K := K) (fun _ => hK)
      (fun t ht => (hα n t ht).continuousWithinAt) (key n le_rfl) ?_ (key m hnm) ((h0 n).trans (h0 m).symm)
    have hs : Icc (0 : ℝ) (n + 1) ⊆ Icc 0 (m + 1) := Icc_subset_Icc_right (by linarith)
    exact fun t ht => ((hα m t (hs ht)).continuousWithinAt).mono hs
  refine ⟨fun t => α ⌊t⌋₊ t, by simp [h0], fun t ht => ?_⟩
  set m := ⌊t⌋₊ + 1 with hm
  have htm : t < m := by rw [hm]; push_cast; exact Nat.lt_floor_add_one t
  have e : ∀ s ∈ Icc (0 : ℝ) m, α ⌊s⌋₊ s = α m s := by
    intro s hs
    exact uniq _ _ (Nat.floor_le_of_le hs.2) ⟨hs.1, (Nat.lt_floor_add_one s).le⟩
  have hsub : Icc (0 : ℝ) m ⊆ Icc 0 (m + 1) := Icc_subset_Icc_right (by linarith)
  have h1 := ((hα m t (hsub ⟨ht, htm.le⟩)).mono hsub).congr e (e t ⟨ht, htm.le⟩)
  rw [← e t ⟨ht, htm.le⟩] at h1
  refine h1.mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds htm)

/-- A `C¹` vector field that never points outwards has a solution on `[0, ∞)`. -/
private lemma global_ode_of_dissipative [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → E}
    (hF : ContDiff ℝ 1 F) (hd : ∀ x, inner ℝ x (F x) ≤ 0) (x₀ : E) :
    ∃ α : ℝ → E, α 0 = x₀ ∧ ∀ t ≥ 0, HasDerivWithinAt α (F (α t)) (Ici 0) t := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let χ : ContDiffBump (0 : E) := ⟨‖x₀‖ + 1, ‖x₀‖ + 2, by positivity, by linarith⟩
  have hG : ContDiff ℝ 1 fun x => χ x • F x := χ.contDiff.smul hF
  have hc : HasCompactSupport fun x => χ x • F x := χ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hG.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨L, hL⟩ := hc.exists_bound_of_continuous hG.continuous
  obtain ⟨α, h0, hα⟩ := global_ode_of_lipschitz (L := L.toNNReal) hK
    (fun x => (hL x).trans (Real.le_coe_toNNReal L)) x₀
  refine ⟨α, h0, fun t ht => ?_⟩
  have hanti : AntitoneOn (fun t => ‖α t‖ ^ 2) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (f' := fun t => 2 * inner ℝ (α t) (χ (α t) • F (α t)))
      (fun t ht => ((hα t ht).norm_sq).continuousWithinAt)
      (fun t ht => ((hα t (interior_subset ht)).norm_sq).mono interior_subset) (fun t _ => ?_)
    rw [inner_smul_right]
    have := mul_nonpos_of_nonneg_of_nonpos (χ.nonneg (x := α t)) (hd (α t))
    linarith
  have hle : ‖α t‖ ≤ ‖x₀‖ := by
    have := hanti (mem_Ici.2 le_rfl) ht ht
    simp only [h0] at this
    exact le_of_sq_le_sq this (norm_nonneg _)
  have h1 : χ (α t) = 1 := by
    apply χ.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff]
    change ‖α t‖ ≤ ‖x₀‖ + 1
    linarith
  simpa [h1] using hα t ht

end Abstract

/-- The finite-dimensional space of modes on the box. -/
private abbrev BoxSpace (N : ℕ) := EuclideanSpace ℂ (↥(freqBox3 N) × Fin 3)

/-- Extension by zero. -/
private noncomputable def extMode {N : ℕ} (x : BoxSpace N) : Mode3 :=
  fun k i => if h : k ∈ freqBox3 N then x (⟨k, h⟩, i) else 0

/-- Restriction to the box. -/
private noncomputable def resMode (N : ℕ) (u : Mode3) : BoxSpace N :=
  WithLp.toLp 2 fun p => u p.1 p.2

private lemma extMode_of_mem {N : ℕ} (x : BoxSpace N) {k : Freq3} (h : k ∈ freqBox3 N) (i : Fin 3) :
    extMode x k i = x (⟨k, h⟩, i) := by simp [extMode, h]

private lemma extMode_supp {N : ℕ} (x : BoxSpace N) : SupportedIn3 N (extMode x) := by
  intro k hk
  ext i
  simp [extMode, hk]

private lemma extMode_resMode (N : ℕ) (u : Mode3) : extMode (resMode N u) = truncBox3 N u := by
  ext k i
  by_cases h : k ∈ freqBox3 N <;> simp [extMode, resMode, truncBox3, h]

private lemma truncBox_of_supp {N : ℕ} {u : Mode3} (h : SupportedIn3 N u) : truncBox3 N u = u := by
  ext k i
  by_cases hk : k ∈ freqBox3 N <;> simp [truncBox3, hk, h k]

private lemma truncBox_real {N : ℕ} {u : Mode3} (h : IsRealMode3 u) : IsRealMode3 (truncBox3 N u) := by
  intro k i
  by_cases hk : k ∈ freqBox3 N <;> simp [truncBox3, hk, neg_mem_freqBox3, h k i]

private lemma truncBox_div {N : ℕ} {u : Mode3} (h : IsDivFreeMode3 u) : IsDivFreeMode3 (truncBox3 N u) := by
  intro k
  by_cases hk : k ∈ freqBox3 N <;> simp [truncBox3, hk, h k]

/-- The real, divergence-free modes on the box. -/
private def admissible (N : ℕ) : Submodule ℝ (BoxSpace N) where
  carrier := {x | IsRealMode3 (extMode x) ∧ IsDivFreeMode3 (extMode x)}
  zero_mem' := by
    have : extMode (0 : BoxSpace N) = 0 := by ext k i; simp [extMode]
    simp [this, IsRealMode3, IsDivFreeMode3]
  add_mem' := by
    intro x y hx hy
    have : extMode (x + y) = extMode x + extMode y := by
      ext k i
      by_cases h : k ∈ freqBox3 N <;> simp [extMode, h]
    simp only [mem_setOf_eq, this]
    refine ⟨fun k i => ?_, fun k => ?_⟩
    · simp [hx.1 k i, hy.1 k i]
    · simp only [Pi.add_apply]
      linear_combination hx.2 k + hy.2 k
  smul_mem' := by
    intro c x hx
    have : extMode (c • x) = fun k i => (c : ℂ) * extMode x k i := by
      ext k i
      by_cases h : k ∈ freqBox3 N <;> simp [extMode, h]
    simp only [mem_setOf_eq, this]
    refine ⟨fun k i => ?_, fun k => ?_⟩
    · simp [hx.1 k i]
    · linear_combination (c : ℂ) * hx.2 k

/-- The right side of the Galerkin system. -/
private noncomputable def rhsMode (N : ℕ) (nu : ℝ) (u : Mode3) : Mode3 :=
  fun k i => (nu : ℂ) * laplacianMode3 u k i - galerkinNonlin3 N u u k i

private lemma rhs_supp {N : ℕ} {nu : ℝ} {u : Mode3} (hS : SupportedIn3 N u) : SupportedIn3 N (rhsMode N nu u) := by
  intro k hk
  ext i
  simp [rhsMode, laplacianMode3, galerkinNonlin3, truncBox3, hk, hS k hk]

private lemma rhs_mem {N : ℕ} {nu : ℝ} {x : BoxSpace N} (hx : x ∈ admissible N) :
    resMode N (rhsMode N nu (extMode x)) ∈ admissible N := by
  obtain ⟨hR, hD⟩ := hx
  have hS := extMode_supp x
  obtain ⟨-, bR, bD⟩ := galerkinNonlin3_preserves N hS hS hR hR
  change IsRealMode3 (extMode _) ∧ IsDivFreeMode3 (extMode _)
  rw [extMode_resMode, truncBox_of_supp (rhs_supp hS)]
  refine ⟨fun k i => ?_, fun k => ?_⟩
  · simp [rhsMode, laplacianMode3, hR k i, bR k i, freqNormSq3]
  · simp only [rhsMode, laplacianMode3]
    linear_combination (nu * (-(2 * Real.pi) ^ 2 * freqNormSq3 k) : ℂ) * hD k - bD k

private lemma contDiff_extMode {N : ℕ} (k : Freq3) (i : Fin 3) :
    ContDiff ℝ 1 fun x : BoxSpace N => extMode x k i := by
  by_cases h : k ∈ freqBox3 N
  · simp only [extMode, h, dite_true]
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ↥(freqBox3 N) × Fin 3 => ℂ) (⟨k, h⟩, i)).contDiff
  · simp only [extMode, h, dite_false]
    exact contDiff_const

private lemma contDiff_advect {N : ℕ} (k : Freq3) (j : Fin 3) :
    ContDiff ℝ 1 fun x : BoxSpace N => advectMode3 (extMode x) (extMode x) k j := by
  have e : (fun x : BoxSpace N => advectMode3 (extMode x) (extMode x) k j) = fun x =>
      (2 * Real.pi * Complex.I) * ∑ m ∈ freqBox3 N,
        ((extMode x m 0 * ((k 0 - m 0 : ℤ) : ℂ) + extMode x m 1 * ((k 1 - m 1 : ℤ) : ℂ) +
          extMode x m 2 * ((k 2 - m 2 : ℤ) : ℂ)) *
          extMode x (k - m) j) := by
    ext x
    unfold advectMode3
    congr 1
    exact tsum_eq_sum fun m hm => by simp [extMode_supp x m hm]
  rw [e]
  refine contDiff_const.mul (ContDiff.sum fun m _ => ?_)
  exact ((((contDiff_extMode m 0).mul contDiff_const).add ((contDiff_extMode m 1).mul contDiff_const)).add
    ((contDiff_extMode m 2).mul contDiff_const)).mul
    (contDiff_extMode (k - m) j)

private lemma contDiff_rhs (N : ℕ) (nu : ℝ) :
    ContDiff ℝ 1 fun x : BoxSpace N => resMode N (rhsMode N nu (extMode x)) := by
  rw [contDiff_piLp]
  rintro ⟨⟨k, hk⟩, i⟩
  simp only [resMode, rhsMode, laplacianMode3, galerkinNonlin3, truncBox3, if_pos hk, lerayMode3]
  refine (contDiff_const.mul (contDiff_const.mul (contDiff_extMode k i))).sub ?_
  by_cases h0 : k = 0
  · simp only [lerayAt3, if_pos h0]
    exact contDiff_advect k i
  · simp only [lerayAt3, if_neg h0, div_eq_mul_inv]
    exact (contDiff_advect k i).sub (((((contDiff_const.mul (contDiff_advect k 0)).add
      (contDiff_const.mul (contDiff_advect k 1))).add (contDiff_const.mul (contDiff_advect k 2))).mul
        contDiff_const).mul contDiff_const)

private lemma rhs_dissipative {N : ℕ} {nu : ℝ} (hnu : 0 ≤ nu) {x : BoxSpace N} (hx : x ∈ admissible N) :
    inner ℝ x (resMode N (rhsMode N nu (extMode x))) ≤ 0 := by
  obtain ⟨hR, hD⟩ := hx
  have hS := extMode_supp x
  have hc := galerkin3_energy_cancel N hS hS hR hR hD hD
  have e : inner ℝ x (resMode N (rhsMode N nu (extMode x))) =
      (∑ k ∈ freqBox3 N, vecInner3 (rhsMode N nu (extMode x) k) (extMode x k)).re := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type, ← Finset.sum_coe_sort (freqBox3 N), Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fin.sum_univ_three, vecInner3, Complex.inner, Complex.add_re, extMode_of_mem x k.2]
    rfl
  have e2 : (∑ k ∈ freqBox3 N, vecInner3 (rhsMode N nu (extMode x) k) (extMode x k)).re =
      (∑ k ∈ freqBox3 N, -(nu * (2 * Real.pi) ^ 2 * freqNormSq3 k * vecNormSq3 (extMode x k))) -
      (∑ k ∈ freqBox3 N, vecInner3 (galerkinNonlin3 N (extMode x) (extMode x) k) (extMode x k)).re := by
    rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hz : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      simpa using Complex.mul_conj' z
    have : vecInner3 (rhsMode N nu (extMode x) k) (extMode x k) =
        ((-(nu * (2 * Real.pi) ^ 2 * freqNormSq3 k * vecNormSq3 (extMode x k)) : ℝ) : ℂ) -
          vecInner3 (galerkinNonlin3 N (extMode x) (extMode x) k) (extMode x k) := by
      have h0 := hz (extMode x k 0)
      have h1 := hz (extMode x k 1)
      have h2 := hz (extMode x k 2)
      simp only [vecInner3, rhsMode, laplacianMode3, vecNormSq3]
      push_cast at h0 h1 h2 ⊢
      linear_combination (-(nu * (2 * Real.pi) ^ 2 * freqNormSq3 k) : ℂ) * (h0 + h1 + h2)
    rw [this, Complex.sub_re, Complex.ofReal_re]
  rw [e, e2, hc, sub_zero]
  refine Finset.sum_nonpos fun k _ => ?_
  have h1 : 0 ≤ freqNormSq3 k := by unfold freqNormSq3; positivity
  have h2 : 0 ≤ vecNormSq3 (extMode x k) := by unfold vecNormSq3; positivity
  have : 0 ≤ nu * (2 * Real.pi) ^ 2 * freqNormSq3 k * vecNormSq3 (extMode x k) := by positivity
  linarith

/-- **M5** with friction or without: global existence of the 3D Galerkin ODE on `[0, ∞)` (via M4b energy). -/
theorem galerkin3_global_ode_nonneg (N : ℕ) {nu : ℝ} (hnu : 0 ≤ nu) {u₀ : Mode3}
    (hu₀R : IsRealMode3 u₀) (hu₀D : IsDivFreeMode3 u₀) :
    ∃ u : ℝ → Mode3, IsGalerkinSol3 N nu u₀ u := by
  have hx₀ : resMode N u₀ ∈ admissible N := by
    change IsRealMode3 (extMode _) ∧ IsDivFreeMode3 (extMode _)
    rw [extMode_resMode]
    exact ⟨truncBox_real hu₀R, truncBox_div hu₀D⟩
  let F : admissible N → admissible N := fun x =>
    (admissible N).orthogonalProjectionOnto (resMode N (rhsMode N nu (extMode (x : BoxSpace N))))
  have hFv : ∀ x : admissible N, F x = ⟨_, rhs_mem (nu := nu) x.2⟩ := fun x =>
    (admissible N).orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, rhs_mem (nu := nu) x.2⟩
  have hF : ContDiff ℝ 1 F :=
    (admissible N).orthogonalProjectionOnto.contDiff.comp
      ((contDiff_rhs N nu).comp (admissible N).subtypeL.contDiff)
  obtain ⟨α, h0, hα⟩ := global_ode_of_dissipative (E := admissible N) hF (fun x => by
    rw [hFv, Submodule.coe_inner]
    exact rhs_dissipative hnu x.2) ⟨_, hx₀⟩
  refine ⟨fun t => extMode (α t : BoxSpace N), fun t _ => ⟨extMode_supp _, (α t).2.1, (α t).2.2⟩, ?_, ?_⟩
  · simp only [h0]
    exact extMode_resMode N u₀
  · intro t ht k hk i
    let ℓ : admissible N →L[ℝ] ℂ := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ↥(freqBox3 N) × Fin 3 => ℂ)
      (⟨k, hk⟩, i)).comp (admissible N).subtypeL
    have h := ℓ.hasFDerivAt.comp_hasDerivWithinAt t (hα t ht)
    rw [hFv] at h
    simp only [extMode_of_mem _ hk]
    exact h

/-- **M5:** Global existence of the finite-dimensional 3D Galerkin ODE on `[0, ∞)` (via M4b energy). -/
theorem galerkin3_global_ode (N : ℕ) {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode3}
    (hu₀R : IsRealMode3 u₀) (hu₀D : IsDivFreeMode3 u₀) :
    ∃ u : ℝ → Mode3, IsGalerkinSol3 N nu u₀ u :=
  galerkin3_global_ode_nonneg N hnu.le hu₀R hu₀D

end LeanBoard.NS3D
