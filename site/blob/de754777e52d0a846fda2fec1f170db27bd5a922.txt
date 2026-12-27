import LeanBoard.Euler2D.Defs
import LeanBoard.Euler2D.Local
import LeanBoard.NS3D.InitialH1
import LeanBoard.NS3D.TimeSet

/-!
# A local solution in the plane, from one in space

`E4` of `plan/euler-2d.md`. A flow in the plane is made a flow in space that does not depend on the third direction. The
solution in space from this start does not depend on it either, because a solution is unique and a shift of it is again
one. Its first two components solve the equations in the plane. The size `SizeLE` bounds the `H³` norm of the modes in
space, so the time depends on the size alone.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D InnerProductSpace
open LeanBoard.NS3D.FourierBridge3
open scoped ContDiff Laplacian

namespace LeanBoard.Euler2D

/-! ### Solutions under a linear map of space -/

section Pull

variable {m n : ℕ} {J : Set ℝ} {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ}

/-- `x ↦ L' (v (L x + c))` solves the equations without friction if `L'` is the transpose of `L`, `v` does not change in
the directions that `L` misses, and `L` maps the grid into the grid. -/
theorem NSOn_pull (hJ : UniqueDiffOn ℝ J) (h : NSOn 0 J v p) (L : Space m →L[ℝ] Space n) (L' : Space n →L[ℝ] Space m)
    (c : Space n) (hadj : ∀ g w, inner ℝ (L' g) w = inner ℝ g (L w))
    (hD : ∀ t ∈ J, ∀ y, (fderiv ℝ (v · t) y).comp (L.comp L') = fderiv ℝ (v · t) y)
    (hL : ∀ i, ∃ j, L (EuclideanSpace.single i 1) = EuclideanSpace.single j 1) :
    NSOn 0 J (fun x t => L' (v (L x + c) t)) fun x t => p (L x + c) t := fun t ht => by
  have H := h t ht
  have hs : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Space n → ℝ → F},
      (∀ x, ContDiffWithinAt ℝ ∞ (fun z : Space n × ℝ => u z.1 z.2) (univ ×ˢ J) (x, t)) → ContDiff ℝ ∞ (u · t) :=
    fun {F} _ _ {u} hu => contDiffOn_univ.1 fun x _ => ContDiffWithinAt.comp (t := univ ×ˢ J)
      (g := fun z : Space n × ℝ => u z.1 z.2) (f := fun y : Space n => (y, t)) x (hu x)
      (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩
  have sv := (hs H.vel).differentiable (by simp)
  have sp := (hs H.pre).differentiable (by simp)
  have ha : ∀ x, HasFDerivAt (fun x => L x + c) L x := fun x => L.hasFDerivAt.add_const c
  have hv : ∀ x, HasFDerivAt (fun x => L' (v (L x + c) t)) (L'.comp ((fderiv ℝ (v · t) (L x + c)).comp L)) x := fun x =>
    L'.hasFDerivAt.comp x (HasFDerivAt.comp (g := (v · t)) x (sv _).hasFDerivAt (ha x))
  have hp : ∀ x, HasFDerivAt (fun x => p (L x + c) t) ((fderiv ℝ (p · t) (L x + c)).comp L) x := fun x =>
    HasFDerivAt.comp (g := (p · t)) x (sp _).hasFDerivAt (ha x)
  have hsm : ContDiff ℝ ∞ fun z : Space m × ℝ => ((L z.1 + c, z.2) : Space n × ℝ) := by fun_prop
  have hmt : MapsTo (fun z : Space m × ℝ => ((L z.1 + c, z.2) : Space n × ℝ)) (univ ×ˢ J) (univ ×ˢ J) :=
    fun z hz => ⟨mem_univ _, hz.2⟩
  have hper : ∀ {α : Type} {f : Space n → α}, IsOnePeriodic f → IsOnePeriodic fun x => f (L x + c) := fun hf x i => by
    obtain ⟨j, hj⟩ := hL i
    beta_reduce
    rw [map_add, hj, add_right_comm]
    exact hf _ j
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x i => congrArg L' (hper H.per_v x i), hper H.per_p⟩
  · have ht1 : HasDerivWithinAt (v (L x + c) ·) (derivWithin (v (L x + c) ·) J t) J t := by
      refine DifferentiableWithinAt.hasDerivWithinAt ?_
      exact DifferentiableWithinAt.comp (g := fun z : Space n × ℝ => v z.1 z.2) (t := univ ×ˢ J) t
        ((H.vel (L x + c)).differentiableWithinAt (by simp))
        ((differentiableWithinAt_const _).prodMk differentiableWithinAt_id) fun s hs => ⟨mem_univ _, hs⟩
    have ht2 := (L'.hasFDerivAt.comp_hasDerivWithinAt t ht1).derivWithin (hJ t ht)
    have hg : gradient (fun x => p (L x + c) t) x = L' (gradient (p · t) (L x + c)) := by
      refine ext_inner_right ℝ fun w => ?_
      rw [hadj, gradient, gradient, toDual_symm_apply, toDual_symm_apply, (hp x).fderiv]
      rfl
    have he := congrArg L' (H.eqn (L x + c))
    rw [zero_smul, zero_sub, map_add, map_neg] at he
    rw [zero_smul, zero_sub, hg, ← he, (hv x).fderiv]
    refine congrArg₂ (· + ·) ht2 (congrArg L' ?_)
    exact congrArg (fun A : Space n →L[ℝ] Space n => A (v (L x + c) t)) (hD t ht (L x + c))
  · rw [divergence, (hv x).fderiv]
    have h1 := H.div_free (L x + c)
    rw [divergence, ← hD t ht] at h1
    refine Eq.trans ?_ h1
    exact (LinearMap.trace_comp_comm' (L' : Space n →ₗ[ℝ] Space m)
      (((fderiv ℝ (v · t) (L x + c)).comp L : Space m →L[ℝ] Space n) : Space m →ₗ[ℝ] Space n)).symm
  · exact L'.contDiff.contDiffAt.comp_contDiffWithinAt _ (ContDiffWithinAt.comp
      (g := fun z : Space n × ℝ => v z.1 z.2) (x, t) (H.vel (L x + c)) hsm.contDiffWithinAt hmt)
  · exact ContDiffWithinAt.comp (g := fun z : Space n × ℝ => p z.1 z.2) (x, t) (H.pre (L x + c))
      hsm.contDiffWithinAt hmt

end Pull

/-! ### The plane in space -/

/-- The plane in space. -/
noncomputable def inc : Space 2 →L[ℝ] Space 3 :=
  (EuclideanSpace.proj 0 : Space 2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1)

/-- Space without its third direction. -/
noncomputable def prj : Space 3 →L[ℝ] Space 2 :=
  (EuclideanSpace.proj 0 : Space 3 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj 1 : Space 3 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1)

private lemma inc_eq (y : Space 2) : inc y = y 0 • EuclideanSpace.single 0 1 + y 1 • EuclideanSpace.single 1 1 := rfl
private lemma prj_eq (x : Space 3) : prj x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 := rfl

private lemma prj_inc (y : Space 2) : prj (inc y) = y := by
  ext i
  fin_cases i <;> simp [prj_eq, inc_eq]

private lemma inc_prj (x : Space 3) : inc (prj x) = x - x 2 • EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp [prj_eq, inc_eq]

private lemma prj_single0 : prj (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by simp [prj_eq]
private lemma prj_single1 : prj (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by simp [prj_eq]
private lemma prj_single2 : prj (EuclideanSpace.single 2 1) = 0 := by simp [prj_eq]

/-- A flow in the plane as a flow in space. -/
noncomputable def lift (u : Space 2 → Space 2) (x : Space 3) : Space 3 := inc (u (prj x))

private lemma lift_ok {u : Space 2 → Space 2} (hu : InitialVelocityConditionPeriodic u) :
    InitialVelocityConditionPeriodic (lift u) where
  div_free x := by
    have h : HasFDerivAt (lift u) (inc.comp ((fderiv ℝ u (prj x)).comp prj)) x :=
      inc.hasFDerivAt.comp x ((hu.smooth.differentiable (by simp) _).hasFDerivAt.comp x prj.hasFDerivAt)
    rw [divergence, h.fderiv]
    refine Eq.trans ?_ (hu.div_free (prj x))
    refine (LinearMap.trace_comp_comm' (inc : Space 2 →ₗ[ℝ] Space 3)
      (((fderiv ℝ u (prj x)).comp prj : Space 3 →L[ℝ] Space 2) : Space 3 →ₗ[ℝ] Space 2)).symm.trans ?_
    refine congrArg (LinearMap.trace ℝ (Space 2)) (LinearMap.ext fun y => ?_)
    exact congrArg (fderiv ℝ u (prj x)) (prj_inc y)
  smooth := inc.contDiff.comp (hu.smooth.comp prj.contDiff)
  isOnePeriodic x i := by
    refine congrArg inc ?_
    rw [map_add]
    fin_cases i
    · exact (congrArg (fun w => u (prj x + w)) prj_single0).trans (hu.isOnePeriodic _ _)
    · exact (congrArg (fun w => u (prj x + w)) prj_single1).trans (hu.isOnePeriodic _ _)
    · exact (congrArg (fun w => u (prj x + w)) prj_single2).trans (by rw [add_zero])

/-! ### The size in space -/

private lemma setIntegral_box {n : ℕ} (G : Space n → ℝ) :
    ∫ x in box n, G x = ∫ z in univ.pi fun _ : Fin n => Ico (0 : ℝ) 1, G (WithLp.toLp 2 z) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
  have e : (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.symm ⁻¹' box n = univ.pi fun _ => Ico (0 : ℝ) 1 := by
    ext x
    simp [box]
  rw [e]
  rfl

private lemma integral_one_box (n : ℕ) : ∫ _x in box n, (1 : ℝ) = 1 := by
  rw [setIntegral_box]
  simp [Measure.real, volume_pi_pi]

/-- What does not depend on the third direction has the same mean in space as in the plane. -/
private lemma integral_prj (G : Space 2 → ℝ) : ∫ x in box 3, G (prj x) = ∫ y in box 2, G y := by
  rw [setIntegral_box, setIntegral_box]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hs : (univ.pi fun _ : Fin 3 => Ico (0 : ℝ) 1) =
      e ⁻¹' (Ico (0 : ℝ) 1 ×ˢ univ.pi fun _ : Fin 2 => Ico (0 : ℝ) 1) := by
    ext z
    simp only [Set.mem_pi, mem_univ, forall_const, mem_preimage, mem_prod, Fin.forall_fin_succ]
    change _ ↔ z 2 ∈ _ ∧ z 0 ∈ _ ∧ z 1 ∈ _ ∧ _
    simp
    tauto
  have hf : ∀ z : Fin 3 → ℝ, G (prj (WithLp.toLp 2 z)) =
      (fun w : ℝ × (Fin 2 → ℝ) => G (WithLp.toLp 2 w.2)) (e z) := fun z => by
    refine congrArg G ?_
    ext i
    fin_cases i
    · simp [prj_eq]; rfl
    · simp [prj_eq]; rfl
  refine (integral_congr_ae (.of_forall hf)).trans ?_
  rw [hs]
  refine (he.setIntegral_preimage_emb e.measurableEmbedding (fun w => G (WithLp.toLp 2 w.2)) _).trans ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine (integral_fun_snd fun y : Fin 2 → ℝ => G (WithLp.toLp 2 y)).trans ?_
  simp [Measure.real]

private lemma partialDeriv3_prj {f : Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) (x : Space 3) :
    partialDeriv3 j (fun x => (f (prj x) : ℂ)) x = (fderiv ℝ f (prj x) (prj (EuclideanSpace.single j 1)) : ℂ) := by
  have h : HasFDerivAt (fun x => (f (prj x) : ℂ)) (Complex.ofRealCLM.comp ((fderiv ℝ f (prj x)).comp prj)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((hf.differentiable (by simp) _).hasFDerivAt.comp x prj.hasFDerivAt)
  rw [partialDeriv3, h.fderiv]
  rfl

private lemma pd3_0 {f : Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) :
    partialDeriv3 0 (fun x => (f (prj x) : ℂ)) = fun x => (pd 0 f (prj x) : ℂ) := funext fun x => by
  rw [partialDeriv3_prj hf, prj_single0, pd]

private lemma pd3_1 {f : Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) :
    partialDeriv3 1 (fun x => (f (prj x) : ℂ)) = fun x => (pd 1 f (prj x) : ℂ) := funext fun x => by
  rw [partialDeriv3_prj hf, prj_single1, pd]

private lemma pd3_2 {f : Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) :
    partialDeriv3 2 (fun x => (f (prj x) : ℂ)) = fun _ => 0 := funext fun x => by
  rw [partialDeriv3_prj hf, prj_single2, map_zero, Complex.ofReal_zero]

private lemma lap3_prj {f : Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) :
    lap3 (fun x => (f (prj x) : ℂ)) = fun x => (lap f (prj x) : ℂ) := funext fun x => by
  rw [lap3, Fin.sum_univ_three, pd3_0 hf, pd3_1 hf, pd3_2 hf, pd3_0 (pd_contDiff hf 0), pd3_1 (pd_contDiff hf 1), lap]
  simp [partialDeriv3]

private lemma norm_pd3_lap3_le {f : Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ j x, |pd j (lap f) x| ≤ B) (j : Fin 3) (x : Space 3) :
    ‖partialDeriv3 j (lap3 fun x => (f (prj x) : ℂ)) x‖ ≤ B := by
  have hl := lap_contDiff hf
  rw [lap3_prj hf]
  fin_cases j
  · exact ((congrArg norm (congrFun (pd3_0 hl) x)).trans (by simp)).trans_le (hB 0 (prj x))
  · exact ((congrArg norm (congrFun (pd3_1 hl) x)).trans (by simp)).trans_le (hB 1 (prj x))
  · exact ((congrArg norm (congrFun (pd3_2 hl) x)).trans (by simp)).trans_le hB0

/-- The size of a flow in the plane bounds the `H³` norm of its modes in space. -/
private lemma modes_le {B : ℝ} {u : Space 2 → Space 2} (hu : InitialVelocityConditionPeriodic u) (hB : SizeLE B u)
    {m₀ : Mode3} (hm : ∀ k i, m₀ k i = fourierCoeff3D (fun x => (lift u x i : ℂ)) k) :
    sobolevNormSq3 3 m₀ ≤ 4 * (B + 9 * B ^ 2) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB.2 0 0 0)
  refine (sobolevNormSq3_three_le (lift_ok hu) hm).trans ?_
  have hE : ∫ x in box 3, ‖lift u x‖ ^ 2 = ∫ y in box 2, ‖u y‖ ^ 2 := by
    rw [← integral_prj]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [lift, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, inc_eq]
  have hc : ∀ i : Fin 3, ∃ f : Space 2 → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, lift u x i = f (prj x)) ∧
      ∀ j x, |pd j (lap f) x| ≤ B := fun i => by
    have hs : ∀ a : Fin 2, ContDiff ℝ ∞ fun y => u y a := fun a =>
      (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp hu.smooth
    fin_cases i
    · exact ⟨fun y => u y 0, hs 0, fun x => by simp [lift, inc_eq], hB.2 0⟩
    · exact ⟨fun y => u y 1, hs 1, fun x => by simp [lift, inc_eq], hB.2 1⟩
    · refine ⟨fun _ => 0, contDiff_const, fun x => by simp [lift, inc_eq], fun j x => ?_⟩
      have h0 : ∀ j, pd j (fun _ => (0 : ℝ)) = fun _ => 0 := fun j => by funext x; simp [pd]
      have h1 : lap (fun _ => (0 : ℝ)) = fun _ => 0 := by funext x; simp [lap, h0]
      rw [h1, h0]
      simpa using hB0
  have hij : ∀ i j : Fin 3, ∫ x in box 3, ‖partialDeriv3 j (lap3 fun x => (lift u x i : ℂ)) x‖ ^ 2 ≤ B ^ 2 := by
    intro i j
    obtain ⟨f, hf, he, hb⟩ := hc i
    simp only [he]
    have hfs : ContDiff ℝ ∞ fun x => (f (prj x) : ℂ) := Complex.ofRealCLM.contDiff.comp (hf.comp prj.contDiff)
    calc _ ≤ ∫ _x in box 3, B ^ 2 * 1 := by
          refine setIntegral_mono
            (integrableOn_box ((partialDeriv3_contDiff (lap3_contDiff hfs)).continuous.norm.pow 2))
            (integrableOn_box continuous_const) fun x => ?_
          rw [mul_one]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_pd3_lap3_le hf hB0 hb j x) 2
      _ = B ^ 2 := by rw [integral_const_mul, integral_one_box, mul_one]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hij i j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith [hB.1]

/-! ### The local solution -/

/-- **E4.** The same in the plane: a flow in space that starts without the third direction stays without it. -/
theorem euler2_local (B : ℝ) : ∃ τ : ℝ, 0 < τ ∧ ∀ u₀ : Space 2 → Space 2, InitialVelocityConditionPeriodic u₀ →
    SizeLE B u₀ → ∃ v p, NSOn 0 (Icc 0 τ) v p ∧ ∀ x, v x 0 = u₀ x := by
  obtain ⟨τ, hτ, h⟩ := euler3_local (4 * (B + 9 * B ^ 2))
  refine ⟨τ, hτ, fun u₀ hu₀ hB => ?_⟩
  obtain ⟨m₀, hm, h1, h2, h3, h4⟩ := initial_data_to_modes3_coeff (lift_ok hu₀)
  obtain ⟨v, p, hv⟩ := h (lift u₀) m₀ h1 h2 h3 h4 (modes_le hu₀ hB hm)
  have hon := hv.nsOn
  have hJ : UniqueDiffOn ℝ (Icc 0 τ) := uniqueDiffOn_Icc hτ
  have hinv : ∀ (s : ℝ), ∀ t ∈ Icc 0 τ, ∀ x, v (x + s • EuclideanSpace.single 2 1) t = v x t := fun s => by
    refine NSOn.unique le_rfl hτ (NSOn_pull hJ hon (.id ℝ _) (.id ℝ _) (s • EuclideanSpace.single 2 1) (fun _ _ => rfl)
      (fun _ _ _ => rfl) fun i => ⟨i, rfl⟩) hon fun x => ?_
    change v (x + s • EuclideanSpace.single 2 1) 0 = v x 0
    rw [hv.initial_condition, hv.initial_condition, lift, lift, map_add, map_smul, prj_single2, smul_zero, add_zero]
  have hD : ∀ t ∈ Icc 0 τ, ∀ y, (fderiv ℝ (v · t) y).comp (inc.comp prj) = fderiv ℝ (v · t) y := fun t ht y => by
    have hs : ContDiff ℝ ∞ (v · t) := contDiffOn_univ.1 fun x _ => ContDiffWithinAt.comp (t := univ ×ˢ Icc 0 τ)
      (g := fun z : Space 3 × ℝ => v z.1 z.2) (f := fun y : Space 3 => (y, t)) x ((hon t ht).vel x)
      (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩
    have h0 : fderiv ℝ (v · t) y (EuclideanSpace.single 2 1) = 0 := by
      have h5 : HasLineDerivAt ℝ (v · t) (fderiv ℝ (v · t) y (EuclideanSpace.single 2 1)) y
        (EuclideanSpace.single 2 1) := (hs.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt _
      have h6 : HasLineDerivAt ℝ (v · t) 0 y (EuclideanSpace.single 2 1) := by
        unfold HasLineDerivAt
        simp only [hinv _ t ht]
        exact hasDerivAt_const _ _
      exact h5.unique h6
    refine ContinuousLinearMap.ext fun w => ?_
    change fderiv ℝ (v · t) y (inc (prj w)) = _
    rw [inc_prj, map_sub, map_smul, h0, smul_zero, sub_zero]
  refine ⟨_, _, NSOn_pull hJ hon inc prj 0 (fun g w => ?_) hD fun i => ?_, fun x => ?_⟩
  · simp [prj_eq, inc_eq, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, mul_comm]
  · fin_cases i
    · exact ⟨0, by simp [inc_eq]⟩
    · exact ⟨1, by simp [inc_eq]⟩
  · change prj (v (inc x + 0) 0) = _
    rw [add_zero, hv.initial_condition, lift, prj_inc, prj_inc]

end LeanBoard.Euler2D
