import LeanBoard.Euler2D.LogBound
import LeanBoard.Euler2D.Carried

/-!
# A bound on every `[0, T]` for flows without friction in the plane

`E8` of `plan/euler-2d.md`. Three barriers, one after the other: for the vorticity `ω`, which is carried unchanged; for
`∇ω`, where the logarithmic estimate gives `y' ≤ C y (1 + log y)`, so `y` stays below a double exponential; and for `∇²ω`,
where the inequality is linear. The velocity itself is never bounded: the mean velocity is free.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff

namespace LeanBoard.Euler2D

/-! ### The flow from its vorticity -/

section Slice

variable {u : Space 2 → Space 2}

private lemma comp_smooth (hu : InitialVelocityConditionPeriodic u) (j : Fin 2) : ContDiff ℝ ∞ fun y => u y j :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu.smooth

private lemma comp_per (hu : InitialVelocityConditionPeriodic u) (j : Fin 2) : IsOnePeriodic fun y => u y j :=
  fun x i => congrArg (fun w : Space 2 => w j) (hu.isOnePeriodic x i)

private lemma pd_comp (hu : ContDiff ℝ ∞ u) (i j : Fin 2) (x : Space 2) :
    pd i (fun y => u y j) x = fderiv ℝ u x (EuclideanSpace.single i 1) j := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x
    (hu.differentiable (by simp) x).hasFDerivAt).fderiv
  exact congrArg (fun A => A (EuclideanSpace.single i 1)) h

theorem vorticity_eq_pd (hu : ContDiff ℝ ∞ u) (x : Space 2) :
    vorticity u x = pd 0 (fun y => u y 1) x - pd 1 (fun y => u y 0) x := by
  rw [vorticity, pd_comp hu, pd_comp hu]

private lemma div_eq_pd (hu : InitialVelocityConditionPeriodic u) (x : Space 2) :
    pd 0 (fun y => u y 0) x + pd 1 (fun y => u y 1) x = 0 := by
  have h := hu.div_free x
  rw [divergence, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ), Fin.sum_univ_two] at h
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
    ContinuousLinearMap.coe_coe] at h
  rw [pd_comp hu.smooth, pd_comp hu.smooth]
  exact h

theorem vorticity_smooth (hu : InitialVelocityConditionPeriodic u) : ContDiff ℝ ∞ (vorticity u) := by
  rw [funext (vorticity_eq_pd hu.smooth)]
  exact (pd_contDiff (comp_smooth hu 1) 0).sub (pd_contDiff (comp_smooth hu 0) 1)

theorem vorticity_periodic (hu : InitialVelocityConditionPeriodic u) : IsOnePeriodic (vorticity u) := fun x i => by
  rw [vorticity_eq_pd hu.smooth, vorticity_eq_pd hu.smooth, pd_periodic (comp_per hu 1) 0 x i,
    pd_periodic (comp_per hu 0) 1 x i]

private lemma pd_sub {f g : Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : Fin 2) (x : Space 2) :
    pd j (fun x => f x - g x) x = pd j f x - pd j g x := by
  simp only [pd]
  rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private lemma pd_neg (f : Space 2 → ℝ) (j : Fin 2) : pd j (fun x => -f x) = fun x => -pd j f x := by
  funext x
  simp only [pd]
  rw [fderiv_fun_neg]
  rfl

/-- `Δu₀ = -∂₁ω` and `Δu₁ = ∂₀ω`. -/
private lemma lap_comp (hu : InitialVelocityConditionPeriodic u) :
    (lap fun y => u y 0) = pd 1 (fun x => -vorticity u x) ∧ (lap fun y => u y 1) = pd 0 (vorticity u) := by
  have h0 := comp_smooth hu 0
  have h1 := comp_smooth hu 1
  have hdiv : (pd 0 fun y => u y 0) = fun x => -pd 1 (fun y => u y 1) x := funext fun x => by linarith [div_eq_pd hu x]
  have hdiv' : (pd 1 fun y => u y 1) = fun x => -pd 0 (fun y => u y 0) x := funext fun x => by linarith [div_eq_pd hu x]
  constructor
  · funext x
    rw [pd_neg, funext (vorticity_eq_pd hu.smooth)]
    beta_reduce
    rw [pd_sub (pd_contDiff h1 0) (pd_contDiff h0 1), lap,
      congrFun (pd_comm h1 1 0) x, hdiv', pd_neg]
    ring
  · funext x
    rw [funext (vorticity_eq_pd hu.smooth), pd_sub (pd_contDiff h1 0) (pd_contDiff h0 1), lap,
      congrFun (pd_comm h0 0 1) x, hdiv, pd_neg]
    ring

/-- The size of `∇Δu` is that of `∇²ω`. -/
private lemma abs_pd_lap_le (hu : InitialVelocityConditionPeriodic u) {G : ℝ}
    (h : ∀ i l x, |pd i (pd l (vorticity u)) x| ≤ G) (i j : Fin 2) (x : Space 2) :
    |pd j (lap fun y => u y i) x| ≤ G := by
  obtain ⟨h0, h1⟩ := lap_comp hu
  fin_cases i
  · change |pd j (lap fun y => u y 0) x| ≤ G
    rw [h0, pd_neg, pd_neg, abs_neg]
    exact h j 1 x
  · change |pd j (lap fun y => u y 1) x| ≤ G
    rw [h1]
    exact h j 0 x

/-- `C` serves for the first and second derivatives of every flow, from maxima of the vorticity and its derivatives. -/
private def GradBound (C : ℝ) : Prop := ∀ u : Space 2 → Space 2, InitialVelocityConditionPeriodic u →
    (∀ W G δ : ℝ, 0 < δ → δ ≤ 1 → (∀ x, |vorticity u x| ≤ W) → (∀ j x, |pd j (vorticity u) x| ≤ G) →
      ∀ i j x, |pd i (fun y => u y j) x| ≤ C * (δ * G + W * (1 + Real.log δ⁻¹))) ∧
    ∀ G H : ℝ, (∀ j x, |pd j (vorticity u) x| ≤ G) → (∀ i j x, |pd i (pd j (vorticity u)) x| ≤ H) →
      ∀ i m j x, |pd i (pd m fun y => u y j) x| ≤ C * (H + G)

private lemma exists_grad_bound : ∃ C : ℝ, 0 < C ∧ GradBound C := by
  obtain ⟨C, hC, h⟩ := gradient_log_bound
  refine ⟨C, hC, fun u hu => ⟨fun W G δ hδ hδ1 hW hG i j x => ?_, fun G H hG hH i m j x => ?_⟩⟩
  · obtain ⟨h0, h1⟩ := lap_comp hu
    fin_cases j
    · exact h _ (fun x => -vorticity u x) 1 (comp_smooth hu 0) (vorticity_smooth hu).neg (comp_per hu 0) (congrFun h0) W G
        δ hδ hδ1 (fun x => by rw [abs_neg]; exact hW x) (fun j x => by rw [pd_neg, abs_neg]; exact hG j x) i x
    · exact h _ _ 0 (comp_smooth hu 1) (vorticity_smooth hu) (comp_per hu 1) (congrFun h1) W G δ hδ hδ1 hW hG i x
  · have hw := vorticity_smooth hu
    obtain ⟨h0, h1⟩ := lap_comp hu
    have e : C * (H + G) = C * (1 * H + G * (1 + Real.log 1⁻¹)) := by simp
    rw [e]
    fin_cases j
    · refine h _ (pd m fun x => -vorticity u x) 1 (pd_contDiff (comp_smooth hu 0) m) (pd_contDiff hw.neg m)
        (pd_periodic (comp_per hu 0) m) (fun x => ?_) G H 1 one_pos le_rfl (fun x => ?_) (fun j x => ?_) i x
      · rw [lap_pd (comp_smooth hu 0), pd_comm hw.neg 1 m]
        exact congrFun (congrArg (pd m) h0) x
      · rw [pd_neg, abs_neg]
        exact hG m x
      · rw [pd_neg, pd_neg, abs_neg]
        exact hH j m x
    · refine h _ (pd m (vorticity u)) 0 (pd_contDiff (comp_smooth hu 1) m) (pd_contDiff hw m)
        (pd_periodic (comp_per hu 1) m) (fun x => ?_) G H 1 one_pos le_rfl (hG m) (fun j x => hH j m x) i x
      rw [lap_pd (comp_smooth hu 1), pd_comm hw 0 m]
      exact congrFun (congrArg (pd m) h1) x

end Slice

/-! ### Smoothness in space and time -/

private lemma pd_joint {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {f : Space 2 → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => f z.1 z.2) (univ ×ˢ J)) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => pd i (f · z.2) z.1) (univ ×ˢ J) := by
  have h := (hf.fderivWithin (m := ∞) (uniqueDiffOn_univ.prod hJ) (by simp)).clm_apply
    (contDiffOn_const (c := ((EuclideanSpace.single i 1, 0) : Space 2 × ℝ)))
  refine h.congr fun z hz => ?_
  have h1 : HasFDerivWithinAt (fun y : Space 2 => ((y, z.2) : Space 2 × ℝ)) (.inl ℝ (Space 2) ℝ) univ z.1 :=
    (hasFDerivAt_prodMk_left z.1 z.2).hasFDerivWithinAt
  have h2 := (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt.comp (t := univ ×ˢ J) z.1 h1 fun y _ =>
    ⟨mem_univ _, hz.2⟩
  exact congrArg (fun A => A (EuclideanSpace.single i 1)) (hasFDerivWithinAt_univ.1 h2).fderiv

private lemma slice_ok {J : Set ℝ} {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ} (hv : NSOn 0 J v p) {t : ℝ}
    (ht : t ∈ J) : InitialVelocityConditionPeriodic (v · t) :=
  ⟨⟨(hv t ht).div_free, contDiffOn_univ.1 fun x _ => ContDiffWithinAt.comp (t := univ ×ˢ J)
    (g := fun z : Space 2 × ℝ => v z.1 z.2) (f := fun y : Space 2 => (y, t)) x ((hv t ht).vel x)
    (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩⟩, (hv t ht).per_v⟩

/-- The barrier for a sum of squares. -/
private lemma squares_lt_barrier {ι : Type} [Fintype ι] {S : ℝ} {f : ι → Space 2 → ℝ → ℝ} {U : Space 2 → ℝ → Space 2}
    {b b' : ℝ → ℝ} (hf : ∀ a, ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => f a z.1 z.2) (univ ×ˢ Ico 0 S))
    (hper : ∀ a, ∀ t ∈ Ico 0 S, IsOnePeriodic (f a · t)) (hb : ∀ t, HasDerivAt b (b' t) t)
    (h0 : ∀ x, ∑ a, f a x 0 ^ 2 < b 0)
    (hd : ∀ t ∈ Ioo 0 S, ∀ x, (∀ y, ∑ a, f a y t ^ 2 ≤ b t) → ∑ a, f a x t ^ 2 = b t →
      ∑ a, 2 * f a x t * fderiv ℝ (fun z : Space 2 × ℝ => f a z.1 z.2) (x, t) (U x t, 1) < b' t) :
    ∀ t ∈ Ico 0 S, ∀ x, ∑ a, f a x t ^ 2 < b t := by
  refine carried_lt_barrier (U := U) (b' := b') (g := fun x t => ∑ a, f a x t ^ 2)
    (continuousOn_finsetSum _ fun a _ => (hf a).continuousOn.pow 2) (fun t ht x i => ?_)
    (fun t _ => (hb t).continuousAt.continuousWithinAt) (fun t _ => hb t) h0 fun t ht x h1 h2 => ?_
  · exact Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) (hper a t ht x i)
  · have hn : (univ ×ˢ Ico 0 S : Set (Space 2 × ℝ)) ∈ 𝓝 (x, t) := prod_mem_nhds univ_mem (Ico_mem_nhds ht.1 ht.2)
    have hA := HasFDerivAt.fun_sum (u := Finset.univ) fun a (_ : a ∈ Finset.univ) =>
      (((hf a).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt.pow 2
    refine ⟨_, hA, lt_of_eq_of_lt ?_ (hd t ht x h1 h2)⟩
    simp

private lemma neg_mul_le {m M a c : ℝ} (h : |m| ≤ M) : -(a * (m * c)) ≤ M * ((a ^ 2 + c ^ 2) / 2) := by
  have h1 : |a * c| ≤ (a ^ 2 + c ^ 2) / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|a| - |c|), sq_abs a, sq_abs c]
  calc -(a * (m * c)) ≤ |-(a * (m * c))| := le_abs_self _
    _ = |m| * |a * c| := by rw [abs_neg, ← abs_mul]; congr 1; ring
    _ ≤ _ := mul_le_mul h h1 (abs_nonneg _) ((abs_nonneg _).trans h)

private lemma neg_mul3_le {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    -(a * (b * c)) ≤ A * (B * C) := by
  have hA := (abs_nonneg _).trans ha
  have hB := (abs_nonneg _).trans hb
  calc -(a * (b * c)) ≤ |-(a * (b * c))| := le_abs_self _
    _ = |a| * (|b| * |c|) := by rw [abs_neg, abs_mul, abs_mul]
    _ ≤ _ := mul_le_mul ha (mul_le_mul hb hc (abs_nonneg _) hB) (by positivity) hA

/-! ### The three barriers -/

section Barriers

variable {S : ℝ} {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ}

private lemma om_joint (hv : NSOn 0 (Ico 0 S) v p) :
    ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => vorticity (v · z.2) z.1) (univ ×ˢ Ico 0 S) := by
  have hJ : UniqueDiffOn ℝ (Ico 0 S) := uniqueDiffOn_Ico 0 S
  have hv' : ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => v z.1 z.2) (univ ×ˢ Ico 0 S) := fun z hz => (hv z.2 hz.2).vel z.1
  have hvj : ∀ j, ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => v z.1 z.2 j) (univ ×ˢ Ico 0 S) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hv'
  exact ((pd_joint hJ (f := fun x t => v x t 1) (hvj 1) 0).sub (pd_joint hJ (f := fun x t => v x t 0) (hvj 0) 1)).congr
    fun z hz => vorticity_eq_pd (slice_ok hv hz.2).smooth z.1

private lemma om_joint1 (hv : NSOn 0 (Ico 0 S) v p) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => pd i (vorticity (v · z.2)) z.1) (univ ×ˢ Ico 0 S) :=
  pd_joint (uniqueDiffOn_Ico 0 S) (f := fun x t => vorticity (v · t) x) (om_joint hv) i

private lemma om_joint2 (hv : NSOn 0 (Ico 0 S) v p) (i l : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : Space 2 × ℝ => pd i (pd l (vorticity (v · z.2))) z.1) (univ ×ˢ Ico 0 S) :=
  pd_joint (uniqueDiffOn_Ico 0 S) (f := fun x t => pd l (vorticity (v · t)) x) (om_joint1 hv l) i

private lemma single_le {ι : Type} [Fintype ι] (f : ι → ℝ) (a : ι) {q : ℝ} (hq : 0 ≤ q) (h : ∑ a, f a ^ 2 ≤ q ^ 2) :
    |f a| ≤ q :=
  abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun a => f a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans h)
    hq

/-- The vorticity does not grow. (The barrier rises a little, because it must be strict.) -/
private lemma barrier0 (hv : NSOn 0 (Ico 0 S) v p) {W : ℝ} (hW : ∀ x, |vorticity (v · 0) x| ≤ W) :
    ∀ t ∈ Ico 0 S, ∀ x, |vorticity (v · t) x| ≤ 1 + (W ^ 2 + 1 + S) := fun t ht x => by
  have h1 := squares_lt_barrier (ι := Unit) (f := fun _ x t => vorticity (v · t) x) (U := v)
    (b := fun t => W ^ 2 + 1 + t) (b' := fun _ => 1) (fun _ => om_joint hv)
    (fun _ t ht => vorticity_periodic (slice_ok hv ht)) (fun t => (hasDerivAt_id t).const_add _) (fun x => by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      nlinarith [sq_abs (vorticity (v · 0) x), hW x, abs_nonneg (vorticity (v · 0) x)])
    (fun t ht x _ _ => by
      have h2 : fderiv ℝ (fun z : Space 2 × ℝ => vorticity (v · z.2) z.1) (x, t) (v x t, 1) = 0 :=
        (vorticity_carried hv ht x).1
      simp only [Finset.univ_unique, Finset.sum_singleton, h2]
      norm_num) t ht x
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1
  have h3 : |vorticity (v · t) x| ≤ 1 + vorticity (v · t) x ^ 2 := by
    nlinarith [sq_abs (vorticity (v · t) x), sq_nonneg (|vorticity (v · t) x| - 1), abs_nonneg (vorticity (v · t) x)]
  linarith [ht.2]

/-- The exponent of the double exponential. -/
private noncomputable def expo (C Wb g t : ℝ) : ℝ := (2 + 2 * g) * Real.exp ((2 * C * (1 + Wb) + 1) * t) - 1

/-- The derivatives of the vorticity stay below a double exponential. -/
private lemma barrier1 (hv : NSOn 0 (Ico 0 S) v p) {C : ℝ} (hC : 0 < C) (hgrad : GradBound C) {Wb g : ℝ} (hWb : 0 ≤ Wb)
    (hg0 : 0 ≤ g) (hW : ∀ t ∈ Ico 0 S, ∀ x, |vorticity (v · t) x| ≤ Wb)
    (hg : ∀ j x, |pd j (vorticity (v · 0)) x| ≤ g) :
    ∀ t ∈ Ico 0 S, ∀ j x, |pd j (vorticity (v · t)) x| ≤ Real.exp (expo C Wb g t) := by
  set K := 2 * C * (1 + Wb) + 1 with hK
  have hK0 : 0 < K := by positivity
  let y : ℝ → ℝ := fun t => (2 + 2 * g) * Real.exp (K * t) - 1
  have hy0 : ∀ t, 0 ≤ t → 0 ≤ y t := fun t ht => by
    have : 1 ≤ Real.exp (K * t) := Real.one_le_exp (by positivity)
    simp only [y]
    nlinarith
  have hyd : ∀ t, HasDerivAt y (K * (1 + y t)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => K * s) K t := by simpa using (hasDerivAt_id t).const_mul K
    refine ((h1.exp.const_mul (2 + 2 * g)).sub_const 1).congr_deriv ?_
    simp only [y]
    ring
  have key := squares_lt_barrier (f := fun j x t => pd j (vorticity (v · t)) x) (U := v)
    (b := fun t => Real.exp (y t) ^ 2) (b' := fun t => 2 * Real.exp (y t) ^ 2 * (K * (1 + y t))) (om_joint1 hv)
    (fun j t ht => pd_periodic (vorticity_periodic (slice_ok hv ht)) j)
    (fun t => ((hyd t).exp.pow 2).congr_deriv (by simp; ring)) (fun x => ?_) (fun t ht x hle heq => ?_)
  · intro t ht j x
    exact single_le (fun j => pd j (vorticity (v · t)) x) j (Real.exp_pos _).le (key t ht x).le
  · simp only [Fin.sum_univ_two]
    have h3 : 2 + 2 * g ≤ Real.exp (y 0) := by
      have := Real.add_one_le_exp (y 0)
      simp only [y, mul_zero, Real.exp_zero, mul_one] at this ⊢
      linarith
    have h4 : (2 + 2 * g) ^ 2 ≤ Real.exp (y 0) ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
    have c := fun j => sq_le_sq' (abs_le.1 (hg j x)).1 (abs_le.1 (hg j x)).2
    nlinarith [c 0, c 1]
  · have htS := Ioo_subset_Ico_self ht
    have hβ := Real.exp_pos (y t)
    have hj : ∀ j z, |pd j (vorticity (v · t)) z| ≤ Real.exp (y t) := fun j z =>
      single_le (fun j => pd j (vorticity (v · t)) z) j hβ.le (hle z)
    have hyt := hy0 t ht.1.le
    have hδ1 : (Real.exp (y t))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp hyt)
    have hM := (hgrad _ (slice_ok hv htS)).1 Wb _ _ (inv_pos.2 hβ) hδ1 (hW t htS) hj
    rw [inv_mul_cancel₀ hβ.ne', inv_inv, Real.log_exp] at hM
    have e : ∀ i, fderiv ℝ (fun z : Space 2 × ℝ => pd i (vorticity (v · z.2)) z.1) (x, t) (v x t, 1) =
      -∑ j, pd i (fun y => v y t j) x * pd j (vorticity (v · t)) x := (vorticity_carried hv ht x).2.1
    simp only [e, Fin.sum_univ_two] at heq ⊢
    have q := fun i j => neg_mul_le (a := pd i (vorticity (v · t)) x) (c := pd j (vorticity (v · t)) x) (hM i j x)
    have hlt : 4 * (C * (1 + Wb * (1 + y t))) < 2 * (K * (1 + y t)) := by
      rw [hK]
      nlinarith [mul_nonneg hC.le hyt]
    generalize C * (1 + Wb * (1 + y t)) = M at q hlt
    have hβ2 : 0 < Real.exp (y t) ^ 2 := by positivity
    calc _ = 2 * (-(pd 0 (vorticity (v · t)) x * (pd 0 (fun y => v y t 0) x * pd 0 (vorticity (v · t)) x)) +
          -(pd 0 (vorticity (v · t)) x * (pd 0 (fun y => v y t 1) x * pd 1 (vorticity (v · t)) x)) +
          -(pd 1 (vorticity (v · t)) x * (pd 1 (fun y => v y t 0) x * pd 0 (vorticity (v · t)) x)) +
          -(pd 1 (vorticity (v · t)) x * (pd 1 (fun y => v y t 1) x * pd 1 (vorticity (v · t)) x))) := by ring
      _ ≤ 4 * M * (pd 0 (vorticity (v · t)) x ^ 2 + pd 1 (vorticity (v · t)) x ^ 2) := by
          linarith [q 0 0, q 0 1, q 1 0, q 1 1]
      _ = 4 * M * Real.exp (y t) ^ 2 := by rw [heq]
      _ < 2 * (K * (1 + y t)) * Real.exp (y t) ^ 2 := mul_lt_mul_of_pos_right hlt hβ2
      _ = _ := by ring

/-- The barrier for the second derivatives. -/
private noncomputable def bar2 (C G D H t : ℝ) : ℝ :=
  (1 + 4 * H ^ 2) * Real.exp ((16 * (C * G + 2 * (C * G ^ 2) + 2 * D) + 1) * t)

/-- The growth of one second derivative along the flow, when all are at most `q`. -/
private lemma second_growth {o : Fin 2 → Fin 2 → ℝ} {o1 : Fin 2 → ℝ} {V2 : Fin 2 → Fin 2 → Fin 2 → ℝ}
    {V1 : Fin 2 → Fin 2 → ℝ} {q P G D : ℝ} (ho : ∀ i l, |o i l| ≤ q) (h2 : ∀ i l j, |V2 i l j| ≤ P) 
    (h1 : ∀ j, |o1 j| ≤ G) (hD : ∀ i j, |V1 i j| ≤ D) (i l : Fin 2) :
    2 * o i l * -∑ j, (V2 i l j * o1 j + V1 l j * o i j + V1 i j * o l j) ≤ 4 * (q * (P * G) + 2 * (q * (D * q))) := by
  rw [Fin.sum_univ_two]
  have s1 := fun j => neg_mul3_le (ho i l) (h2 i l j) (h1 j)
  have s2 := fun j => neg_mul3_le (ho i l) (hD l j) (ho i j)
  have s3 := fun j => neg_mul3_le (ho i l) (hD i j) (ho l j)
  linarith [s1 0, s1 1, s2 0, s2 1, s3 0, s3 1]

/-- The second derivatives of the vorticity grow at most exponentially. -/
private lemma barrier2 (hv : NSOn 0 (Ico 0 S) v p) {C : ℝ} (hC : 0 < C) (hgrad : GradBound C) {G D H : ℝ} (hG0 : 0 ≤ G)
    (hD0 : 0 ≤ D) (hG : ∀ t ∈ Ico 0 S, ∀ j x, |pd j (vorticity (v · t)) x| ≤ G)
    (hD : ∀ t ∈ Ico 0 S, ∀ i j x, |pd i (fun y => v y t j) x| ≤ D)
    (hH : ∀ i l x, |pd i (pd l (vorticity (v · 0))) x| ≤ H) :
    ∀ t ∈ Ico 0 S, ∀ i l x, |pd i (pd l (vorticity (v · t))) x| ≤ √(bar2 C G D H t) := by
  set K := 16 * (C * G + 2 * (C * G ^ 2) + 2 * D) + 1 with hK
  have hK0 : 0 < K := by positivity
  have hbpos : ∀ t, 0 < bar2 C G D H t := fun t => by unfold bar2; positivity
  have key := squares_lt_barrier (ι := Fin 2 × Fin 2) (f := fun a x t => pd a.1 (pd a.2 (vorticity (v · t))) x) (U := v)
    (b := bar2 C G D H) (b' := fun t => K * bar2 C G D H t) (fun a => om_joint2 hv a.1 a.2)
    (fun a t ht => pd_periodic (pd_periodic (vorticity_periodic (slice_ok hv ht)) a.2) a.1) (fun t => ?_) (fun x => ?_)
    (fun t ht x hle heq => ?_)
  · intro t ht i l x
    refine single_le (fun a : Fin 2 × Fin 2 => pd a.1 (pd a.2 (vorticity (v · t))) x) (i, l) (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (hbpos t).le]
    exact (key t ht x).le
  · have h1 : HasDerivAt (fun s : ℝ => K * s) K t := by simpa using (hasDerivAt_id t).const_mul K
    refine (h1.exp.const_mul (1 + 4 * H ^ 2)).congr_deriv ?_
    simp only [bar2, ← hK]
    ring
  · simp only [bar2, mul_zero, Real.exp_zero, mul_one, Fintype.sum_prod_type, Fin.sum_univ_two]
    have q := fun i l => sq_le_sq' (abs_le.1 (hH i l x)).1 (abs_le.1 (hH i l x)).2
    linarith [q 0 0, q 0 1, q 1 0, q 1 1]
  · have htS := Ioo_subset_Ico_self ht
    have hb1 : 1 ≤ bar2 C G D H t := by
      have : 1 ≤ Real.exp (K * t) := Real.one_le_exp (mul_nonneg hK0.le ht.1.le)
      simp only [bar2, ← hK]
      nlinarith [sq_nonneg H]
    have hq2 := Real.sq_sqrt (hbpos t).le
    have hil : ∀ i l z, |pd i (pd l (vorticity (v · t))) z| ≤ √(bar2 C G D H t) := fun i l z => by
      refine single_le (fun a : Fin 2 × Fin 2 => pd a.1 (pd a.2 (vorticity (v · t))) z) (i, l) (Real.sqrt_nonneg _) ?_
      rw [hq2]
      exact hle z
    have hV := (hgrad _ (slice_ok hv htS)).2 G _ (hG t htS) hil
    have e : ∀ i l, fderiv ℝ (fun z : Space 2 × ℝ => pd i (pd l (vorticity (v · z.2))) z.1) (x, t) (v x t, 1) =
      -∑ j, (pd i (pd l fun y => v y t j) x * pd j (vorticity (v · t)) x +
        pd l (fun y => v y t j) x * pd i (pd j (vorticity (v · t))) x +
        pd i (fun y => v y t j) x * pd l (pd j (vorticity (v · t))) x) := (vorticity_carried hv ht x).2.2
    have r := second_growth (o := fun i l => pd i (pd l (vorticity (v · t))) x)
      (V2 := fun i l j => pd i (pd l fun y => v y t j) x) (V1 := fun i j => pd i (fun y => v y t j) x)
      (o1 := fun j => pd j (vorticity (v · t)) x) (fun i l => hil i l x) (fun i l j => hV i l j x)
      (fun j => hG t htS j x) (fun i j => hD t htS i j x)
    have hsum : ∑ a : Fin 2 × Fin 2, 2 * pd a.1 (pd a.2 (vorticity (v · t))) x *
        fderiv ℝ (fun z : Space 2 × ℝ => pd a.1 (pd a.2 (vorticity (v · z.2))) z.1) (x, t) (v x t, 1) ≤
        ∑ _a : Fin 2 × Fin 2, 4 * (√(bar2 C G D H t) * (C * (√(bar2 C G D H t) + G) * G) +
          2 * (√(bar2 C G D H t) * (D * √(bar2 C G D H t)))) :=
      Finset.sum_le_sum fun a _ => by
        rw [e]
        exact r a.1 a.2
    refine lt_of_le_of_lt hsum ?_
    have hq1 : √(bar2 C G D H t) ≤ √(bar2 C G D H t) ^ 2 := by nlinarith [Real.one_le_sqrt.2 hb1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    rw [hK]
    generalize √(bar2 C G D H t) = q at hq2 hq1
    generalize bar2 C G D H t = b at hq2 hb1
    subst hq2
    have hCG : 0 ≤ C * G ^ 2 := by positivity
    have a1 := mul_le_mul_of_nonneg_left hq1 hCG
    have a2 : 0 ≤ C * G ^ 2 * q ^ 2 := by positivity
    push_cast
    linarith

end Barriers

/-- **E8.** On every `[0, T]` the size is bounded by a number that depends only on `T` and the start. -/
theorem euler2_apriori {u₀ : Space 2 → Space 2} (hu₀ : InitialVelocityConditionPeriodic u₀) (T : ℝ) :
    ∃ B : ℝ, SizeLE B u₀ ∧ ∀ S : ℝ, 0 < S → S ≤ T → ∀ v p, NSOn 0 (Ico 0 S) v p → (∀ x, v x 0 = u₀ x) →
      ∀ t ∈ Ico 0 S, SizeLE B (v · t) := by
  obtain ⟨C, hC, hgrad⟩ := exists_grad_bound
  have hw₀ := vorticity_smooth hu₀
  have hp₀ := vorticity_periodic hu₀
  -- bounds at the start
  obtain ⟨W, hW0, hW⟩ := exists_bound hw₀.continuous hp₀
  obtain ⟨g, hg0, hg⟩ : ∃ g, 0 ≤ g ∧ ∀ j x, |pd j (vorticity u₀) x| ≤ g := by
    have b := fun i => exists_bound (pd_contDiff hw₀ i).continuous (pd_periodic hp₀ i)
    choose b hb0 hb using b
    exact ⟨∑ i, b i, Finset.sum_nonneg fun i _ => hb0 i, fun j x =>
      (hb j x).trans (Finset.single_le_sum (fun i _ => hb0 i) (Finset.mem_univ j))⟩
  obtain ⟨H, hH0, hH⟩ : ∃ H, 0 ≤ H ∧ ∀ i l x, |pd i (pd l (vorticity u₀)) x| ≤ H := by
    have b := fun a : Fin 2 × Fin 2 => exists_bound (pd_contDiff (pd_contDiff hw₀ a.2) a.1).continuous
      (pd_periodic (pd_periodic hp₀ a.2) a.1)
    choose b hb0 hb using b
    exact ⟨∑ a, b a, Finset.sum_nonneg fun a _ => hb0 a, fun i l x =>
      (hb (i, l) x).trans (Finset.single_le_sum (fun a _ => hb0 a) (Finset.mem_univ (i, l)))⟩
  set τ := max T 0
  have hτ0 : 0 ≤ τ := le_max_right _ _
  set Wb := 1 + (W ^ 2 + 1 + τ)
  have hWb : 0 ≤ Wb := by positivity
  set G := Real.exp (expo C Wb g τ) with hG
  have hG0 : 0 < G := Real.exp_pos _
  have hl : Real.log (1 : ℝ)⁻¹ = 0 := by simp
  set D := C * (1 * G + Wb * (1 + Real.log 1⁻¹)) with hD
  have hD0 : 0 ≤ D := by
    rw [hD, hl]
    positivity
  have hb0 : ∀ t, 0 < bar2 C G D H t := fun t => by unfold bar2; positivity
  have hE0 : 0 ≤ ∫ x in box 2, ‖u₀ x‖ ^ 2 := integral_nonneg fun x => by positivity
  refine ⟨(∫ x in box 2, ‖u₀ x‖ ^ 2) + H + (1 + bar2 C G D H τ), ⟨by linarith [hb0 τ], fun i j x =>
    (abs_pd_lap_le hu₀ hH i j x).trans (by linarith [hb0 τ])⟩, fun S hS hST v p hv h0 => ?_⟩
  have hSτ : S ≤ τ := hST.trans (le_max_left _ _)
  have e0 : (v · 0) = u₀ := funext h0
  rw [← e0] at hW hg hH
  have B0 : ∀ t ∈ Ico 0 S, ∀ x, |vorticity (v · t) x| ≤ Wb := fun t ht x =>
    (barrier0 hv hW t ht x).trans (by simp only [Wb]; linarith)
  have B1 : ∀ t ∈ Ico 0 S, ∀ j x, |pd j (vorticity (v · t)) x| ≤ G := fun t ht j x =>
    (barrier1 hv hC hgrad hWb hg0 B0 hg t ht j x).trans <| by
      have : t ≤ τ := ht.2.le.trans hSτ
      simp only [hG, expo]
      gcongr
  have B2 := barrier2 hv hC hgrad hG0.le hD0 B1
    (fun t ht => (hgrad _ (slice_ok hv ht)).1 Wb G 1 one_pos le_rfl (B0 t ht) (B1 t ht)) hH
  intro t ht
  refine ⟨?_, fun i j x => (abs_pd_lap_le (slice_ok hv ht) (B2 t ht) i j x).trans ?_⟩
  · have hE : (∫ x in box 2, ‖v x t‖ ^ 2) ≤ ∫ x in box 2, ‖u₀ x‖ ^ 2 := by
      rw [← e0]
      rcases ht.1.eq_or_lt with h1 | h1
      · rw [← h1]
      · exact (hv.mono (uniqueDiffOn_Icc h1) (Icc_subset_Ico_right ht.2)).energy_le le_rfl h1 ⟨h1.le, le_rfl⟩
    linarith [hb0 τ]
  · have h1 : bar2 C G D H t ≤ bar2 C G D H τ := by
      have : t ≤ τ := ht.2.le.trans hSτ
      have := hG0.le
      simp only [bar2]
      gcongr
    have h2 : √(bar2 C G D H t) ≤ 1 + bar2 C G D H t :=
      Real.sqrt_le_iff.2 ⟨by linarith [hb0 t], by nlinarith [hb0 t]⟩
    linarith

end LeanBoard.Euler2D
