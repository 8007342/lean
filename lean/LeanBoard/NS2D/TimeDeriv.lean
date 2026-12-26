import Mathlib
import LeanBoard.NS2D.AprioriHm

/-! L10: bounds for the time derivatives.
Statements: `LeanBoard/Drafts/NS2D.lean`; plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

/-! ### The nonlinearity as a finite bilinear sum -/

private noncomputable def lerayCoeff (k : Freq) (i b : Fin 2) : ℂ :=
  (if i = b then 1 else 0) - if k = 0 then 0 else (k b : ℂ) * (k i : ℂ) / (freqNormSq k : ℂ)

private lemma lerayAt_eq_sum (k : Freq) (x : Fin 2 → ℂ) (i : Fin 2) :
    lerayAt k x i = ∑ b, lerayCoeff k i b * x b := by
  by_cases hk : k = 0
  · fin_cases i <;> simp [lerayAt, lerayCoeff, hk]
  · fin_cases i <;> simp [lerayAt, lerayCoeff, hk] <;> ring

private noncomputable def nonlinCoeff (N : ℕ) (k : Freq) (i : Fin 2) (q : Freq × Fin 2 × Fin 2) : ℂ :=
  if k ∈ freqBox N then
    lerayCoeff k i q.2.2 * (2 * Real.pi * Complex.I * ((k q.2.1 - q.1 q.2.1 : ℤ) : ℂ))
  else 0

private lemma galerkinNonlin_eq_sum {N : ℕ} {v : Mode2} (hv : SupportedIn N v) (w : Mode2) (k : Freq) (i : Fin 2) :
    galerkinNonlin N v w k i = ∑ q ∈ freqBox N ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2)),
      nonlinCoeff N k i q * (v q.1 q.2.1 * w (k - q.1) q.2.2) := by
  by_cases hk : k ∈ freqBox N
  · have ha : ∀ b, advectMode v w k b = (2 * Real.pi * Complex.I) * ∑ m ∈ freqBox N,
        ((v m 0 * ((k 0 - m 0 : ℤ) : ℂ) + v m 1 * ((k 1 - m 1 : ℤ) : ℂ)) * w (k - m) b) := by
      intro b
      unfold advectMode
      rw [tsum_eq_sum fun m hm => by simp [hv m hm]]
    simp only [galerkinNonlin, truncBox, if_pos hk, lerayMode, lerayAt_eq_sum, ha, nonlinCoeff,
      Finset.sum_product, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  · simp [galerkinNonlin, truncBox, nonlinCoeff, hk]

private lemma galerkinNonlin_supp (N : ℕ) (v w : Mode2) : SupportedIn N (galerkinNonlin N v w) := by
  intro k hk
  simp [galerkinNonlin, truncBox, hk]

/-! ### Derivatives of a Galerkin solution -/

/-- The mode family of the `j`-th time derivative. -/
private noncomputable def timeD (u : ℝ → Mode2) (j : ℕ) (t : ℝ) : Mode2 :=
  fun k i => iteratedDerivWithin j (fun τ => u τ k i) (Ici 0) t

private noncomputable def linCoeff (nu : ℝ) (k : Freq) : ℂ := (nu : ℂ) * (-(2 * Real.pi) ^ 2 * freqNormSq k : ℂ)

section Sol

variable {N : ℕ} {nu : ℝ} {u₀ : Mode2} {u : ℝ → Mode2}

private lemma sol_hasDeriv (h : IsGalerkinSol N nu u₀ u) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (k : Freq) (i : Fin 2) :
    HasDerivWithinAt (fun τ => u τ k i)
      (linCoeff nu k * u t k i - ∑ q ∈ freqBox N ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2)),
        nonlinCoeff N k i q * (u t q.1 q.2.1 * u t (k - q.1) q.2.2)) (Ici 0) t := by
  rw [← galerkinNonlin_eq_sum (h.1 t ht).1]
  by_cases hk : k ∈ freqBox N
  · refine (h.2.2 t ht k hk i).congr_deriv ?_
    simp only [linCoeff, laplacianMode]
    ring
  · have e : ∀ τ ∈ Ici (0 : ℝ), u τ k i = 0 := fun τ hτ => by rw [(h.1 τ hτ).1 k hk]; rfl
    rw [galerkinNonlin_supp N _ _ k hk, e t ht]
    simpa using (hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℂ)).congr e (e t ht)

private lemma sol_derivWithin (h : IsGalerkinSol N nu u₀ u) (k : Freq) (i : Fin 2) :
    EqOn (derivWithin (fun τ => u τ k i) (Ici 0))
      (fun t => linCoeff nu k * u t k i - ∑ q ∈ freqBox N ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2)),
        nonlinCoeff N k i q * (u t q.1 q.2.1 * u t (k - q.1) q.2.2)) (Ici 0) :=
  fun t ht => (sol_hasDeriv h ht k i).derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma sol_contDiffOn (h : IsGalerkinSol N nu u₀ u) (n : ℕ) :
    ∀ k i, ContDiffOn ℝ n (fun τ => u τ k i) (Ici 0) := by
  induction n with
  | zero =>
    intro k i
    exact contDiffOn_zero.2 fun t ht => (sol_hasDeriv h ht k i).continuousWithinAt
  | succ n ih =>
    intro k i
    push_cast
    refine (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)).2
      ⟨fun t ht => (sol_hasDeriv h ht k i).differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ (sol_derivWithin h k i)
    exact (contDiffOn_const.mul (ih k i)).sub
      (ContDiffOn.sum fun q _ => contDiffOn_const.mul ((ih _ _).mul (ih _ _)))

private lemma timeD_supp (h : IsGalerkinSol N nu u₀ u) (j : ℕ) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    SupportedIn N (timeD u j t) := by
  intro k hk
  ext i
  have e : EqOn (fun τ => u τ k i) (fun _ => (0 : ℂ)) (Ici 0) := fun τ hτ => by
    simp [(h.1 τ hτ).1 k hk]
  simp only [timeD]
  rw [iteratedDerivWithin_congr e ht, iteratedDerivWithin_const]
  simp

private lemma timeD_succ (h : IsGalerkinSol N nu u₀ u) (j : ℕ) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    timeD u (j + 1) t = (nu : ℂ) • laplacianMode (timeD u j t) +
      ∑ p ∈ Finset.range (j + 1), (-(j.choose p : ℂ)) • galerkinNonlin N (timeD u p t) (timeD u (j - p) t) := by
  have hs := uniqueDiffOn_Ici (0 : ℝ)
  have hc := fun k i => sol_contDiffOn h j k i t ht
  ext k i
  have hprod : ∀ q : Freq × Fin 2 × Fin 2, ContDiffWithinAt ℝ j
      (fun τ => u τ q.1 q.2.1 * u τ (k - q.1) q.2.2) (Ici 0) t := fun q => (hc _ _).mul (hc _ _)
  have e1 : timeD u (j + 1) t k i = linCoeff nu k * timeD u j t k i -
      ∑ q ∈ freqBox N ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2)), nonlinCoeff N k i q *
        ∑ p ∈ Finset.range (j + 1), (j.choose p : ℂ) * timeD u p t q.1 q.2.1 * timeD u (j - p) t (k - q.1) q.2.2 := by
    simp only [timeD]
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr (sol_derivWithin h k i) ht]
    refine (iteratedDerivWithin_sub ht hs (contDiffWithinAt_const.mul (hc k i))
        (ContDiffWithinAt.sum fun q _ => contDiffWithinAt_const.mul (hprod q))).trans ?_
    rw [iteratedDerivWithin_const_mul ht hs _ (hc k i),
      iteratedDerivWithin_fun_sum ht hs fun q _ => contDiffWithinAt_const.mul (hprod q)]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [iteratedDerivWithin_const_mul ht hs _ (hprod q)]
    congr 1
    exact iteratedDerivWithin_mul ht hs (hc _ _) (hc _ _)
  rw [e1]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    galerkinNonlin_eq_sum (timeD_supp h _ ht), laplacianMode, linCoeff, Finset.mul_sum]
  rw [Finset.sum_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring

end Sol

/-! ### Families that are bounded in every Sobolev norm -/

private lemma memH_of_supp {N : ℕ} {v : Mode2} (hv : SupportedIn N v) (s : ℝ) : MemH s v :=
  summable_of_ne_finset_zero (s := freqBox N) fun k hk => by simp [hv k hk, vecNormSq]

private lemma vecNormSq_smul' (c : ℂ) (w : Fin 2 → ℂ) : vecNormSq (c • w) = ‖c‖ ^ 2 * vecNormSq w := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul]
  ring

private lemma vecNormSq_add_le' (v w : Fin 2 → ℂ) : vecNormSq (v + w) ≤ 2 * (vecNormSq v + vecNormSq w) := by
  have h : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := fun a b => by
    have := norm_add_le a b
    nlinarith [norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]
  simp only [vecNormSq, Pi.add_apply]
  linarith [h (v 0) (w 0), h (v 1) (w 1)]

private lemma vecNormSq_lerayAt_le (k : Freq) (w : Fin 2 → ℂ) : vecNormSq (lerayAt k w) ≤ vecNormSq w := by
  by_cases hk : k = 0
  · simp [lerayAt, hk]
  have hq : 0 < (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by
    by_contra hn
    have h0 : (k 0 : ℝ) = 0 := by nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]
    have h1 : (k 1 : ℝ) = 0 := by nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]
    exact hk (by ext i; fin_cases i <;> simpa using (by assumption_mod_cast))
  have hqc : (k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hq.ne'
  set z : ℂ := (k 1 : ℂ) * w 0 - (k 0 : ℂ) * w 1 with hz
  set q : ℝ := (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 with hqd
  have e0 : lerayAt k w 0 = (((k 1 : ℝ) / q : ℝ) : ℂ) * z := by
    simp only [lerayAt, if_neg hk, freqNormSq, hqd, hz]
    push_cast
    field_simp
    ring
  have e1 : lerayAt k w 1 = ((-(k 0 : ℝ) / q : ℝ) : ℂ) * z := by
    simp only [lerayAt, if_neg hk, freqNormSq, hqd, hz]
    push_cast
    field_simp
    ring
  have hzle : ‖z‖ ^ 2 ≤ q * vecNormSq w := by
    have h1 : ‖z‖ ≤ |(k 1 : ℝ)| * ‖w 0‖ + |(k 0 : ℝ)| * ‖w 1‖ := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      simp [norm_mul]
    have h2 := pow_le_pow_left₀ (norm_nonneg z) h1 2
    refine h2.trans ?_
    simp only [hqd, vecNormSq]
    rw [← sq_abs (k 0 : ℝ), ← sq_abs (k 1 : ℝ)]
    nlinarith [sq_nonneg (|(k 0 : ℝ)| * ‖w 0‖ - |(k 1 : ℝ)| * ‖w 1‖)]
  have e : vecNormSq (lerayAt k w) = ‖z‖ ^ 2 / q := by
    simp only [vecNormSq, e0, e1, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    rw [hqd]
    ring
  rw [e, div_le_iff₀ hq]
  linarith

/-- Supported in the boxes, with a bound for every Sobolev norm that is uniform in the family. -/
private def BddFam {ι : Type} (N : ι → ℕ) (F : ι → Mode2) : Prop :=
  (∀ x, SupportedIn (N x) (F x)) ∧ ∀ m : ℕ, ∃ M : ℝ, ∀ x, sobolevNormSq (m : ℝ) (F x) ≤ M

namespace BddFam

variable {ι : Type} {N : ι → ℕ} {F G : ι → Mode2}

private lemma zero : BddFam N (fun _ : ι => (0 : Mode2)) :=
  ⟨fun _ _ _ => rfl, fun m => ⟨0, fun _ => by simp [sobolevNormSq, vecNormSq]⟩⟩

private lemma add (hF : BddFam N F) (hG : BddFam N G) : BddFam N (fun x => F x + G x) := by
  have hS : ∀ x, SupportedIn (N x) (F x + G x) := fun x k hk => by simp [hF.1 x k hk, hG.1 x k hk]
  refine ⟨hS, fun m => ?_⟩
  obtain ⟨A, hA⟩ := hF.2 m
  obtain ⟨B, hB⟩ := hG.2 m
  refine ⟨2 * (A + B), fun x => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (hA x) (hB x)) zero_le_two)
  rw [sobolevNormSq_natCast_eq_sum (hS x), sobolevNormSq_natCast_eq_sum (hF.1 x),
    sobolevNormSq_natCast_eq_sum (hG.1 x), ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have := mul_le_mul_of_nonneg_left (vecNormSq_add_le' (F x k) (G x k)) (pow_nonneg (sobolevWeight_pos k).le m)
  simp only [Pi.add_apply] at this ⊢
  linarith

private lemma smul (c : ℂ) (hF : BddFam N F) : BddFam N (fun x => c • F x) := by
  have hS : ∀ x, SupportedIn (N x) (c • F x) := fun x k hk => by simp [hF.1 x k hk]
  refine ⟨hS, fun m => ?_⟩
  obtain ⟨A, hA⟩ := hF.2 m
  refine ⟨‖c‖ ^ 2 * A, fun x => ?_⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hA x) (sq_nonneg ‖c‖))
  rw [sobolevNormSq_natCast_eq_sum (hS x), sobolevNormSq_natCast_eq_sum (hF.1 x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.smul_apply, vecNormSq_smul']
  ring

private lemma sum {κ : Type} (s : Finset κ) {H : κ → ι → Mode2} (h : ∀ p ∈ s, BddFam N (H p)) :
    BddFam N (fun x => ∑ p ∈ s, H p x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun p hp => h p (Finset.mem_insert_of_mem hp))

private lemma laplacian (hF : BddFam N F) : BddFam N (fun x => laplacianMode (F x)) := by
  have hS : ∀ x, SupportedIn (N x) (laplacianMode (F x)) := fun x k hk => by
    ext i; simp [laplacianMode, hF.1 x k hk]
  refine ⟨hS, fun m => ?_⟩
  obtain ⟨A, hA⟩ := hF.2 (m + 2)
  refine ⟨((2 * Real.pi) ^ 2) ^ 2 * A, fun x => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hA x) (by positivity))
  rw [sobolevNormSq_natCast_eq_sum (hS x), sobolevNormSq_natCast_eq_sum (hF.1 x), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have e : laplacianMode (F x) k = ((-(2 * Real.pi) ^ 2 * freqNormSq k : ℝ) : ℂ) • F x k := by
    ext i; simp [laplacianMode]
  rw [e, vecNormSq_smul', Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h0 := freqNormSq_nonneg k
  have hq : freqNormSq k ^ 2 ≤ sobolevWeight k ^ 2 :=
    pow_le_pow_left₀ h0 (by unfold sobolevWeight; linarith) 2
  have hw := pow_nonneg (sobolevWeight_pos k).le m
  have := mul_le_mul_of_nonneg_left hq
    (mul_nonneg (mul_nonneg (sq_nonneg ((2 * Real.pi) ^ 2)) hw) (vecNormSq_nonneg (F x k)))
  calc _ = ((2 * Real.pi) ^ 2) ^ 2 * sobolevWeight k ^ m * vecNormSq (F x k) * freqNormSq k ^ 2 := by ring
    _ ≤ _ := this
    _ = _ := by ring

private lemma nonlin (hF : BddFam N F) (hG : BddFam N G) :
    BddFam N (fun x => galerkinNonlin (N x) (F x) (G x)) := by
  refine ⟨fun x => galerkinNonlin_supp _ _ _, fun m => ?_⟩
  obtain ⟨C, hC, htame⟩ := advectMode_tame_bound (m + 2) (by omega)
  obtain ⟨A₂, hA₂⟩ := hF.2 2
  obtain ⟨A, hA⟩ := hF.2 (m + 2)
  obtain ⟨B₃, hB₃⟩ := hG.2 3
  obtain ⟨B, hB⟩ := hG.2 (m + 2 + 1)
  refine ⟨C * (A₂ * B + A * B₃), fun x => ?_⟩
  obtain ⟨hmem, hle⟩ := htame (F x) (G x) (memH_of_supp (hF.1 x) _) (memH_of_supp (hG.1 x) _)
  have h1 : sobolevNormSq (m : ℝ) (galerkinNonlin (N x) (F x) (G x)) ≤
      sobolevNormSq ((m + 2 : ℕ) : ℝ) (advectMode (F x) (G x)) := by
    rw [sobolevNormSq_eq_sum (galerkinNonlin_supp _ _ _)]
    refine le_trans (Finset.sum_le_sum fun k hk => ?_)
      (hmem.sum_le_tsum (freqBox (N x)) fun k _ => sobolev_term_nonneg _ _ k)
    have e : galerkinNonlin (N x) (F x) (G x) k = lerayAt k (advectMode (F x) (G x) k) := by
      simp [galerkinNonlin, truncBox, hk, lerayMode]
    rw [e]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (one_le_sobolevWeight k) (by push_cast; linarith))
      (vecNormSq_lerayAt_le k _) (vecNormSq_nonneg _) (Real.rpow_nonneg (sobolevWeight_pos k).le _)
  refine h1.trans (hle.trans (mul_le_mul_of_nonneg_left ?_ hC.le))
  have a2 := hA₂ x
  have a := hA x
  have b3 := hB₃ x
  have b := hB x
  rw [Nat.cast_ofNat] at a2 b3
  rw [Nat.cast_succ] at b
  exact add_le_add
    (mul_le_mul a2 b (sobolevNormSq_nonneg _ _) ((sobolevNormSq_nonneg _ _).trans a2))
    (mul_le_mul a b3 (sobolevNormSq_nonneg _ _) ((sobolevNormSq_nonneg _ _).trans a))

end BddFam

/-- **L10:** Uniform-in-`N` bounds on arbitrary time derivatives `∂ₜ^j u_N` in `H^m` on `[0, T]`
(differentiating the Galerkin ODE inductively in `j`, using L3c and L9). -/
theorem galerkin_time_deriv_bound {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode2} (hu₀ : RapidDecay u₀)
    (j m : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (u : ℝ → Mode2), IsGalerkinSol N nu u₀ u →
      ∀ t ∈ Icc 0 T,
        sobolevNormSq (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => u τ k i) (Ici 0) t) ≤ M := by
  let ι : Type := {p : ℕ × (ℝ → Mode2) × ℝ // IsGalerkinSol p.1 nu u₀ p.2.1 ∧ p.2.2 ∈ Icc 0 T}
  have key : ∀ j : ℕ, BddFam (fun x : ι => x.1.1) (fun x : ι => timeD x.1.2.1 j x.1.2.2) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero =>
        refine ⟨fun x => timeD_supp x.2.1 0 x.2.2.1, fun m => ?_⟩
        obtain ⟨M, -, hM⟩ := galerkin_Hm_bound hnu hu₀ m T hT
        refine ⟨M, fun x => ?_⟩
        have e : timeD x.1.2.1 0 x.1.2.2 = x.1.2.1 x.1.2.2 := by
          ext k i; simp [timeD]
        simp only [e]
        exact (hM x.1.1 x.1.2.1 x.2.1).1 _ x.2.2
      | succ j =>
        have e : (fun x : ι => timeD x.1.2.1 (j + 1) x.1.2.2) = fun x : ι =>
            (nu : ℂ) • laplacianMode (timeD x.1.2.1 j x.1.2.2) + ∑ p ∈ Finset.range (j + 1),
              (-(j.choose p : ℂ)) • galerkinNonlin x.1.1 (timeD x.1.2.1 p x.1.2.2)
                (timeD x.1.2.1 (j - p) x.1.2.2) := funext fun x => timeD_succ x.2.1 j x.2.2.1
        rw [e]
        refine ((ih j (by omega)).laplacian.smul _).add (BddFam.sum _ fun p hp => ?_)
        have hp' := Finset.mem_range.1 hp
        exact ((ih p hp').nonlin (ih (j - p) (by omega))).smul _
  obtain ⟨M, hM⟩ := (key j).2 m
  exact ⟨max M 0, le_max_right _ _, fun N u hu t ht =>
    (hM ⟨(N, u, t), hu, ht⟩).trans (le_max_left _ _)⟩

end LeanBoard.NS2D
