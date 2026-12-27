import Mathlib
import LeanBoard.NS2D.AprioriHm
import LeanBoard.NS3D.LocalH2

/-! M7: on `[0, T]` every `H^m` norm and every time derivative of the 3D Galerkin solutions has a bound that does not
depend on `N`, given the bound in `H²`. Statements: `LeanBoard/Drafts/NSNext.lean`; plan: `plan/ns-next.md`.
The solutions are finitely supported, so every norm is a finite sum. The energy helpers come from `LocalH2.lean`,
Grönwall from 2D. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS3D

/-! ### Energies of a Galerkin solution -/

/-- `sobolevNormSq3_eq_sum` with a natural power. -/
private theorem sobolevNormSq3_natCast_eq_sum {N : ℕ} {u : Mode3} (hu : SupportedIn3 N u) (m : ℕ) :
    sobolevNormSq3 (m : ℝ) u = ∑ k ∈ freqBox3 N, sobolevWeight3 k ^ m * vecNormSq3 (u k) := by
  simp only [sobolevNormSq3_eq_sum hu, Real.rpow_natCast]

/-- The Sobolev norms increase with the exponent. -/
theorem sobolevNormSq3_mono {s r : ℝ} (hsr : s ≤ r) {u : Mode3} (hu : MemH3 r u) :
    sobolevNormSq3 s u ≤ sobolevNormSq3 r u :=
  (MemH3.mono hsr hu).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_sobolevWeight3 k) hsr) (vecNormSq3_nonneg _)) hu

/-- The right side of the weighted energy identity for the weight of `H^m`, by Young's inequality. -/
private theorem galerkin3_Hm_rhs_le {N : ℕ} {u : Mode3} (hS : SupportedIn3 N u) (m : ℕ)
    (hB : MemH3 (m : ℝ) (advectMode3 u u)) (a : ℝ) {e : ℝ} (he : 0 < e) :
    ∑ k ∈ freqBox3 N, sobolevWeight3 k ^ m * (-(2 * a) * (freqNormSq3 k * vecNormSq3 (u k)) -
        2 * (vecInner3 (advectMode3 u u k) (u k)).re) ≤
      -(2 * a) * ∑ k ∈ freqBox3 N, sobolevWeight3 k ^ m * freqNormSq3 k * vecNormSq3 (u k) +
        (e * sobolevNormSq3 (m : ℝ) (advectMode3 u u) + e⁻¹ * sobolevNormSq3 (m : ℝ) u) := by
  have h1 : ∑ k ∈ freqBox3 N, sobolevWeight3 k ^ m * vecNormSq3 (advectMode3 u u k) ≤
      sobolevNormSq3 (m : ℝ) (advectMode3 u u) := by
    have := hB.sum_le_tsum (freqBox3 N) fun k _ => sobolev_term3_nonneg (m : ℝ) (advectMode3 u u) k
    simpa only [Real.rpow_natCast, sobolevNormSq3] using this
  rw [sobolevNormSq3_natCast_eq_sum hS m]
  refine le_trans ?_ (add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left h1 he.le) _) _)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have := mul_le_mul_of_nonneg_left (neg_two_re_vecInner3_le he (advectMode3 u u k) (u k))
    (pow_nonneg (sobolevWeight3_pos k).le m)
  linarith

/-- **The differential inequality** `y' + ν z ≤ (K + ν h) y` with `K` chosen before `N` and `u`. -/
private theorem galerkin3_Hm_differential {nu : ℝ} (hnu : 0 < nu) {m : ℕ} (hm : 2 ≤ m) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) (u₀ : Mode3) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
      ∀ t, 0 ≤ t → sobolevNormSq3 2 (u t) ≤ A →
      ∃ d : ℝ, HasDerivWithinAt (fun τ => sobolevNormSq3 (m : ℝ) (u τ)) d (Ici 0) t ∧
        d + nu * sobolevNormSq3 ((m + 1 : ℕ) : ℝ) (u t) ≤
          (K + nu * sobolevNormSq3 3 (u t)) * sobolevNormSq3 (m : ℝ) (u t) := by
  obtain ⟨C, hC, hB⟩ := advectMode3_tame_bound m hm
  have hCA : 0 < C * (A + 1) := by positivity
  refine ⟨2 * nu + C * (A + 1) / nu, by positivity, fun N u₀ u hsol t ht hA2 => ?_⟩
  have hS := (hsol.1 t ht).1
  refine ⟨_, (galerkin3_weighted_hasDerivWithinAt hsol (fun k => sobolevWeight3 k ^ m) ht).congr
    (fun τ hτ => sobolevNormSq3_natCast_eq_sum (hsol.1 τ hτ).1 m) (sobolevNormSq3_natCast_eq_sum hS m), ?_⟩
  obtain ⟨hB1, hB2⟩ := hB (u t) (u t) (memH3_of_supportedIn3 hS _) (memH3_of_supportedIn3 hS _)
  have he : 0 < nu / (C * (A + 1)) := by positivity
  have hN := galerkin3_Hm_rhs_le hS m hB1 (nu * (2 * Real.pi) ^ 2) he
  have hsplit : ∑ k ∈ freqBox3 N, sobolevWeight3 k ^ m * freqNormSq3 k * vecNormSq3 (u t k) =
      sobolevNormSq3 ((m + 1 : ℕ) : ℝ) (u t) - sobolevNormSq3 (m : ℝ) (u t) := by
    rw [sobolevNormSq3_natCast_eq_sum hS, sobolevNormSq3_natCast_eq_sum hS, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]
    simp only [sobolevWeight3]
    ring
  have hzy : sobolevNormSq3 (m : ℝ) (u t) ≤ sobolevNormSq3 ((m + 1 : ℕ) : ℝ) (u t) :=
    sobolevNormSq3_mono (by push_cast; linarith) (memH3_of_supportedIn3 hS _)
  refine (add_le_add_left hN _).trans ?_
  rw [hsplit]
  rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hB2
  have hy := sobolevNormSq3_nonneg (m : ℝ) (u t)
  have hz := sobolevNormSq3_nonneg ((m + 1 : ℕ) : ℝ) (u t)
  have hh := sobolevNormSq3_nonneg 3 (u t)
  generalize sobolevNormSq3 (m : ℝ) (u t) = y at *
  generalize sobolevNormSq3 ((m + 1 : ℕ) : ℝ) (u t) = z at *
  generalize sobolevNormSq3 3 (u t) = h at *
  have hpi : 1 ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have h1 : 2 * nu * (z - y) ≤ 2 * nu * (2 * Real.pi) ^ 2 * (z - y) := by
    have : 0 ≤ 2 * nu * (z - y) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have h2 : nu / (C * (A + 1)) * sobolevNormSq3 (m : ℝ) (advectMode3 (u t) (u t)) ≤ nu * (z + y * h) := by
    calc _ ≤ nu / (C * (A + 1)) * (C * ((A + 1) * z + (A + 1) * (y * h))) := by
          refine mul_le_mul_of_nonneg_left (hB2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)) he.le
          have a1 : sobolevNormSq3 2 (u t) * z ≤ (A + 1) * z := mul_le_mul_of_nonneg_right (by linarith) hz
          have a2 : 0 ≤ A * (y * h) := by positivity
          linarith
      _ = _ := by field_simp
  rw [inv_div]
  linarith

/-- The case `m ≥ 2` of `galerkin3_local_Hm_bound`. -/
private theorem galerkin3_Hm_bound_of_two_le {nu T : ℝ} (hnu : 0 < nu) (hT : 0 ≤ T) {u₀ : Mode3} (hu₀ : RapidDecay3 u₀)
    (hH2 : ∃ M₂ : ℝ, ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq3 2 (u t) ≤ M₂) ∧
      (∫ t in Icc 0 T, sobolevNormSq3 3 (u t)) ≤ M₂)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq3 (m : ℝ) (u t) ≤ M) ∧
      (∫ t in Icc 0 T, sobolevNormSq3 ((m + 1 : ℕ) : ℝ) (u t)) ≤ M := by
  obtain ⟨M₂, hM₂⟩ := hH2
  set A := max M₂ 0 with hAdef
  have hA : 0 ≤ A := le_max_right _ _
  obtain ⟨K, hK, hdiff⟩ := galerkin3_Hm_differential hnu hm hA
  set Y := sobolevNormSq3 (m : ℝ) u₀ with hYdef
  have hY : 0 ≤ Y := sobolevNormSq3_nonneg _ _
  set G := K * T + nu * A with hGdef
  have hG : 0 ≤ G := by positivity
  set P := Y * Real.exp G with hPdef
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ (Y + P * G) / nu := by positivity
  refine ⟨P + (Y + P * G) / nu, by positivity, fun N u hsol => ?_⟩
  obtain ⟨hb', hi'⟩ := hM₂ N u hsol
  have hb := fun t ht => (hb' t ht).trans (le_max_left M₂ 0)
  have hi := hi'.trans (le_max_left M₂ 0)
  have hc := galerkin3_sobolevNormSq3_continuousOn hsol
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  have hint : ∫ t in (0 : ℝ)..T, (K + nu * sobolevNormSq3 3 (u t)) ≤ G := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((((hc 3).mono hsub).intervalIntegrable_of_Icc hT).const_mul nu), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      smul_eq_mul, sub_zero]
    linarith [mul_le_mul_of_nonneg_left hi hnu.le]
  obtain ⟨h1, h2⟩ := LeanBoard.NS2D.gronwall_integral_bound (Y := Y) (G := G) hT (hc m) (hc ((m + 1 : ℕ) : ℝ))
    (g := fun t => K + nu * sobolevNormSq3 3 (u t)) (continuousOn_const.add ((hc 3).const_smul nu))
    (fun t => sobolevNormSq3_nonneg _ _) (fun t => sobolevNormSq3_nonneg _ _)
    (fun t => add_nonneg hK (mul_nonneg hnu.le (sobolevNormSq3_nonneg _ _))) hnu.le
    (galerkin3_sobolevNormSq3_zero_le hsol (hu₀ m)) hint
    (fun t ht => hdiff N u₀ u hsol t ht.1 (hb t ht))
  refine ⟨fun t ht => (h1 t ht).trans (le_add_of_nonneg_right hQ), ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  refine le_trans ?_ (le_add_of_nonneg_left hP)
  rw [le_div_iff₀ hnu, mul_comm]
  exact h2

/-- Uniform-in-`N` `L^∞_t H^m_x ∩ L²_t H^{m+1}_x` bounds on `[0, T]` for every `m`, from the bound for `m = 2`. -/
theorem galerkin3_local_Hm_bound {nu T : ℝ} (hnu : 0 < nu) (hT : 0 ≤ T) {u₀ : Mode3} (hu₀ : RapidDecay3 u₀)
    (hH2 : ∃ M₂ : ℝ, ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq3 2 (u t) ≤ M₂) ∧
      (∫ t in Icc 0 T, sobolevNormSq3 3 (u t)) ≤ M₂)
    (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq3 (m : ℝ) (u t) ≤ M) ∧
      (∫ t in Icc 0 T, sobolevNormSq3 ((m + 1 : ℕ) : ℝ) (u t)) ≤ M := by
  obtain ⟨M, hM, h⟩ := galerkin3_Hm_bound_of_two_le hnu hT hu₀ hH2 (le_max_right m 2)
  refine ⟨M, hM, fun N u hsol => ?_⟩
  obtain ⟨h1, h2⟩ := h N u hsol
  have hc := galerkin3_sobolevNormSq3_continuousOn hsol
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  have hle : m ≤ max m 2 := le_max_left m 2
  refine ⟨fun t ht => (sobolevNormSq3_mono (by exact_mod_cast hle)
      (memH3_of_supportedIn3 (hsol.1 t ht.1).1 _)).trans (h1 t ht),
    le_trans ?_ h2⟩
  exact setIntegral_mono_on (((hc _).mono hsub).integrableOn_Icc) (((hc _).mono hsub).integrableOn_Icc)
    measurableSet_Icc fun t ht =>
      sobolevNormSq3_mono (by exact_mod_cast Nat.succ_le_succ hle) (memH3_of_supportedIn3 (hsol.1 t ht.1).1 _)

/-! ### The nonlinearity as a finite bilinear sum -/

private noncomputable def lerayCoeff (k : Freq3) (i b : Fin 3) : ℂ :=
  (if i = b then 1 else 0) - if k = 0 then 0 else (k b : ℂ) * (k i : ℂ) / (freqNormSq3 k : ℂ)

private lemma lerayAt3_eq_sum (k : Freq3) (x : Fin 3 → ℂ) (i : Fin 3) :
    lerayAt3 k x i = ∑ b, lerayCoeff k i b * x b := by
  by_cases hk : k = 0
  · fin_cases i <;> simp [lerayAt3, lerayCoeff, hk, Fin.sum_univ_three]
  · fin_cases i <;> simp [lerayAt3, lerayCoeff, hk, Fin.sum_univ_three] <;> ring

private noncomputable def nonlinCoeff (N : ℕ) (k : Freq3) (i : Fin 3) (q : Freq3 × Fin 3 × Fin 3) : ℂ :=
  if k ∈ freqBox3 N then
    lerayCoeff k i q.2.2 * (2 * Real.pi * Complex.I * ((k q.2.1 - q.1 q.2.1 : ℤ) : ℂ))
  else 0

private lemma galerkinNonlin3_eq_sum {N : ℕ} {v : Mode3} (hv : SupportedIn3 N v) (w : Mode3) (k : Freq3) (i : Fin 3) :
    galerkinNonlin3 N v w k i = ∑ q ∈ freqBox3 N ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3)),
      nonlinCoeff N k i q * (v q.1 q.2.1 * w (k - q.1) q.2.2) := by
  by_cases hk : k ∈ freqBox3 N
  · have ha : ∀ b, advectMode3 v w k b = (2 * Real.pi * Complex.I) * ∑ m ∈ freqBox3 N,
        ((v m 0 * ((k 0 - m 0 : ℤ) : ℂ) + v m 1 * ((k 1 - m 1 : ℤ) : ℂ) +
          v m 2 * ((k 2 - m 2 : ℤ) : ℂ)) * w (k - m) b) := by
      intro b
      unfold advectMode3
      rw [tsum_eq_sum fun m hm => by simp [hv m hm]]
    simp only [galerkinNonlin3, truncBox3, if_pos hk, lerayMode3, lerayAt3_eq_sum, ha, nonlinCoeff,
      Finset.sum_product, Fintype.sum_prod_type, Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  · simp [galerkinNonlin3, truncBox3, nonlinCoeff, hk]

private lemma galerkinNonlin3_supp (N : ℕ) (v w : Mode3) : SupportedIn3 N (galerkinNonlin3 N v w) := by
  intro k hk
  simp [galerkinNonlin3, truncBox3, hk]

/-! ### Derivatives of a Galerkin solution -/

/-- The mode family of the `j`-th time derivative. -/
private noncomputable def timeD (u : ℝ → Mode3) (j : ℕ) (t : ℝ) : Mode3 :=
  fun k i => iteratedDerivWithin j (fun τ => u τ k i) (Ici 0) t

private noncomputable def linCoeff (nu : ℝ) (k : Freq3) : ℂ := (nu : ℂ) * (-(2 * Real.pi) ^ 2 * freqNormSq3 k : ℂ)

section Sol

variable {N : ℕ} {nu : ℝ} {u₀ : Mode3} {u : ℝ → Mode3}

private lemma sol_hasDeriv (h : IsGalerkinSol3 N nu u₀ u) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (k : Freq3) (i : Fin 3) :
    HasDerivWithinAt (fun τ => u τ k i)
      (linCoeff nu k * u t k i - ∑ q ∈ freqBox3 N ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3)),
        nonlinCoeff N k i q * (u t q.1 q.2.1 * u t (k - q.1) q.2.2)) (Ici 0) t := by
  rw [← galerkinNonlin3_eq_sum (h.1 t ht).1]
  by_cases hk : k ∈ freqBox3 N
  · refine (h.2.2 t ht k hk i).congr_deriv ?_
    simp only [linCoeff, laplacianMode3]
    ring
  · have e : ∀ τ ∈ Ici (0 : ℝ), u τ k i = 0 := fun τ hτ => by rw [(h.1 τ hτ).1 k hk]; rfl
    rw [galerkinNonlin3_supp N _ _ k hk, e t ht]
    simpa using (hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℂ)).congr e (e t ht)

private lemma sol_derivWithin (h : IsGalerkinSol3 N nu u₀ u) (k : Freq3) (i : Fin 3) :
    EqOn (derivWithin (fun τ => u τ k i) (Ici 0))
      (fun t => linCoeff nu k * u t k i - ∑ q ∈ freqBox3 N ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3)),
        nonlinCoeff N k i q * (u t q.1 q.2.1 * u t (k - q.1) q.2.2)) (Ici 0) :=
  fun t ht => (sol_hasDeriv h ht k i).derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma sol_contDiffOn (h : IsGalerkinSol3 N nu u₀ u) (n : ℕ) :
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

private lemma timeD_supp (h : IsGalerkinSol3 N nu u₀ u) (j : ℕ) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    SupportedIn3 N (timeD u j t) := by
  intro k hk
  ext i
  have e : EqOn (fun τ => u τ k i) (fun _ => (0 : ℂ)) (Ici 0) := fun τ hτ => by
    simp [(h.1 τ hτ).1 k hk]
  simp only [timeD]
  rw [iteratedDerivWithin_congr e ht, iteratedDerivWithin_const]
  simp

private lemma timeD_succ (h : IsGalerkinSol3 N nu u₀ u) (j : ℕ) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    timeD u (j + 1) t = (nu : ℂ) • laplacianMode3 (timeD u j t) +
      ∑ p ∈ Finset.range (j + 1), (-(j.choose p : ℂ)) • galerkinNonlin3 N (timeD u p t) (timeD u (j - p) t) := by
  have hs := uniqueDiffOn_Ici (0 : ℝ)
  have hc := fun k i => sol_contDiffOn h j k i t ht
  ext k i
  have hprod : ∀ q : Freq3 × Fin 3 × Fin 3, ContDiffWithinAt ℝ j
      (fun τ => u τ q.1 q.2.1 * u τ (k - q.1) q.2.2) (Ici 0) t := fun q => (hc _ _).mul (hc _ _)
  have e1 : timeD u (j + 1) t k i = linCoeff nu k * timeD u j t k i -
      ∑ q ∈ freqBox3 N ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3)), nonlinCoeff N k i q *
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
    galerkinNonlin3_eq_sum (timeD_supp h _ ht), laplacianMode3, linCoeff, Finset.mul_sum]
  rw [Finset.sum_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring

end Sol

/-! ### Families that are bounded in every Sobolev norm -/

private lemma vecNormSq3_smul' (c : ℂ) (w : Fin 3 → ℂ) : vecNormSq3 (c • w) = ‖c‖ ^ 2 * vecNormSq3 w := by
  simp only [vecNormSq3, Pi.smul_apply, smul_eq_mul, norm_mul]
  ring

private lemma vecNormSq3_add_le' (v w : Fin 3 → ℂ) : vecNormSq3 (v + w) ≤ 2 * (vecNormSq3 v + vecNormSq3 w) := by
  have h : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := fun a b => by
    have := norm_add_le a b
    nlinarith [norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]
  simp only [vecNormSq3, Pi.add_apply]
  linarith [h (v 0) (w 0), h (v 1) (w 1), h (v 2) (w 2)]

/-- Supported in the boxes, with a bound for every Sobolev norm that is uniform in the family. -/
private def BddFam {ι : Type} (N : ι → ℕ) (F : ι → Mode3) : Prop :=
  (∀ x, SupportedIn3 (N x) (F x)) ∧ ∀ m : ℕ, ∃ M : ℝ, ∀ x, sobolevNormSq3 (m : ℝ) (F x) ≤ M

namespace BddFam

variable {ι : Type} {N : ι → ℕ} {F G : ι → Mode3}

private lemma zero : BddFam N (fun _ : ι => (0 : Mode3)) :=
  ⟨fun _ _ _ => rfl, fun m => ⟨0, fun _ => by simp [sobolevNormSq3, vecNormSq3]⟩⟩

private lemma add (hF : BddFam N F) (hG : BddFam N G) : BddFam N (fun x => F x + G x) := by
  have hS : ∀ x, SupportedIn3 (N x) (F x + G x) := fun x k hk => by simp [hF.1 x k hk, hG.1 x k hk]
  refine ⟨hS, fun m => ?_⟩
  obtain ⟨A, hA⟩ := hF.2 m
  obtain ⟨B, hB⟩ := hG.2 m
  refine ⟨2 * (A + B), fun x => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (hA x) (hB x)) zero_le_two)
  rw [sobolevNormSq3_natCast_eq_sum (hS x), sobolevNormSq3_natCast_eq_sum (hF.1 x),
    sobolevNormSq3_natCast_eq_sum (hG.1 x), ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have := mul_le_mul_of_nonneg_left (vecNormSq3_add_le' (F x k) (G x k)) (pow_nonneg (sobolevWeight3_pos k).le m)
  simp only [Pi.add_apply] at this ⊢
  linarith

private lemma smul (c : ℂ) (hF : BddFam N F) : BddFam N (fun x => c • F x) := by
  have hS : ∀ x, SupportedIn3 (N x) (c • F x) := fun x k hk => by simp [hF.1 x k hk]
  refine ⟨hS, fun m => ?_⟩
  obtain ⟨A, hA⟩ := hF.2 m
  refine ⟨‖c‖ ^ 2 * A, fun x => ?_⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hA x) (sq_nonneg ‖c‖))
  rw [sobolevNormSq3_natCast_eq_sum (hS x), sobolevNormSq3_natCast_eq_sum (hF.1 x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.smul_apply, vecNormSq3_smul']
  ring

private lemma sum {κ : Type} (s : Finset κ) {H : κ → ι → Mode3} (h : ∀ p ∈ s, BddFam N (H p)) :
    BddFam N (fun x => ∑ p ∈ s, H p x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun p hp => h p (Finset.mem_insert_of_mem hp))

private lemma laplacian (hF : BddFam N F) : BddFam N (fun x => laplacianMode3 (F x)) := by
  have hS : ∀ x, SupportedIn3 (N x) (laplacianMode3 (F x)) := fun x k hk => by
    ext i; simp [laplacianMode3, hF.1 x k hk]
  refine ⟨hS, fun m => ?_⟩
  obtain ⟨A, hA⟩ := hF.2 (m + 2)
  refine ⟨((2 * Real.pi) ^ 2) ^ 2 * A, fun x => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hA x) (by positivity))
  rw [sobolevNormSq3_natCast_eq_sum (hS x), sobolevNormSq3_natCast_eq_sum (hF.1 x), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have e : laplacianMode3 (F x) k = ((-(2 * Real.pi) ^ 2 * freqNormSq3 k : ℝ) : ℂ) • F x k := by
    ext i; simp [laplacianMode3]
  rw [e, vecNormSq3_smul', Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h0 := freqNormSq3_nonneg k
  have hq : freqNormSq3 k ^ 2 ≤ sobolevWeight3 k ^ 2 :=
    pow_le_pow_left₀ h0 (by unfold sobolevWeight3; linarith) 2
  have hw := pow_nonneg (sobolevWeight3_pos k).le m
  have := mul_le_mul_of_nonneg_left hq
    (mul_nonneg (mul_nonneg (sq_nonneg ((2 * Real.pi) ^ 2)) hw) (vecNormSq3_nonneg (F x k)))
  calc _ = ((2 * Real.pi) ^ 2) ^ 2 * sobolevWeight3 k ^ m * vecNormSq3 (F x k) * freqNormSq3 k ^ 2 := by ring
    _ ≤ _ := this
    _ = _ := by ring

private lemma nonlin (hF : BddFam N F) (hG : BddFam N G) :
    BddFam N (fun x => galerkinNonlin3 (N x) (F x) (G x)) := by
  refine ⟨fun x => galerkinNonlin3_supp _ _ _, fun m => ?_⟩
  obtain ⟨C, hC, htame⟩ := advectMode3_tame_bound (m + 2) (by omega)
  obtain ⟨A₂, hA₂⟩ := hF.2 2
  obtain ⟨A, hA⟩ := hF.2 (m + 2)
  obtain ⟨B₃, hB₃⟩ := hG.2 3
  obtain ⟨B, hB⟩ := hG.2 (m + 2 + 1)
  refine ⟨C * (A₂ * B + A * B₃), fun x => ?_⟩
  obtain ⟨hmem, hle⟩ := htame (F x) (G x) (memH3_of_supportedIn3 (hF.1 x) _) (memH3_of_supportedIn3 (hG.1 x) _)
  have h1 : sobolevNormSq3 (m : ℝ) (galerkinNonlin3 (N x) (F x) (G x)) ≤
      sobolevNormSq3 ((m + 2 : ℕ) : ℝ) (advectMode3 (F x) (G x)) := by
    rw [sobolevNormSq3_eq_sum (galerkinNonlin3_supp _ _ _)]
    refine le_trans (Finset.sum_le_sum fun k hk => ?_)
      (hmem.sum_le_tsum (freqBox3 (N x)) fun k _ => sobolev_term3_nonneg _ _ k)
    have e : galerkinNonlin3 (N x) (F x) (G x) k = lerayAt3 k (advectMode3 (F x) (G x) k) := by
      simp [galerkinNonlin3, truncBox3, hk, lerayMode3]
    rw [e]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (one_le_sobolevWeight3 k) (by push_cast; linarith))
      (vecNormSq3_lerayAt3_le k _) (vecNormSq3_nonneg _) (Real.rpow_nonneg (sobolevWeight3_pos k).le _)
  refine h1.trans (hle.trans (mul_le_mul_of_nonneg_left ?_ hC.le))
  have a2 := hA₂ x
  have a := hA x
  have b3 := hB₃ x
  have b := hB x
  rw [Nat.cast_ofNat] at a2 b3
  rw [Nat.cast_succ] at b
  exact add_le_add
    (mul_le_mul a2 b (sobolevNormSq3_nonneg _ _) ((sobolevNormSq3_nonneg _ _).trans a2))
    (mul_le_mul a b3 (sobolevNormSq3_nonneg _ _) ((sobolevNormSq3_nonneg _ _).trans a))

end BddFam

/-- Bounds in every `H^m` that do not depend on `N` give such bounds for all time derivatives, with friction
or without. -/
theorem galerkin3_time_deriv_bound_of_Hm {nu T : ℝ} {u₀ : Mode3}
    (hHm : ∀ m : ℕ, ∃ M : ℝ, ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
      ∀ t ∈ Icc 0 T, sobolevNormSq3 (m : ℝ) (u t) ≤ M)
    (j m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
      ∀ t ∈ Icc 0 T,
        sobolevNormSq3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => u τ k i) (Ici 0) t) ≤ M := by
  let ι : Type := {p : ℕ × (ℝ → Mode3) × ℝ // IsGalerkinSol3 p.1 nu u₀ p.2.1 ∧ p.2.2 ∈ Icc 0 T}
  have key : ∀ j : ℕ, BddFam (fun x : ι => x.1.1) (fun x : ι => timeD x.1.2.1 j x.1.2.2) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero =>
        refine ⟨fun x => timeD_supp x.2.1 0 x.2.2.1, fun m => ?_⟩
        obtain ⟨M, hM⟩ := hHm m
        refine ⟨M, fun x => ?_⟩
        have e : timeD x.1.2.1 0 x.1.2.2 = x.1.2.1 x.1.2.2 := by
          ext k i; simp [timeD]
        simp only [e]
        exact hM x.1.1 x.1.2.1 x.2.1 _ x.2.2
      | succ j =>
        have e : (fun x : ι => timeD x.1.2.1 (j + 1) x.1.2.2) = fun x : ι =>
            (nu : ℂ) • laplacianMode3 (timeD x.1.2.1 j x.1.2.2) + ∑ p ∈ Finset.range (j + 1),
              (-(j.choose p : ℂ)) • galerkinNonlin3 x.1.1 (timeD x.1.2.1 p x.1.2.2)
                (timeD x.1.2.1 (j - p) x.1.2.2) := funext fun x => timeD_succ x.2.1 j x.2.2.1
        rw [e]
        refine ((ih j (by omega)).laplacian.smul _).add (BddFam.sum _ fun p hp => ?_)
        have hp' := Finset.mem_range.1 hp
        exact ((ih p hp').nonlin (ih (j - p) (by omega))).smul _
  obtain ⟨M, hM⟩ := (key j).2 m
  exact ⟨max M 0, le_max_right _ _, fun N u hu t ht =>
    (hM ⟨(N, u, t), hu, ht⟩).trans (le_max_left _ _)⟩

/-- **M7:** Uniform-in-`N` bounds on all `H^m` norms and all time derivatives `∂ₜ^j u_N` on `[0, T]`
given the uniform `H² ∩ L²_t H³` bound from M6. -/
theorem galerkin3_local_time_deriv_bound {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T)
    {u₀ : Mode3} (hu₀ : RapidDecay3 u₀)
    (hH2 : ∃ M₂ : ℝ, ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq3 2 (u t) ≤ M₂) ∧
      (∫ t in Icc 0 T, sobolevNormSq3 3 (u t)) ≤ M₂)
    (j m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
      ∀ t ∈ Icc 0 T,
        sobolevNormSq3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => u τ k i) (Ici 0) t) ≤ M :=
  galerkin3_time_deriv_bound_of_Hm (fun m => by
    obtain ⟨M, -, hM⟩ := galerkin3_local_Hm_bound hnu hT.le hu₀ hH2 m
    exact ⟨M, fun N u hu => (hM N u hu).1⟩) j m

end LeanBoard.NS3D
