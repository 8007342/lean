import Mathlib
import LeanBoard.NS3D.GalerkinODE
import LeanBoard.NS3D.LocalH2
import LeanBoard.NS3D.LocalBootstrap

/-!
# M9: Arzelà–Ascoli + Cantor Diagonal Limit of 3D Galerkin Solutions on `[0, T]`

Proves `diagonal_limit_modes3` word-for-word from `LeanBoard/Drafts/NSNext.lean`
(`plan/ns-next.md`): from the 3D Galerkin solutions `u_N` (M5), the local-in-time uniform
`H² ∩ L²_t H³` bound on `[0, T]` (M6), and the uniform-in-`N` `H^m` bounds on all time
derivatives `∂ₜ^j u_N` (M7), extract a subsequence converging uniformly on `[0, T]` for every
frequency `k ∈ ℤ³`, component `i : Fin 3`, and derivative order `j : ℕ` to a smooth limit
trajectory `v : ℝ → Mode3` satisfying the infinite-mode 3D projected Navier–Stokes ODE.
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS3D

namespace Compactness3

/-! ## 1. Smoothness and finite-support helpers for 3D Galerkin solutions -/

private noncomputable def lerayCoeff3 (k : Freq3) (i b : Fin 3) : ℂ :=
  (if i = b then 1 else 0) - if k = 0 then 0 else (k b : ℂ) * (k i : ℂ) / (freqNormSq3 k : ℂ)

private lemma lerayAt3_eq_sum (k : Freq3) (x : Fin 3 → ℂ) (i : Fin 3) :
    lerayAt3 k x i = ∑ b : Fin 3, lerayCoeff3 k i b * x b := by
  by_cases hk : k = 0
  · fin_cases i <;> simp [lerayAt3, lerayCoeff3, hk]
  · fin_cases i <;> simp [lerayAt3, lerayCoeff3, hk, Fin.sum_univ_three] <;> ring

private noncomputable def nonlinCoeff3 (N : ℕ) (k : Freq3) (i : Fin 3)
    (q : Freq3 × Fin 3 × Fin 3) : ℂ :=
  if k ∈ freqBox3 N then
    lerayCoeff3 k i q.2.2 * (2 * Real.pi * Complex.I * ((k q.2.1 - q.1 q.2.1 : ℤ) : ℂ))
  else 0

private lemma galerkinNonlin3_eq_sum {N : ℕ} {v : Mode3} (hv : SupportedIn3 N v) (w : Mode3)
    (k : Freq3) (i : Fin 3) :
    galerkinNonlin3 N v w k i = ∑ q ∈ freqBox3 N ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3)),
      nonlinCoeff3 N k i q * (v q.1 q.2.1 * w (k - q.1) q.2.2) := by
  by_cases hk : k ∈ freqBox3 N
  · have ha : ∀ b : Fin 3, advectMode3 v w k b = (2 * Real.pi * Complex.I) * ∑ m ∈ freqBox3 N,
        ((v m 0 * ((k 0 - m 0 : ℤ) : ℂ) + v m 1 * ((k 1 - m 1 : ℤ) : ℂ) +
          v m 2 * ((k 2 - m 2 : ℤ) : ℂ)) * w (k - m) b) := by
      intro b
      unfold advectMode3
      rw [tsum_eq_sum fun m hm => by simp [hv m hm]]
    simp only [galerkinNonlin3, truncBox3, hk, ↓reduceIte, lerayMode3, lerayAt3_eq_sum, ha,
      nonlinCoeff3, Finset.sum_product, Fintype.sum_prod_type, Fin.sum_univ_three, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  · simp [galerkinNonlin3, truncBox3, nonlinCoeff3, hk]

private lemma sol3_hasDeriv {N : ℕ} {nu : ℝ} {u₀ : Mode3} {u : ℝ → Mode3}
    (h : IsGalerkinSol3 N nu u₀ u) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (k : Freq3) (i : Fin 3) :
    HasDerivWithinAt (fun τ => u τ k i)
      ((nu : ℂ) * laplacianMode3 (u t) k i - galerkinNonlin3 N (u t) (u t) k i) (Ici 0) t := by
  by_cases hk : k ∈ freqBox3 N
  · exact h.2.2 t ht k hk i
  · have e : ∀ τ ∈ Ici (0 : ℝ), u τ k i = 0 := fun τ hτ => by rw [(h.1 τ hτ).1 k hk]; rfl
    have hlap : laplacianMode3 (u t) k i = 0 := by simp [laplacianMode3, e t ht]
    have hnl : galerkinNonlin3 N (u t) (u t) k i = 0 := by simp [galerkinNonlin3, truncBox3, hk]
    rw [hlap, hnl, mul_zero, sub_zero]
    exact (hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℂ)).congr e (e t ht)

private lemma sol3_contDiffOn_nat {N : ℕ} {nu : ℝ} {u₀ : Mode3} {u : ℝ → Mode3}
    (h : IsGalerkinSol3 N nu u₀ u) (n : ℕ) :
    ∀ k i, ContDiffOn ℝ n (fun τ => u τ k i) (Ici 0) := by
  induction n with
  | zero =>
    intro k i
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun t ht => (sol3_hasDeriv h ht k i).continuousWithinAt
  | succ n ih =>
    intro k i
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht => (sol3_hasDeriv h ht k i).differentiableWithinAt, by simp, ?_⟩
    have heq : EqOn (derivWithin (fun τ => u τ k i) (Ici 0))
        (fun t => (nu : ℂ) * (-(2 * Real.pi) ^ 2 * freqNormSq3 k : ℂ) * u t k i -
          ∑ q ∈ freqBox3 N ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3)),
            nonlinCoeff3 N k i q * (u t q.1 q.2.1 * u t (k - q.1) q.2.2)) (Ici 0) := by
      intro t ht
      rw [(sol3_hasDeriv h ht k i).derivWithin (uniqueDiffOn_Ici 0 t ht),
        galerkinNonlin3_eq_sum (h.1 t ht).1]
      simp only [laplacianMode3]; ring
    refine ((contDiffOn_const.mul (ih k i)).sub (ContDiffOn.sum fun q _ =>
      contDiffOn_const.mul ((ih q.1 q.2.1).mul (ih (k - q.1) q.2.2)))).congr heq

private lemma sol3_iteratedDerivWithin_supp {N : ℕ} {nu : ℝ} {u₀ : Mode3} {u : ℝ → Mode3}
    (h : IsGalerkinSol3 N nu u₀ u) (j : ℕ) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    SupportedIn3 N (fun k i => iteratedDerivWithin j (fun τ => u τ k i) (Ici 0) t) := by
  intro k hk
  funext i
  have hzero : EqOn (fun τ => u τ k i) (fun _ => (0 : ℂ)) (Ici 0) := fun τ hτ => by
    dsimp only; rw [(h.1 τ hτ).1 k hk]; rfl
  dsimp only
  rw [iteratedDerivWithin_congr hzero ht]
  cases j with
  | zero => simp
  | succ j => simp

private lemma sol3_iteratedDerivWithin_hasDeriv {N : ℕ} {nu : ℝ} {u₀ : Mode3} {u : ℝ → Mode3}
    (h : IsGalerkinSol3 N nu u₀ u) (j : ℕ) (k : Freq3) (i : Fin 3) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun τ => iteratedDerivWithin j (fun s => u s k i) (Ici 0) τ)
      (iteratedDerivWithin (j + 1) (fun s => u s k i) (Ici 0) t) (Ici 0) t := by
  have hcd : ContDiffOn ℝ ((j + 1 : ℕ) : ℕ∞) (fun s => u s k i) (Ici 0) :=
    sol3_contDiffOn_nat h (j + 1) k i
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin j (fun s => u s k i) (Ici 0)) (Ici 0) :=
    ((contDiffOn_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Ici 0)).mp hcd).2 j
      (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self j))
  rw [iteratedDerivWithin_succ]
  exact (hdiff t ht).hasDerivWithinAt

private lemma sol3_iteratedDerivWithin_continuousOn {N : ℕ} {nu : ℝ} {u₀ : Mode3} {u : ℝ → Mode3}
    (h : IsGalerkinSol3 N nu u₀ u) (j : ℕ) (k : Freq3) (i : Fin 3) :
    ContinuousOn (fun τ => iteratedDerivWithin j (fun s => u s k i) (Ici 0) τ) (Ici 0) :=
  fun _t ht => (sol3_iteratedDerivWithin_hasDeriv h j k i ht).continuousWithinAt

/-! ## 2. Cantor diagonal extraction for a countable family of bounded sequences in `ℂ` -/

private lemma exists_subseq_tendsto_complex {x : ℕ → ℂ} {R : ℝ} (hR : ∀ n, ‖x n‖ ≤ R) :
    ∃ (ψ : ℕ → ℕ) (c : ℂ), StrictMono ψ ∧ Tendsto (x ∘ ψ) atTop (𝓝 c) := by
  have hmem : ∀ n, x n ∈ Metric.closedBall (0 : ℂ) R := fun n => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR n
  obtain ⟨c, _, ψ, hψ_mono, hψ_tend⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hmem
  exact ⟨ψ, c, hψ_mono, hψ_tend⟩

private lemma cantor_diagonal_complex (x : ℕ → ℕ → ℂ) (R : ℕ → ℝ) (hbnd : ∀ r n, ‖x r n‖ ≤ R r) :
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℂ), StrictMono φ ∧ ∀ r, Tendsto (fun n => x r (φ n)) atTop (𝓝 (L r)) := by
  have hstep : ∀ (r : ℕ) (s : ℕ → ℕ),
      ∃ (ψ : ℕ → ℕ) (c : ℂ), StrictMono ψ ∧ Tendsto (fun n => x r (s (ψ n))) atTop (𝓝 c) :=
    fun r s => exists_subseq_tendsto_complex (fun n => hbnd r (s n))
  choose stepFn limFn hstep_mono hstep_tend using hstep
  let seq : ℕ → (ℕ → ℕ) := Nat.rec id (fun r prev => prev ∘ stepFn r prev)
  have hseq_succ : ∀ r n, seq (r + 1) n = seq r (stepFn r (seq r) n) := fun _ _ => rfl
  have hseq_mono : ∀ r, StrictMono (seq r) := by
    intro r
    induction r with
    | zero => exact strictMono_id
    | succ r ih => exact ih.comp (hstep_mono r (seq r))
  have hseq_embed : ∀ a b, a ≤ b → ∀ k, ∃ m ≥ k, seq b k = seq a m := by
    intro a b hab
    induction b with
    | zero =>
      have ha : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha; intro k; exact ⟨k, le_rfl, rfl⟩
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · intro k; exact ⟨k, le_rfl, rfl⟩
      · intro k
        have hk : k ≤ stepFn b (seq b) k := (hstep_mono b (seq b)).id_le k
        obtain ⟨m, hm, heq⟩ := ih (Nat.lt_succ_iff.mp hlt) (stepFn b (seq b) k)
        exact ⟨m, hk.trans hm, by rw [hseq_succ, heq]⟩
  let φ : ℕ → ℕ := fun n => seq n n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    change seq n n < seq (n + 1) (n + 1)
    rw [hseq_succ]
    have h1 : n < stepFn n (seq n) (n + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self n) ((hstep_mono n (seq n)).id_le (n + 1))
    exact hseq_mono n h1
  refine ⟨φ, fun r => limFn r (seq r), hφ_mono, fun r => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hstep_tend r (seq r)) ε hε
  refine ⟨max (r + 1) N₀, fun n hn => ?_⟩
  have hr : r + 1 ≤ n := (le_max_left _ _).trans hn
  have hN : N₀ ≤ n := (le_max_right _ _).trans hn
  obtain ⟨m, hm, heq⟩ := hseq_embed (r + 1) n hr n
  have hφ_eq : φ n = seq r (stepFn r (seq r) m) := by
    change seq n n = _
    rw [heq, hseq_succ]
  rw [hφ_eq]
  exact hN₀ m (hN.trans hm)

/-! ## 3. Uniform Lipschitz extension from `ℚ ∩ [0, T]` to `[0, T]` and limit FTC on `[0, T]` -/

private lemma cauchySeq_of_lipschitz_rat {f : ℕ → ℝ → ℂ} {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (hlip : ∀ n, ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ‖f n s - f n t‖ ≤ L * |s - t|)
    (hrat : ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) T → ∃ c : ℂ, Tendsto (fun n => f n (q : ℝ)) atTop (𝓝 c))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    CauchySeq fun n => f n t := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hδ : 0 < ε / (3 * (L + 1)) := by positivity
  let a : ℝ := max 0 (t - ε / (3 * (L + 1)))
  let b : ℝ := min T (t + ε / (3 * (L + 1)))
  have hab : a < b := by
    dsimp only [a, b]
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨hT, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
  have hq_mem : (q : ℝ) ∈ Icc (0 : ℝ) T :=
    ⟨(le_max_left _ _).trans hqa.le, hqb.le.trans (min_le_left _ _)⟩
  have hq_dist : |(q : ℝ) - t| < ε / (3 * (L + 1)) := by
    rw [abs_lt]
    have h1 : t - ε / (3 * (L + 1)) < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hqa
    have h2 : (q : ℝ) < t + ε / (3 * (L + 1)) := lt_of_lt_of_le hqb (min_le_right _ _)
    constructor <;> linarith
  obtain ⟨c, hc⟩ := hrat q hq_mem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq (ε / 3) (by linarith)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖f m t - f m (q : ℝ)‖ ≤ L * |t - (q : ℝ)| := hlip m t ht (q : ℝ) hq_mem
  have h2 : ‖f n (q : ℝ) - f n t‖ ≤ L * |(q : ℝ) - t| := hlip n (q : ℝ) hq_mem t ht
  have h3 : ‖f m (q : ℝ) - f n (q : ℝ)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN m hm n hn
  have hLdist : L * |(q : ℝ) - t| ≤ ε / 3 := by
    have hL1 : L / (L + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc L * |(q : ℝ) - t|
        ≤ L * (ε / (3 * (L + 1))) := mul_le_mul_of_nonneg_left hq_dist.le hL
      _ = (ε / 3) * (L / (L + 1)) := by field_simp
      _ ≤ (ε / 3) * 1 := mul_le_mul_of_nonneg_left hL1 (by linarith)
      _ = ε / 3 := mul_one _
  have hsym : |t - (q : ℝ)| = |(q : ℝ) - t| := abs_sub_comm t (q : ℝ)
  have htri : ‖f m t - f n t‖ ≤
      ‖f m t - f m (q : ℝ)‖ + ‖f m (q : ℝ) - f n (q : ℝ)‖ + ‖f n (q : ℝ) - f n t‖ := by
    calc ‖f m t - f n t‖
        = ‖(f m t - f m (q : ℝ)) + (f m (q : ℝ) - f n (q : ℝ)) + (f n (q : ℝ) - f n t)‖ := by
            congr 1; ring
      _ ≤ ‖(f m t - f m (q : ℝ)) + (f m (q : ℝ) - f n (q : ℝ))‖ + ‖f n (q : ℝ) - f n t‖ :=
            norm_add_le _ _
      _ ≤ ‖f m t - f m (q : ℝ)‖ + ‖f m (q : ℝ) - f n (q : ℝ)‖ + ‖f n (q : ℝ) - f n t‖ :=
            add_le_add (norm_add_le _ _) le_rfl
  linarith [hsym ▸ h1]

/-- If `g τ - g 0 = ∫ s in 0..τ, g' s` for all `τ ∈ [0, T]` and `g'` is continuous on `[0, T]`,
then `HasDerivWithinAt g (g' t) (Icc 0 T) t` for all `t ∈ [0, T]`. -/
private lemma hasDerivWithinAt_of_eq_integral_Icc {T : ℝ} {g g' : ℝ → ℂ}
    (hg'_cont : ContinuousOn g' (Icc 0 T))
    (heq : ∀ τ ∈ Icc (0 : ℝ) T, g τ - g 0 = ∫ s in (0 : ℝ)..τ, g' s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt g (g' t) (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hg'_cont t ht) c hc
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδpos), self_mem_nhdsWithin] with τ hdist hτ
  rw [Metric.mem_ball] at hdist
  have huIcc_sub : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T → uIcc a b ⊆ Icc (0 : ℝ) T := by
    intro a b ha hb x hx
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hx; exact ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
    · rw [uIcc_of_ge h] at hx; exact ⟨hb.1.trans hx.1, hx.2.trans ha.2⟩
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hi1 : IntervalIntegrable g' volume 0 t := (hg'_cont.mono (huIcc_sub h0T ht)).intervalIntegrable
  have hi2 : IntervalIntegrable g' volume t τ := (hg'_cont.mono (huIcc_sub ht hτ)).intervalIntegrable
  have hsub : g τ - g t = ∫ s in t..τ, g' s := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have h1 := heq t ht
    have h2 := heq τ hτ
    linear_combination h2 - h1 - hadd
  have hconst : (τ - t) • g' t = ∫ _ in t..τ, g' t := by
    rw [intervalIntegral.integral_const]
  have hdiff : g τ - g t - (τ - t) • g' t = ∫ s in t..τ, (g' s - g' t) := by
    rw [hsub, hconst, intervalIntegral.integral_sub hi2 intervalIntegrable_const]
  rw [hdiff]
  have hbound : ∀ s ∈ uIoc t τ, ‖g' s - g' t‖ ≤ c := by
    intro s hs
    have hs_mem : s ∈ Icc (0 : ℝ) T := huIcc_sub ht hτ (uIoc_subset_uIcc hs)
    have hs_dist : dist s t < δ := by
      rw [Real.dist_eq] at hdist ⊢
      rcases le_total t τ with h | h
      · rw [uIoc_of_le h] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
        rw [abs_of_nonneg (sub_nonneg.mpr h)] at hdist
        linarith [hs.2]
      · rw [uIoc_of_ge h] at hs
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
        rw [abs_of_nonpos (sub_nonpos.mpr h)] at hdist
        linarith [hs.1]
    exact le_of_lt (by simpa [dist_eq_norm] using hδ hs_mem hs_dist)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa [Real.norm_eq_abs, mul_comm] using hnorm

/-! ## 4. Single-mode Sobolev bounds and finite-sum convergence -/

private lemma mode3_norm_sq_le_of_sobolev {N : ℕ} {w : Mode3} (hw : SupportedIn3 N w)
    {m : ℕ} {M : ℝ} (hM : sobolevNormSq3 (m : ℝ) w ≤ M) (k : Freq3) (i : Fin 3) :
    sobolevWeight3 k ^ (m : ℝ) * ‖w k i‖ ^ 2 ≤ M := by
  have hmem : MemH3 (m : ℝ) w := memH3_of_supportedIn3 hw (m : ℝ)
  have hle_tsum : sobolevWeight3 k ^ (m : ℝ) * vecNormSq3 (w k) ≤ sobolevNormSq3 (m : ℝ) w :=
    hmem.le_tsum k fun k' _ => sobolev_term3_nonneg (m : ℝ) w k'
  have hcomp : ‖w k i‖ ^ 2 ≤ vecNormSq3 (w k) := by
    unfold vecNormSq3
    fin_cases i
    · change ‖w k 0‖ ^ 2 ≤ _; linarith [sq_nonneg ‖w k 1‖, sq_nonneg ‖w k 2‖]
    · change ‖w k 1‖ ^ 2 ≤ _; linarith [sq_nonneg ‖w k 0‖, sq_nonneg ‖w k 2‖]
    · change ‖w k 2‖ ^ 2 ≤ _; linarith [sq_nonneg ‖w k 0‖, sq_nonneg ‖w k 1‖]
  have h1 : sobolevWeight3 k ^ (m : ℝ) * ‖w k i‖ ^ 2 ≤ sobolevWeight3 k ^ (m : ℝ) * vecNormSq3 (w k) :=
    mul_le_mul_of_nonneg_left hcomp (Real.rpow_nonneg (sobolevWeight3_pos k).le _)
  exact h1.trans (hle_tsum.trans hM)

private lemma mode3_norm_le_sqrt {N : ℕ} {w : Mode3} (hw : SupportedIn3 N w)
    {M : ℝ} (hM : sobolevNormSq3 (0 : ℝ) w ≤ M) (k : Freq3) (i : Fin 3) :
    ‖w k i‖ ≤ Real.sqrt M := by
  have h1 := mode3_norm_sq_le_of_sobolev hw (m := 0) (by simpa using hM) k i
  simp only [Nat.cast_zero, Real.rpow_zero, one_mul] at h1
  exact Real.le_sqrt_of_sq_le h1

private lemma mode3_weight_mul_norm_le_sqrt {N : ℕ} {w : Mode3} (hw : SupportedIn3 N w)
    {p : ℕ} {M : ℝ} (hM : sobolevNormSq3 ((2 * p : ℕ) : ℝ) w ≤ M) (k : Freq3) (i : Fin 3) :
    sobolevWeight3 k ^ p * ‖w k i‖ ≤ Real.sqrt M := by
  have h1 := mode3_norm_sq_le_of_sobolev hw (m := 2 * p) hM k i
  have hsq : (sobolevWeight3 k ^ p * ‖w k i‖) ^ 2 ≤ M := by
    rw [mul_pow, ← pow_mul]
    have hmul : p * 2 = 2 * p := by ring
    rw [hmul, ← Real.rpow_natCast]
    exact h1
  exact Real.le_sqrt_of_sq_le hsq

private lemma tendsto_finset_sum' {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] [DecidableEq ι] {l : Filter α} {f : ι → α → M} {a : ι → M}
    (s : Finset ι) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end Compactness3

open Compactness3

/-- M9 with friction or without, on an interval `[0, T]` on which the Galerkin solutions have bounds in every `H^m`
that do not depend on `N`. -/
theorem diagonal_limit_modes3_of_Hm {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) {u₀ : Mode3}
    (hu₀ : RapidDecay3 u₀) (hu₀R : IsRealMode3 u₀) (hu₀D : IsDivFreeMode3 u₀)
    (hHm : ∀ m : ℕ, ∃ M : ℝ, ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
      ∀ t ∈ Icc 0 T, sobolevNormSq3 (m : ℝ) (u t) ≤ M) :
    ∃ v : ℝ → Mode3,
      (∀ t ∈ Icc 0 T, RapidDecay3 (v t) ∧ IsRealMode3 (v t) ∧ IsDivFreeMode3 (v t)) ∧
      v 0 = u₀ ∧
      (∀ k i, ContDiffOn ℝ ∞ (fun τ => v τ k i) (Icc 0 T)) ∧
      (∀ j m : ℕ, ∃ M : ℝ, ∀ t ∈ Icc 0 T,
        MemH3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Icc 0 T) t) ∧
        sobolevNormSq3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Icc 0 T) t) ≤ M) ∧
      ∀ t ∈ Icc 0 T, ∀ k : Freq3, ∀ i : Fin 3,
        HasDerivWithinAt (fun τ => v τ k i)
          ((nu : ℂ) * laplacianMode3 (v t) k i - lerayMode3 (advectMode3 (v t) (v t)) k i)
          (Icc 0 T) t := by
  -- Step 1: Global 3D Galerkin solutions `u N` (M5), with the given
  -- `H² ∩ L²_t H³` bound, and uniform `H^m` bounds for every time derivative `∂ₜ^j` on `[0, T]` (M7)
  have hex : ∀ N : ℕ, ∃ u : ℝ → Mode3, IsGalerkinSol3 N nu u₀ u :=
    fun N => galerkin3_global_ode_nonneg N hnu hu₀R hu₀D
  choose u hsol using hex
  have hbnd : ∀ j m : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
      sobolevNormSq3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => u N τ k i) (Ici 0) t) ≤ M := by
    intro j m
    obtain ⟨M, hM0, hM⟩ := galerkin3_time_deriv_bound_of_Hm hHm j m
    exact ⟨M, hM0, fun N t ht => hM N (u N) (hsol N) t ht⟩
  let D : ℕ → ℕ → Freq3 → Fin 3 → ℝ → ℂ :=
    fun N j k i t => iteratedDerivWithin j (fun τ => u N τ k i) (Ici 0) t
  -- Step 2: Uniform Lipschitz bound on `[0, T]` for `D N j k i`
  have hlip : ∀ j : ℕ, ∃ L : ℝ, 0 ≤ L ∧
      ∀ N k i, ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
        ‖D N j k i s - D N j k i t‖ ≤ L * |s - t| := by
    intro j
    obtain ⟨M, _, hM⟩ := hbnd (j + 1) 0
    refine ⟨Real.sqrt M, Real.sqrt_nonneg M, fun N k i s hs t ht => ?_⟩
    have hderiv : ∀ τ ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt (fun r => D N j k i r) (D N (j + 1) k i τ) (Icc 0 T) τ :=
      fun τ hτ => (sol3_iteratedDerivWithin_hasDeriv (hsol N) j k i hτ.1).mono (fun r hr => hr.1)
    have hderiv_bnd : ∀ τ ∈ Icc (0 : ℝ) T, ‖D N (j + 1) k i τ‖ ≤ Real.sqrt M := fun τ hτ =>
      mode3_norm_le_sqrt (sol3_iteratedDerivWithin_supp (hsol N) (j + 1) hτ.1)
        (by simpa [D] using hM N τ hτ) k i
    have hmvt := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hderiv_bnd ht hs
    simpa [Real.norm_eq_abs] using hmvt
  -- Step 3: Cantor diagonal extraction over countable `Freq3 × Fin 3 × ℕ × (ℚ ∩ [0, T])`
  let DiagIdx3 := Freq3 × Fin 3 × ℕ × {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) T}
  have : Nonempty DiagIdx3 := ⟨(0, 0, 0, ⟨0, by simp [hT.le]⟩)⟩
  have hsurj := exists_surjective_nat DiagIdx3
  let idxOf : ℕ → DiagIdx3 := hsurj.choose
  have henum_surj : Function.Surjective idxOf := hsurj.choose_spec
  have hidx_bound : ∀ r : ℕ, ∃ R : ℝ, ∀ N : ℕ,
      ‖D N (idxOf r).2.2.1 (idxOf r).1 (idxOf r).2.1 ((idxOf r).2.2.2.1 : ℝ)‖ ≤ R := by
    intro r
    let a := idxOf r
    obtain ⟨M, _, hM⟩ := hbnd a.2.2.1 0
    refine ⟨Real.sqrt M, fun N => ?_⟩
    exact mode3_norm_le_sqrt (sol3_iteratedDerivWithin_supp (hsol N) a.2.2.1 a.2.2.2.2.1)
      (by simpa [D] using hM N (a.2.2.2.1 : ℝ) a.2.2.2.2) a.1 a.2.1
  choose R hR using hidx_bound
  obtain ⟨φ, Lrat, hφ_mono, hφ_tend⟩ := cantor_diagonal_complex
    (fun r N => D N (idxOf r).2.2.1 (idxOf r).1 (idxOf r).2.1 ((idxOf r).2.2.2.1 : ℝ)) R hR
  -- Step 4: Convergence at every real `t ∈ [0, T]` for every `(j, k, i)`
  have hconv_all : ∀ j k i, ∀ t ∈ Icc (0 : ℝ) T,
      ∃ c : ℂ, Tendsto (fun n => D (φ n) j k i t) atTop (𝓝 c) := by
    intro j k i t ht
    obtain ⟨L, hL0, hL⟩ := hlip j
    have hrat_conv : ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) T →
        ∃ c : ℂ, Tendsto (fun n => D (φ n) j k i (q : ℝ)) atTop (𝓝 c) := by
      intro q hq
      obtain ⟨r, hr⟩ := henum_surj (k, i, j, ⟨q, hq⟩)
      refine ⟨Lrat r, ?_⟩
      simpa [hr] using hφ_tend r
    have hcauchy := cauchySeq_of_lipschitz_rat hT hL0
      (fun n s hs s' hs' => hL (φ n) k i s hs s' hs') hrat_conv ht
    exact cauchySeq_tendsto_of_complete hcauchy
  let g : ℕ → Freq3 → Fin 3 → ℝ → ℂ := fun j k i t =>
    if ht : t ∈ Icc (0 : ℝ) T then (hconv_all j k i t ht).choose else 0
  have hg_tend : ∀ j k i, ∀ t ∈ Icc (0 : ℝ) T,
      Tendsto (fun n => D (φ n) j k i t) atTop (𝓝 (g j k i t)) := by
    intro j k i t ht
    simp only [g, ht, ↓reduceDIte]
    exact (hconv_all j k i t ht).choose_spec
  -- Step 5: `g j k i` is Lipschitz (hence continuous) on `Icc 0 T`
  have hg_cont : ∀ j k i, ContinuousOn (g j k i) (Icc 0 T) := by
    intro j k i t ht
    obtain ⟨L, hL0, hL⟩ := hlip j
    have hglip : ∀ s ∈ Icc (0 : ℝ) T, ∀ s' ∈ Icc (0 : ℝ) T,
        ‖g j k i s - g j k i s'‖ ≤ L * |s - s'| := by
      intro s hs s' hs'
      have htend : Tendsto (fun n => ‖D (φ n) j k i s - D (φ n) j k i s'‖) atTop
          (𝓝 ‖g j k i s - g j k i s'‖) :=
        ((hg_tend j k i s hs).sub (hg_tend j k i s' hs')).norm
      exact le_of_tendsto htend (Eventually.of_forall fun n => hL (φ n) k i s hs s' hs')
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun s hs hdist => ?_⟩
    rw [dist_eq_norm]
    have h2 : |s - t| < ε / (L + 1) := by simpa [Real.dist_eq] using hdist
    calc ‖g j k i s - g j k i t‖
        ≤ L * |s - t| := hglip s hs t ht
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left h2.le hL0
      _ < ε := by
          have hpos : 0 < L + 1 := by linarith
          rw [mul_div_assoc', div_lt_iff₀ hpos]
          nlinarith
  -- Step 6: Limit FTC on `[0, T]` → `HasDerivWithinAt (g j k i) (g (j+1) k i t) (Icc 0 T) t`
  have hg_hasDeriv : ∀ j k i, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (g j k i) (g (j + 1) k i t) (Icc 0 T) t := by
    intro j k i t ht
    refine hasDerivWithinAt_of_eq_integral_Icc (hg_cont (j + 1) k i) (fun τ hτ => ?_) ht
    obtain ⟨M, _, hM⟩ := hbnd (j + 1) 0
    have hint_n : ∀ n, D (φ n) j k i τ - D (φ n) j k i 0 =
        ∫ s in (0 : ℝ)..τ, D (φ n) (j + 1) k i s := by
      intro n
      have hcont_j : ContinuousOn (D (φ n) j k i) (Icc 0 τ) :=
        (sol3_iteratedDerivWithin_continuousOn (hsol (φ n)) j k i).mono (fun s hs => hs.1)
      have hcont_j1 : ContinuousOn (D (φ n) (j + 1) k i) (Icc 0 τ) :=
        (sol3_iteratedDerivWithin_continuousOn (hsol (φ n)) (j + 1) k i).mono (fun s hs => hs.1)
      have hderiv_right : ∀ s ∈ Ioo (0 : ℝ) τ,
          HasDerivWithinAt (D (φ n) j k i) (D (φ n) (j + 1) k i s) (Ioi s) s :=
        fun s hs => (sol3_iteratedDerivWithin_hasDeriv (hsol (φ n)) j k i hs.1.le).mono
          (fun r hr => le_of_lt (hs.1.trans hr))
      exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ.1 hcont_j hderiv_right
        (by rw [← uIcc_of_le hτ.1] at hcont_j1; exact hcont_j1.intervalIntegrable)).symm
    have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
    have htend_lhs : Tendsto (fun n => D (φ n) j k i τ - D (φ n) j k i 0) atTop
        (𝓝 (g j k i τ - g j k i 0)) :=
      (hg_tend j k i τ hτ).sub (hg_tend j k i 0 h0T)
    have htend_rhs : Tendsto (fun n => ∫ s in (0 : ℝ)..τ, D (φ n) (j + 1) k i s) atTop
        (𝓝 (∫ s in (0 : ℝ)..τ, g (j + 1) k i s)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => Real.sqrt M)
        (Eventually.of_forall fun n =>
          ((sol3_iteratedDerivWithin_continuousOn (hsol (φ n)) (j + 1) k i).mono
            (fun s hs => by rw [uIoc_of_le hτ.1] at hs; exact hs.1.le)).aestronglyMeasurable
            measurableSet_uIoc)
        (Eventually.of_forall fun n => Eventually.of_forall fun s hs => by
          rw [uIoc_of_le hτ.1] at hs
          exact mode3_norm_le_sqrt (sol3_iteratedDerivWithin_supp (hsol (φ n)) (j + 1) hs.1.le)
            (by simpa [D] using hM (φ n) s ⟨hs.1.le, hs.2.trans hτ.2⟩) k i)
        intervalIntegrable_const
        (Eventually.of_forall fun s hs => by
          rw [uIoc_of_le hτ.1] at hs
          exact hg_tend (j + 1) k i s ⟨hs.1.le, hs.2.trans hτ.2⟩)
    have htend_rhs' : Tendsto (fun n => D (φ n) j k i τ - D (φ n) j k i 0) atTop
        (𝓝 (∫ s in (0 : ℝ)..τ, g (j + 1) k i s)) := by
      simpa only [← hint_n] using htend_rhs
    exact tendsto_nhds_unique htend_lhs htend_rhs'
  let v : ℝ → Mode3 := fun t k i => g 0 k i t
  have hv_iter : ∀ j k i, ∀ t ∈ Icc (0 : ℝ) T,
      iteratedDerivWithin j (fun τ => v τ k i) (Icc 0 T) t = g j k i t := by
    intro j k i
    induction j with
    | zero => intro t _; simp [v]
    | succ j ih =>
      intro t ht
      rw [iteratedDerivWithin_succ]
      have hcongr : EqOn (iteratedDerivWithin j (fun τ => v τ k i) (Icc 0 T)) (g j k i) (Icc 0 T) :=
        fun s hs => ih s hs
      rw [derivWithin_congr hcongr (ih t ht)]
      exact (hg_hasDeriv j k i t ht).derivWithin (uniqueDiffOn_Icc hT t ht)
  -- Step 7: Smoothness `ContDiffOn ℝ ∞ (v · k i) (Icc 0 T)`
  have hv_smooth : ∀ k i, ContDiffOn ℝ ∞ (fun τ => v τ k i) (Icc 0 T) := by
    intro k i
    rw [contDiffOn_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Icc hT)]
    refine ⟨fun j _ => ?_, fun j _ => ?_⟩
    · exact (hg_cont j k i).congr fun t ht => hv_iter j k i t ht
    · exact DifferentiableOn.congr (fun t ht => (hg_hasDeriv j k i t ht).differentiableWithinAt)
        (fun t ht => hv_iter j k i t ht)
  -- Step 8: Uniform `MemH3 m` and `sobolevNormSq3 m ≤ M` on `[0, T]` for every `j, m`
  have hv_bounds : ∀ j m : ℕ, ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
      MemH3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Icc 0 T) t) ∧
      sobolevNormSq3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Icc 0 T) t) ≤ M := by
    intro j m
    obtain ⟨M, _, hM⟩ := hbnd j m
    refine ⟨M, fun t ht => ?_⟩
    have hfin : ∀ F : Finset Freq3,
        ∑ k ∈ F, sobolevWeight3 k ^ (m : ℝ) *
          vecNormSq3 (fun i => iteratedDerivWithin j (fun τ => v τ k i) (Icc 0 T) t) ≤ M := by
      intro F
      have htend : Tendsto (fun n => ∑ k ∈ F, sobolevWeight3 k ^ (m : ℝ) *
          vecNormSq3 (fun i => D (φ n) j k i t)) atTop
          (𝓝 (∑ k ∈ F, sobolevWeight3 k ^ (m : ℝ) *
            vecNormSq3 (fun i => iteratedDerivWithin j (fun τ => v τ k i) (Icc 0 T) t))) := by
        refine tendsto_finset_sum' F fun k _ => ?_
        simp only [vecNormSq3]
        rw [hv_iter j k 0 t ht, hv_iter j k 1 t ht, hv_iter j k 2 t ht]
        have h0 := ((hg_tend j k 0 t ht).norm).pow 2
        have h1 := ((hg_tend j k 1 t ht).norm).pow 2
        have h2 := ((hg_tend j k 2 t ht).norm).pow 2
        exact ((h0.add h1).add h2).const_mul (sobolevWeight3 k ^ (m : ℝ))
      refine le_of_tendsto htend (Eventually.of_forall fun n => ?_)
      have hmem_n : MemH3 (m : ℝ) (fun k i => D (φ n) j k i t) :=
        memH3_of_supportedIn3 (sol3_iteratedDerivWithin_supp (hsol (φ n)) j ht.1) (m : ℝ)
      have hsum_le := hmem_n.sum_le_tsum F fun k _ =>
        sobolev_term3_nonneg (m : ℝ) (fun k i => D (φ n) j k i t) k
      exact hsum_le.trans (hM (φ n) t ht)
    have hnn : ∀ k : Freq3, 0 ≤ sobolevWeight3 k ^ (m : ℝ) *
        vecNormSq3 (fun i => iteratedDerivWithin j (fun τ => v τ k i) (Icc 0 T) t) := fun k =>
      mul_nonneg (Real.rpow_nonneg (sobolevWeight3_pos k).le _) (vecNormSq3_nonneg _)
    have hmem : MemH3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Icc 0 T) t) :=
      summable_of_sum_le hnn hfin
    exact ⟨hmem, Real.tsum_le_of_sum_le hnn hfin⟩
  -- Step 9: Assemble all conjuncts
  refine ⟨v, ?_, ?_, hv_smooth, hv_bounds, ?_⟩
  · -- RapidDecay3, IsRealMode3, IsDivFreeMode3 for `v t` (`t ∈ Icc 0 T`)
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · intro m
      obtain ⟨M, hM⟩ := hv_bounds 0 m
      simpa [v] using (hM t ht).1
    · intro k i
      have h1 : Tendsto (fun n => u (φ n) t (-k) i) atTop (𝓝 (v t (-k) i)) := by
        simpa [D, v] using hg_tend 0 (-k) i t ht
      have h2 : Tendsto (fun n => star (u (φ n) t k i)) atTop (𝓝 (star (v t k i))) := by
        have ht0 : Tendsto (fun n => u (φ n) t k i) atTop (𝓝 (v t k i)) := by
          simpa [D, v] using hg_tend 0 k i t ht
        exact Complex.continuous_conj.continuousAt.tendsto.comp ht0
      have heq : (fun n => u (φ n) t (-k) i) = fun n => star (u (φ n) t k i) :=
        funext fun n => (hsol (φ n)).1 t ht.1 |>.2.1 k i
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    · intro k
      have h0 : Tendsto (fun n => u (φ n) t k 0) atTop (𝓝 (v t k 0)) := by
        simpa [D, v] using hg_tend 0 k 0 t ht
      have h1 : Tendsto (fun n => u (φ n) t k 1) atTop (𝓝 (v t k 1)) := by
        simpa [D, v] using hg_tend 0 k 1 t ht
      have h2 : Tendsto (fun n => u (φ n) t k 2) atTop (𝓝 (v t k 2)) := by
        simpa [D, v] using hg_tend 0 k 2 t ht
      have hcomb : Tendsto (fun n => (k 0 : ℂ) * u (φ n) t k 0 + (k 1 : ℂ) * u (φ n) t k 1 +
          (k 2 : ℂ) * u (φ n) t k 2) atTop
          (𝓝 ((k 0 : ℂ) * v t k 0 + (k 1 : ℂ) * v t k 1 + (k 2 : ℂ) * v t k 2)) :=
        ((h0.const_mul _).add (h1.const_mul _)).add (h2.const_mul _)
      have hzero : (fun n => (k 0 : ℂ) * u (φ n) t k 0 + (k 1 : ℂ) * u (φ n) t k 1 +
          (k 2 : ℂ) * u (φ n) t k 2) = fun _ => 0 :=
        funext fun n => (hsol (φ n)).1 t ht.1 |>.2.2 k
      rw [hzero] at hcomb
      exact tendsto_nhds_unique hcomb tendsto_const_nhds
  · -- Initial condition `v 0 = u₀`
    funext k i
    have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
    have htend : Tendsto (fun n => u (φ n) 0 k i) atTop (𝓝 (v 0 k i)) := by
      simpa [D, v] using hg_tend 0 k i 0 h0T
    let K : ℕ := max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs)
    have hev : ∀ᶠ n in atTop, u (φ n) 0 k i = u₀ k i := by
      refine eventually_atTop.mpr ⟨K, fun n hn => ?_⟩
      have hK : K ≤ φ n := hn.trans (hφ_mono.id_le n)
      have hk_in : k ∈ freqBox3 (φ n) := by
        simp only [freqBox3, Fintype.mem_piFinset, Finset.mem_Icc]
        intro j
        have hj : (k j).natAbs ≤ φ n := by
          fin_cases j
          · exact (le_max_left _ _).trans hK
          · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hK
          · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hK
        constructor <;> omega
      rw [(hsol (φ n)).2.1]
      simp [truncBox3, hk_in]
    have htend2 : Tendsto (fun n => u (φ n) 0 k i) atTop (𝓝 (u₀ k i)) :=
      tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    exact tendsto_nhds_unique htend htend2
  · -- Infinite-mode 3D projected Navier–Stokes ODE for every `t ∈ [0, T], k, i`
    intro t ht k i
    refine (hg_hasDeriv 0 k i t ht).congr_deriv ?_
    have hadv_tend : ∀ b : Fin 3,
        Tendsto (fun n => advectMode3 (u (φ n) t) (u (φ n) t) k b) atTop
          (𝓝 (advectMode3 (v t) (v t) k b)) := by
      intro b
      obtain ⟨M0, _, hM0⟩ := hbnd 0 0
      obtain ⟨M6, _, hM6⟩ := hbnd 0 6
      let bound : Freq3 → ℝ := fun m =>
        (3 * Real.sqrt M6 * Real.sqrt M0 * (sobolevWeight3 k + 1)) * sobolevWeight3 m ^ (-2 : ℝ)
      have hbound_sum : Summable bound := summable_sobolevWeight3_neg_two.mul_left _
      have htsum_tend : Tendsto (fun n => ∑' m : Freq3,
          ((u (φ n) t m 0 * ((k 0 - m 0 : ℤ) : ℂ) +
            u (φ n) t m 1 * ((k 1 - m 1 : ℤ) : ℂ) +
            u (φ n) t m 2 * ((k 2 - m 2 : ℤ) : ℂ)) * u (φ n) t (k - m) b)) atTop
          (𝓝 (∑' m : Freq3,
            ((v t m 0 * ((k 0 - m 0 : ℤ) : ℂ) +
              v t m 1 * ((k 1 - m 1 : ℤ) : ℂ) +
              v t m 2 * ((k 2 - m 2 : ℤ) : ℂ)) * v t (k - m) b))) := by
        refine tendsto_tsum_of_dominated_convergence hbound_sum ?_ ?_
        · intro m
          have h0 : Tendsto (fun n => u (φ n) t m 0) atTop (𝓝 (v t m 0)) := by
            simpa [D, v] using hg_tend 0 m 0 t ht
          have h1 : Tendsto (fun n => u (φ n) t m 1) atTop (𝓝 (v t m 1)) := by
            simpa [D, v] using hg_tend 0 m 1 t ht
          have h2 : Tendsto (fun n => u (φ n) t m 2) atTop (𝓝 (v t m 2)) := by
            simpa [D, v] using hg_tend 0 m 2 t ht
          have hb' : Tendsto (fun n => u (φ n) t (k - m) b) atTop (𝓝 (v t (k - m) b)) := by
            simpa [D, v] using hg_tend 0 (k - m) b t ht
          exact (((h0.mul_const _).add (h1.mul_const _)).add (h2.mul_const _)).mul hb'
        · refine Eventually.of_forall fun n m => ?_
          have hsupp := (hsol (φ n)).1 t ht.1 |>.1
          have hm6 : ∀ j : Fin 3, sobolevWeight3 m ^ 3 * ‖u (φ n) t m j‖ ≤ Real.sqrt M6 := fun j =>
            mode3_weight_mul_norm_le_sqrt hsupp (p := 3) (by simpa [D] using hM6 (φ n) t ht) m j
          have hm0 : ‖u (φ n) t (k - m) b‖ ≤ Real.sqrt M0 :=
            mode3_norm_le_sqrt hsupp (by simpa [D] using hM0 (φ n) t ht) (k - m) b
          have hcoord_le : ∀ (q : Freq3) (j : Fin 3), |(q j : ℝ)| ≤ sobolevWeight3 q := by
            intro q j
            unfold sobolevWeight3 freqNormSq3
            fin_cases j
            · change |(q 0 : ℝ)| ≤ _
              nlinarith [sq_nonneg (|(q 0 : ℝ)| - 1), sq_abs (q 0 : ℝ),
                sq_nonneg (q 1 : ℝ), sq_nonneg (q 2 : ℝ)]
            · change |(q 1 : ℝ)| ≤ _
              nlinarith [sq_nonneg (|(q 1 : ℝ)| - 1), sq_abs (q 1 : ℝ),
                sq_nonneg (q 0 : ℝ), sq_nonneg (q 2 : ℝ)]
            · change |(q 2 : ℝ)| ≤ _
              nlinarith [sq_nonneg (|(q 2 : ℝ)| - 1), sq_abs (q 2 : ℝ),
                sq_nonneg (q 0 : ℝ), sq_nonneg (q 1 : ℝ)]
          have hfreq_le : ∀ j : Fin 3, ‖((k j - m j : ℤ) : ℂ)‖ ≤ (sobolevWeight3 k + 1) * sobolevWeight3 m := by
            intro j
            rw [Complex.norm_intCast, Int.cast_sub]
            have h1m := one_le_sobolevWeight3 m
            have hwk0 := (sobolevWeight3_pos k).le
            calc |(k j : ℝ) - (m j : ℝ)|
                ≤ |(k j : ℝ)| + |(m j : ℝ)| := abs_sub _ _
              _ ≤ sobolevWeight3 k + sobolevWeight3 m := add_le_add (hcoord_le k j) (hcoord_le m j)
              _ ≤ sobolevWeight3 k * sobolevWeight3 m + sobolevWeight3 m := by nlinarith
              _ = (sobolevWeight3 k + 1) * sobolevWeight3 m := by ring
          have hwm_pos := sobolevWeight3_pos m
          have hneg : sobolevWeight3 m ^ (-2 : ℝ) = (sobolevWeight3 m ^ (2 : ℕ))⁻¹ := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hwm_pos.le, Real.rpow_natCast]
          have hterm_j : ∀ j : Fin 3, ‖u (φ n) t m j * ((k j - m j : ℤ) : ℂ)‖ ≤
              Real.sqrt M6 * (sobolevWeight3 k + 1) * sobolevWeight3 m ^ (-2 : ℝ) := by
            intro j
            rw [norm_mul, hneg, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hwm_pos 2)]
            have h1 := hm6 j
            have h2 := hfreq_le j
            calc ‖u (φ n) t m j‖ * ‖((k j - m j : ℤ) : ℂ)‖ * sobolevWeight3 m ^ 2
                ≤ ‖u (φ n) t m j‖ * ((sobolevWeight3 k + 1) * sobolevWeight3 m) * sobolevWeight3 m ^ 2 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (by positivity)
              _ = (sobolevWeight3 m ^ 3 * ‖u (φ n) t m j‖) * (sobolevWeight3 k + 1) := by ring
              _ ≤ Real.sqrt M6 * (sobolevWeight3 k + 1) :=
                  mul_le_mul_of_nonneg_right h1 (by linarith [sobolevWeight3_pos k])
          rw [norm_mul]
          have hsum_j : ‖u (φ n) t m 0 * ((k 0 - m 0 : ℤ) : ℂ) +
              u (φ n) t m 1 * ((k 1 - m 1 : ℤ) : ℂ) +
              u (φ n) t m 2 * ((k 2 - m 2 : ℤ) : ℂ)‖ ≤
              3 * Real.sqrt M6 * (sobolevWeight3 k + 1) * sobolevWeight3 m ^ (-2 : ℝ) := by
            have htri1 := norm_add_le
              (u (φ n) t m 0 * ((k 0 - m 0 : ℤ) : ℂ) + u (φ n) t m 1 * ((k 1 - m 1 : ℤ) : ℂ))
              (u (φ n) t m 2 * ((k 2 - m 2 : ℤ) : ℂ))
            have htri2 := norm_add_le
              (u (φ n) t m 0 * ((k 0 - m 0 : ℤ) : ℂ)) (u (φ n) t m 1 * ((k 1 - m 1 : ℤ) : ℂ))
            linarith [hterm_j 0, hterm_j 1, hterm_j 2]
          calc ‖u (φ n) t m 0 * ((k 0 - m 0 : ℤ) : ℂ) +
                u (φ n) t m 1 * ((k 1 - m 1 : ℤ) : ℂ) +
                u (φ n) t m 2 * ((k 2 - m 2 : ℤ) : ℂ)‖ * ‖u (φ n) t (k - m) b‖
              ≤ (3 * Real.sqrt M6 * (sobolevWeight3 k + 1) * sobolevWeight3 m ^ (-2 : ℝ)) * Real.sqrt M0 :=
                mul_le_mul hsum_j hm0 (norm_nonneg _) (by
                  have : 0 ≤ sobolevWeight3 k := (sobolevWeight3_pos k).le
                  have : 0 ≤ sobolevWeight3 m ^ (-2 : ℝ) := Real.rpow_nonneg hwm_pos.le _
                  positivity)
            _ = bound m := by dsimp only [bound]; ring
      simpa only [advectMode3] using htsum_tend.const_mul (2 * Real.pi * Complex.I)
    have hleray_tend : Tendsto (fun n => lerayMode3 (advectMode3 (u (φ n) t) (u (φ n) t)) k i) atTop
        (𝓝 (lerayMode3 (advectMode3 (v t) (v t)) k i)) := by
      simp only [lerayMode3, lerayAt3_eq_sum]
      exact tendsto_finset_sum' Finset.univ fun b _ => (hadv_tend b).const_mul (lerayCoeff3 k i b)
    have hlap_tend : Tendsto (fun n => (nu : ℂ) * laplacianMode3 (u (φ n) t) k i) atTop
        (𝓝 ((nu : ℂ) * laplacianMode3 (v t) k i)) := by
      have hu_t : Tendsto (fun n => u (φ n) t k i) atTop (𝓝 (v t k i)) := by
        simpa [D, v] using hg_tend 0 k i t ht
      simpa only [laplacianMode3, ← mul_assoc] using hu_t.const_mul _
    have hrhs_tend : Tendsto (fun n => (nu : ℂ) * laplacianMode3 (u (φ n) t) k i -
        lerayMode3 (advectMode3 (u (φ n) t) (u (φ n) t)) k i) atTop
        (𝓝 ((nu : ℂ) * laplacianMode3 (v t) k i - lerayMode3 (advectMode3 (v t) (v t)) k i)) :=
      hlap_tend.sub hleray_tend
    have hlhs_tend : Tendsto (fun n => D (φ n) 1 k i t) atTop (𝓝 (g 1 k i t)) :=
      hg_tend 1 k i t ht
    let K : ℕ := max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs)
    have hev_ode : ∀ᶠ n in atTop, D (φ n) 1 k i t =
        (nu : ℂ) * laplacianMode3 (u (φ n) t) k i -
        lerayMode3 (advectMode3 (u (φ n) t) (u (φ n) t)) k i := by
      refine eventually_atTop.mpr ⟨K, fun n hn => ?_⟩
      have hK : K ≤ φ n := hn.trans (hφ_mono.id_le n)
      have hk_in : k ∈ freqBox3 (φ n) := by
        simp only [freqBox3, Fintype.mem_piFinset, Finset.mem_Icc]
        intro j
        have hj : (k j).natAbs ≤ φ n := by
          fin_cases j
          · exact (le_max_left _ _).trans hK
          · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hK
          · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hK
        constructor <;> omega
      have hd1 : D (φ n) 1 k i t = derivWithin (fun τ => u (φ n) τ k i) (Ici 0) t := by
        simp [D]
      rw [hd1, ((hsol (φ n)).2.2 t ht.1 k hk_in i).derivWithin (uniqueDiffOn_Ici 0 t ht.1)]
      simp [galerkinNonlin3, truncBox3, hk_in]
    exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr' (hev_ode.mono fun _ h => h.symm))

/-- M9 on a given interval `[0, T]` on which the Galerkin solutions have an `H²` bound that does not depend on `N`. -/
theorem diagonal_limit_modes3_on {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T) {u₀ : Mode3}
    (hu₀ : RapidDecay3 u₀) (hu₀R : IsRealMode3 u₀) (hu₀D : IsDivFreeMode3 u₀)
    (hH2 : ∃ M₂ : ℝ, ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq3 2 (u t) ≤ M₂) ∧
      (∫ t in Icc 0 T, sobolevNormSq3 3 (u t)) ≤ M₂) :
    ∃ v : ℝ → Mode3,
      (∀ t ∈ Icc 0 T, RapidDecay3 (v t) ∧ IsRealMode3 (v t) ∧ IsDivFreeMode3 (v t)) ∧
      v 0 = u₀ ∧
      (∀ k i, ContDiffOn ℝ ∞ (fun τ => v τ k i) (Icc 0 T)) ∧
      (∀ j m : ℕ, ∃ M : ℝ, ∀ t ∈ Icc 0 T,
        MemH3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Icc 0 T) t) ∧
        sobolevNormSq3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Icc 0 T) t) ≤ M) ∧
      ∀ t ∈ Icc 0 T, ∀ k : Freq3, ∀ i : Fin 3,
        HasDerivWithinAt (fun τ => v τ k i)
          ((nu : ℂ) * laplacianMode3 (v t) k i - lerayMode3 (advectMode3 (v t) (v t)) k i)
          (Icc 0 T) t :=
  diagonal_limit_modes3_of_Hm hnu.le hT hu₀ hu₀R hu₀D fun m => by
    obtain ⟨M, -, hM⟩ := galerkin3_local_Hm_bound hnu hT.le hu₀ hH2 m
    exact ⟨M, fun N u hu => (hM N u hu).1⟩

/-- **M9:** Cantor diagonal + Lipschitz limit on `[0, T]` (strong form with `ContDiffOn` and `MemH3`). -/
theorem diagonal_limit_modes3 {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode3}
    (hu₀ : RapidDecay3 u₀) (hu₀R : IsRealMode3 u₀) (hu₀D : IsDivFreeMode3 u₀) :
    ∃ (T : ℝ) (v : ℝ → Mode3), 0 < T ∧
      (∀ t ∈ Icc 0 T, RapidDecay3 (v t) ∧ IsRealMode3 (v t) ∧ IsDivFreeMode3 (v t)) ∧
      v 0 = u₀ ∧
      (∀ k i, ContDiffOn ℝ ∞ (fun τ => v τ k i) (Icc 0 T)) ∧
      (∀ j m : ℕ, ∃ M : ℝ, ∀ t ∈ Icc 0 T,
        MemH3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Icc 0 T) t) ∧
        sobolevNormSq3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Icc 0 T) t) ≤ M) ∧
      ∀ t ∈ Icc 0 T, ∀ k : Freq3, ∀ i : Fin 3,
        HasDerivWithinAt (fun τ => v τ k i)
          ((nu : ℂ) * laplacianMode3 (v t) k i - lerayMode3 (advectMode3 (v t) (v t)) k i)
          (Icc 0 T) t := by
  obtain ⟨T, M₂, hT, -, hH2⟩ := galerkin3_local_H2_bound hnu (by simpa using hu₀ 2)
  obtain ⟨v, h⟩ := diagonal_limit_modes3_on hnu hT hu₀ hu₀R hu₀D ⟨M₂, hH2⟩
  exact ⟨T, v, hT, h⟩

end LeanBoard.NS3D
