import Mathlib
import LeanBoard.NS2D.Modes
import LeanBoard.NS2D.SobolevTorus

/-! L13b: sums, multipliers and products of smooth modes are smooth modes. Plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

theorem norm_sq_le_vecNormSq (w : Fin 2 → ℂ) (i : Fin 2) : ‖w i‖ ^ 2 ≤ vecNormSq w := by
  unfold vecNormSq
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem weight_mul_norm_le_sqrt {u : Mode2} {m : ℕ} {M : ℝ} (h1 : MemH ((2 * m : ℕ) : ℝ) u)
    (h2 : sobolevNormSq ((2 * m : ℕ) : ℝ) u ≤ M) (k : Freq) (i : Fin 2) : sobolevWeight k ^ m * ‖u k i‖ ≤ √M := by
  have h3 : sobolevWeight k ^ ((2 * m : ℕ) : ℝ) * vecNormSq (u k) ≤ M :=
    (Summable.le_tsum h1 k fun n _ => sobolev_term_nonneg _ u n).trans h2
  rw [Real.rpow_natCast] at h3
  refine Real.le_sqrt_of_sq_le (le_trans ?_ h3)
  rw [mul_pow, ← pow_mul, mul_comm m 2]
  exact mul_le_mul_of_nonneg_left (norm_sq_le_vecNormSq (u k) i) (pow_nonneg (sobolevWeight_pos k).le _)

theorem smoothModes_of_sobolev {v : ℝ → Mode2} (h : ∀ k i, ContDiffOn ℝ ∞ (fun τ => v τ k i) (Ici 0))
    (hb : ∀ j m : ℕ, ∀ T ≥ 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T,
      MemH (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Ici 0) t) ∧
      sobolevNormSq (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Ici 0) t) ≤ M) (i : Fin 2) :
    SmoothModes fun t k => v t k i := by
  refine ⟨fun k => h k i, fun j m T hT => ?_⟩
  obtain ⟨M, hM⟩ := hb j (2 * m) T hT
  exact ⟨√M, fun t ht k => weight_mul_norm_le_sqrt (hM t ht).1 (hM t ht).2 k i⟩

theorem SmoothModes.contDiffWithinAt {a : ℝ → ScalarMode} (ha : SmoothModes a) (j : ℕ) (k : Freq) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) : ContDiffWithinAt ℝ j (fun τ => a τ k) (Ici 0) t :=
  contDiffOn_infty.1 (ha.contDiffOn k) j t ht

theorem SmoothModes.add {a b : ℝ → ScalarMode} (ha : SmoothModes a) (hb : SmoothModes b) :
    SmoothModes fun t k => a t k + b t k := by
  refine ⟨fun k => (ha.contDiffOn k).add (hb.contDiffOn k), fun j m T hT => ?_⟩
  obtain ⟨A, hA⟩ := ha.bound j m T hT
  obtain ⟨B, hB⟩ := hb.bound j m T hT
  refine ⟨A + B, fun t ht k => ?_⟩
  have ht0 : t ∈ Ici (0 : ℝ) := ht.1
  rw [iteratedDerivWithin_fun_add ht0 (uniqueDiffOn_Ici 0) (ha.contDiffWithinAt j k ht0)
    (hb.contDiffWithinAt j k ht0)]
  calc _ ≤ sobolevWeight k ^ m * (_ + _) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (sobolevWeight_pos k).le _)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hA t ht k) (hB t ht k)

/-- A multiplier of polynomial growth: derivatives, the Laplacian, the Leray projection, the pressure. -/
theorem SmoothModes.multiplier {a : ℝ → ScalarMode} (ha : SmoothModes a) {c : Freq → ℂ} {C : ℝ} {n : ℕ}
    (hc : ∀ k, ‖c k‖ ≤ C * sobolevWeight k ^ n) : SmoothModes fun t k => c k * a t k := by
  refine ⟨fun k => contDiffOn_const.mul (ha.contDiffOn k), fun j m T hT => ?_⟩
  obtain ⟨A, hA⟩ := ha.bound j (m + n) T hT
  refine ⟨|C| * A, fun t ht k => ?_⟩
  have ht0 : t ∈ Ici (0 : ℝ) := ht.1
  have hw := sobolevWeight_pos k
  rw [iteratedDerivWithin_const_mul ht0 (uniqueDiffOn_Ici 0) _ (ha.contDiffWithinAt j k ht0), norm_mul]
  set D := ‖iteratedDerivWithin j (fun τ => a τ k) (Ici 0) t‖
  have hD : 0 ≤ D := norm_nonneg _
  have h1 : ‖c k‖ ≤ |C| * sobolevWeight k ^ n :=
    (hc k).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  calc sobolevWeight k ^ m * (‖c k‖ * D) ≤ sobolevWeight k ^ m * (|C| * sobolevWeight k ^ n * D) := by gcongr
    _ = |C| * (sobolevWeight k ^ (m + n) * D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hA t ht k) (abs_nonneg C)

/-! ### Products -/

theorem sobolevWeight_le_mul (k p : Freq) : sobolevWeight k ≤ 2 * (sobolevWeight p * sobolevWeight (k - p)) := by
  have h3 : sobolevWeight k ≤ 2 * (1 + freqNormSq p + freqNormSq (k - p)) := by
    simp only [sobolevWeight, freqNormSq, Pi.sub_apply, Int.cast_sub]
    nlinarith [sq_nonneg ((k 0 : ℝ) - 2 * p 0), sq_nonneg ((k 1 : ℝ) - 2 * p 1)]
  have h4 := mul_nonneg (freqNormSq_nonneg p) (freqNormSq_nonneg (k - p))
  unfold sobolevWeight at *
  nlinarith

theorem summable_weight_inv_sq : Summable fun k : Freq => (sobolevWeight k ^ 2)⁻¹ :=
  summable_sobolevWeight_neg_two.congr fun k => by
    rw [Real.rpow_neg (sobolevWeight_pos k).le, Real.rpow_two]

/-- One term of the convolution, with the weight of the sum. -/
theorem conv_term_le {a b : ScalarMode} {A B : ℝ} {m : ℕ} (ha : ∀ k, sobolevWeight k ^ (m + 2) * ‖a k‖ ≤ A)
    (hb : ∀ k, sobolevWeight k ^ m * ‖b k‖ ≤ B) (k p : Freq) :
    sobolevWeight k ^ m * ‖a p * b (k - p)‖ ≤ 2 ^ m * A * B * (sobolevWeight p ^ 2)⁻¹ := by
  have hp := sobolevWeight_pos p
  have hq := sobolevWeight_pos (k - p)
  have hk := sobolevWeight_pos k
  have hA : 0 ≤ A := le_trans (by positivity) (ha p)
  rw [norm_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc sobolevWeight k ^ m * (‖a p‖ * ‖b (k - p)‖) * sobolevWeight p ^ 2
      ≤ (2 * (sobolevWeight p * sobolevWeight (k - p))) ^ m * (‖a p‖ * ‖b (k - p)‖) * sobolevWeight p ^ 2 := by
        gcongr; exact sobolevWeight_le_mul k p
    _ = 2 ^ m * ((sobolevWeight p ^ (m + 2) * ‖a p‖) * (sobolevWeight (k - p) ^ m * ‖b (k - p)‖)) := by
        rw [mul_pow, mul_pow]; ring
    _ ≤ 2 ^ m * (A * B) := by
        gcongr
        exacts [ha p, hb (k - p)]
    _ = _ := by ring

theorem conv_summable {a b : ScalarMode} {A B : ℝ} (ha : ∀ k, sobolevWeight k ^ 2 * ‖a k‖ ≤ A)
    (hb : ∀ k, ‖b k‖ ≤ B) (k : Freq) : Summable fun p => a p * b (k - p) :=
  .of_norm_bounded (summable_weight_inv_sq.mul_left (2 ^ 0 * A * B)) fun p => by
    simpa using conv_term_le (m := 0) (a := a) (b := b) (by simpa using ha) (by simpa using hb) k p

theorem conv_bound {a b : ScalarMode} {A B : ℝ} {m : ℕ} (ha : ∀ k, sobolevWeight k ^ (m + 2) * ‖a k‖ ≤ A)
    (hb : ∀ k, sobolevWeight k ^ m * ‖b k‖ ≤ B) (k : Freq) :
    sobolevWeight k ^ m * ‖scalarConv a b k‖ ≤ 2 ^ m * A * B * ∑' p : Freq, (sobolevWeight p ^ 2)⁻¹ := by
  have hk : 0 < sobolevWeight k ^ m := pow_pos (sobolevWeight_pos k) m
  have hs := (summable_weight_inv_sq.mul_left (2 ^ m * A * B)).mul_left (sobolevWeight k ^ m)⁻¹
  have h : ‖scalarConv a b k‖ ≤ ∑' p : Freq, (sobolevWeight k ^ m)⁻¹ * (2 ^ m * A * B * (sobolevWeight p ^ 2)⁻¹) :=
    tsum_of_norm_bounded hs.hasSum fun p => by
      rw [← div_eq_inv_mul, le_div_iff₀ hk, mul_comm]
      exact conv_term_le ha hb k p
  rw [tsum_mul_left, tsum_mul_left, ← div_eq_inv_mul, le_div_iff₀ hk, mul_comm] at h
  exact h

/-- Termwise derivative within `[0, ∞)`, with bounds uniform on `[0, T]`. -/
theorem hasDerivWithinAt_tsum_Ici {ι : Type*} {f f' : ι → ℝ → ℂ} {B : ι → ℝ} {t T : ℝ} (ht0 : 0 ≤ t) (htT : t < T)
    (hB : Summable B) (hf : ∀ i, ∀ s ∈ Icc 0 T, HasDerivWithinAt (f i) (f' i s) (Ici 0) s)
    (hb : ∀ i, ∀ s ∈ Icc 0 T, ‖f' i s‖ ≤ B i) (hs : ∀ s ∈ Icc 0 T, Summable fun i => f i s) :
    HasDerivWithinAt (fun s => ∑' i, f i s) (∑' i, f' i t) (Ici 0) t := by
  have ht : t ∈ Icc 0 T := ⟨ht0, htT.le⟩
  have hev : ∀ᶠ s in 𝓝[Ici 0 \ {t}] t, s ∈ Icc 0 T := by
    have h1 : ∀ᶠ s in 𝓝[Ici 0 \ {t}] t, s ∈ Ici (0 : ℝ) \ {t} := self_mem_nhdsWithin
    have h2 : ∀ᶠ s in 𝓝[Ici 0 \ {t}] t, s < T := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT)
    filter_upwards [h1, h2] with s h1 h2 using ⟨h1.1, h2.le⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have key : Tendsto (fun s => ∑' i, slope (f i) t s) (𝓝[Ici 0 \ {t}] t) (𝓝 (∑' i, f' i t)) := by
    refine tendsto_tsum_of_dominated_convergence hB
      (fun i => hasDerivWithinAt_iff_tendsto_slope.1 (hf i t ht)) ?_
    filter_upwards [hev] with s hs i
    have hm := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hf i x hx).mono Icc_subset_Ici_self) (hb i) ht hs
    rw [slope_def_module, norm_smul, norm_inv]
    rcases eq_or_ne s t with rfl | hne
    · simpa using (norm_nonneg _).trans (hb i s hs)
    · have : 0 < ‖s - t‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      rw [← div_eq_inv_mul, div_le_iff₀ this]
      exact hm
  refine key.congr' ?_
  filter_upwards [hev] with s hs'
  simp only [slope_def_module]
  rw [← (hs s hs').tsum_sub (hs t ht), tsum_const_smul'']

theorem SmoothModes.dt {a : ℝ → ScalarMode} (ha : SmoothModes a) : SmoothModes (dtMode a) := by
  refine ⟨fun k => (ha.contDiffOn k).derivWithin (uniqueDiffOn_Ici 0) (by simp), fun j m T hT => ?_⟩
  obtain ⟨M, hM⟩ := ha.bound (j + 1) m T hT
  refine ⟨M, fun t ht k => ?_⟩
  have := hM t ht k
  rwa [iteratedDerivWithin_succ'] at this

theorem SmoothModes.bound_zero {a : ℝ → ScalarMode} (ha : SmoothModes a) (m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ k, sobolevWeight k ^ m * ‖a t k‖ ≤ M := by
  simpa using ha.bound 0 m T hT

theorem SmoothModes.hasDerivWithinAt {a : ℝ → ScalarMode} (ha : SmoothModes a) (k : Freq) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ => a τ k) (dtMode a t k) (Ici 0) t :=
  ((ha.contDiffOn k).differentiableOn (by simp) t ht).hasDerivWithinAt

theorem SmoothModes.conv_hasDerivWithinAt {a b : ℝ → ScalarMode} (ha : SmoothModes a) (hb : SmoothModes b)
    (k : Freq) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ => scalarConv (a τ) (b τ) k)
      (scalarConv (dtMode a t) (b t) k + scalarConv (a t) (dtMode b t) k) (Ici 0) t := by
  have hT : 0 ≤ t + 1 := by linarith
  obtain ⟨A, hA⟩ := ha.bound_zero 2 hT
  obtain ⟨B, hB⟩ := hb.bound_zero 0 hT
  obtain ⟨A', hA'⟩ := ha.dt.bound_zero 2 hT
  obtain ⟨B', hB'⟩ := hb.dt.bound_zero 0 hT
  have htT : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
  have s1 := conv_summable (hA' t htT) (by simpa using hB t htT) k
  have s2 := conv_summable (hA t htT) (by simpa using hB' t htT) k
  unfold scalarConv
  rw [← s1.tsum_add s2]
  refine hasDerivWithinAt_tsum_Ici (f := fun p s => a s p * b s (k - p))
    (f' := fun p s => dtMode a s p * b s (k - p) + a s p * dtMode b s (k - p)) ht (lt_add_one t)
    ((summable_weight_inv_sq.mul_left (2 ^ 0 * A' * B)).add (summable_weight_inv_sq.mul_left (2 ^ 0 * A * B')))
    (fun p s hs => (ha.hasDerivWithinAt p hs.1).mul (hb.hasDerivWithinAt (k - p) hs.1)) (fun p s hs => ?_)
    (fun s hs => conv_summable (hA s hs) (by simpa using hB s hs) k)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa using conv_term_le (m := 0) (hA' s hs) (hB s hs) k p
  · simpa using conv_term_le (m := 0) (hA s hs) (hB' s hs) k p

theorem SmoothModes.conv_contDiffOn (j : ℕ) : ∀ {a b : ℝ → ScalarMode}, SmoothModes a → SmoothModes b →
    ∀ k, ContDiffOn ℝ j (fun τ => scalarConv (a τ) (b τ) k) (Ici 0) := by
  induction j with
  | zero =>
    intro a b ha hb k
    exact contDiffOn_zero.2 fun t ht => (ha.conv_hasDerivWithinAt hb k ht).continuousWithinAt
  | succ j ih =>
    intro a b ha hb k
    push_cast
    refine (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)).2
      ⟨fun t ht => (ha.conv_hasDerivWithinAt hb k ht).differentiableWithinAt, by simp, ?_⟩
    exact ((ih ha.dt hb k).add (ih ha hb.dt k)).congr fun t ht =>
      (ha.conv_hasDerivWithinAt hb k ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem SmoothModes.conv_bounds (j m : ℕ) {T : ℝ} (hT : 0 ≤ T) : ∀ {a b : ℝ → ScalarMode}, SmoothModes a →
    SmoothModes b → ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ k,
      sobolevWeight k ^ m * ‖iteratedDerivWithin j (fun τ => scalarConv (a τ) (b τ) k) (Ici 0) t‖ ≤ M := by
  induction j with
  | zero =>
    intro a b ha hb
    obtain ⟨A, hA⟩ := ha.bound_zero (m + 2) hT
    obtain ⟨B, hB⟩ := hb.bound_zero m hT
    refine ⟨2 ^ m * A * B * ∑' p : Freq, (sobolevWeight p ^ 2)⁻¹, fun t ht k => ?_⟩
    rw [iteratedDerivWithin_zero]
    exact conv_bound (hA t ht) (hB t ht) k
  | succ j ih =>
    intro a b ha hb
    obtain ⟨A, hA⟩ := ih ha.dt hb
    obtain ⟨B, hB⟩ := ih ha hb.dt
    refine ⟨A + B, fun t ht k => ?_⟩
    have ht0 : t ∈ Ici (0 : ℝ) := ht.1
    have e : EqOn (derivWithin (fun τ => scalarConv (a τ) (b τ) k) (Ici 0))
        (fun τ => scalarConv (dtMode a τ) (b τ) k + scalarConv (a τ) (dtMode b τ) k) (Ici 0) := fun s hs =>
      (ha.conv_hasDerivWithinAt hb k hs).derivWithin (uniqueDiffOn_Ici 0 s hs)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr e ht0,
      iteratedDerivWithin_fun_add ht0 (uniqueDiffOn_Ici 0) (conv_contDiffOn j ha.dt hb k t ht0)
        (conv_contDiffOn j ha hb.dt k t ht0)]
    calc _ ≤ sobolevWeight k ^ m * (_ + _) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (sobolevWeight_pos k).le _)
      _ ≤ _ := by rw [mul_add]; exact add_le_add (hA t ht k) (hB t ht k)

theorem SmoothModes.conv {a b : ℝ → ScalarMode} (ha : SmoothModes a) (hb : SmoothModes b) :
    SmoothModes fun t => scalarConv (a t) (b t) :=
  ⟨fun k => contDiffOn_infty.2 fun j => conv_contDiffOn j ha hb k, fun j m _ hT => conv_bounds j m hT ha hb⟩

theorem norm_wave (k : Freq) (x : ClayNavierStokes.Space 2) : ‖wave k x‖ = 1 := by
  rw [wave, ← Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ((k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1))]
  congr 2
  push_cast
  ring

theorem wave_mul_wave (k p : Freq) (x : ClayNavierStokes.Space 2) : wave p x * wave (k - p) x = wave k x := by
  simp only [wave, ← Complex.exp_add, Pi.sub_apply]
  congr 1
  push_cast
  ring

theorem RapidScalar.summable_norm {a : ScalarMode} (ha : RapidScalar a) (x : ClayNavierStokes.Space 2) :
    Summable fun k => ‖a k * wave k x‖ := by
  obtain ⟨M, hM⟩ := ha 2
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (summable_weight_inv_sq.mul_left M)
  have := sobolevWeight_pos k
  rw [norm_mul, norm_wave, mul_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hM k

theorem evalScalar_conv {a b : ScalarMode} (ha : RapidScalar a) (hb : RapidScalar b) (x : ClayNavierStokes.Space 2) :
    evalScalar (scalarConv a b) x = evalScalar a x * evalScalar b x := by
  have hA := ha.summable_norm x
  have hB := hb.summable_norm x
  let e : Freq × Freq ≃ Freq × Freq :=
    { toFun := fun q => (q.2, q.1 - q.2)
      invFun := fun q => (q.1 + q.2, q.1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have hs := e.summable_iff.2 (summable_mul_of_summable_norm hA hB)
  unfold evalScalar
  rw [tsum_mul_tsum_of_summable_norm hA hB, ← e.tsum_eq]
  refine Eq.trans ?_ (Summable.tsum_prod hs).symm
  refine tsum_congr fun k => ?_
  rw [scalarConv, ← tsum_mul_right]
  refine tsum_congr fun p => ?_
  change _ = a p * wave p x * (b (k - p) * wave (k - p) x)
  rw [← wave_mul_wave k p x]
  ring

end LeanBoard.NS2D
