import Mathlib
import LeanBoard.NS3D.Modes
import LeanBoard.NS3D.SobolevTorus
import LeanBoard.NS3D.Series

/-!
# M10c: Algebra of 3D smooth modes (sums, polynomial multipliers, convolutions) on `[0, T]`

Proves that sums, polynomially bounded Fourier multipliers, and discrete convolutions preserve
`SmoothModes3 T`, and that `evalScalar3 (scalarConv3 a b) = evalScalar3 a * evalScalar3 b`.
Plan: `plan/ns-next.md`.
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS3D

theorem norm_sq_le_vecNormSq3 (w : Fin 3 → ℂ) (i : Fin 3) : ‖w i‖ ^ 2 ≤ vecNormSq3 w := by
  unfold vecNormSq3
  fin_cases i
  · change ‖w 0‖ ^ 2 ≤ _; linarith [sq_nonneg ‖w 1‖, sq_nonneg ‖w 2‖]
  · change ‖w 1‖ ^ 2 ≤ _; linarith [sq_nonneg ‖w 0‖, sq_nonneg ‖w 2‖]
  · change ‖w 2‖ ^ 2 ≤ _; linarith [sq_nonneg ‖w 0‖, sq_nonneg ‖w 1‖]

theorem weight3_mul_norm_le_sqrt {u : Mode3} {m : ℕ} {M : ℝ} (h1 : MemH3 ((2 * m : ℕ) : ℝ) u)
    (h2 : sobolevNormSq3 ((2 * m : ℕ) : ℝ) u ≤ M) (k : Freq3) (i : Fin 3) :
    sobolevWeight3 k ^ m * ‖u k i‖ ≤ √M := by
  have h3 : sobolevWeight3 k ^ ((2 * m : ℕ) : ℝ) * vecNormSq3 (u k) ≤ M :=
    (Summable.le_tsum h1 k fun n _ => sobolev_term3_nonneg _ u n).trans h2
  rw [Real.rpow_natCast] at h3
  refine Real.le_sqrt_of_sq_le (le_trans ?_ h3)
  rw [mul_pow, ← pow_mul, mul_comm m 2]
  exact mul_le_mul_of_nonneg_left (norm_sq_le_vecNormSq3 (u k) i) (pow_nonneg (sobolevWeight3_pos k).le _)

theorem smoothModes3_of_sobolev {T : ℝ} {v : ℝ → Mode3}
    (h : ∀ k i, ContDiffOn ℝ ∞ (fun τ => v τ k i) (Icc 0 T))
    (hb : ∀ j m : ℕ, ∃ M : ℝ, ∀ t ∈ Icc 0 T,
      MemH3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Icc 0 T) t) ∧
      sobolevNormSq3 (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Icc 0 T) t) ≤ M)
    (i : Fin 3) :
    SmoothModes3 T fun t k => v t k i := by
  refine ⟨fun k => h k i, fun j m => ?_⟩
  obtain ⟨M, hM⟩ := hb j (2 * m)
  exact ⟨√M, fun t ht k => weight3_mul_norm_le_sqrt (hM t ht).1 (hM t ht).2 k i⟩

theorem SmoothModes3.contDiffWithinAt {T : ℝ} {a : ℝ → ScalarMode3} (ha : SmoothModes3 T a)
    (j : ℕ) (k : Freq3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ContDiffWithinAt ℝ j (fun τ => a τ k) (Icc 0 T) t :=
  contDiffOn_infty.1 (ha.contDiffOn k) j t ht

theorem SmoothModes3.add {T : ℝ} (hT : 0 < T) {a b : ℝ → ScalarMode3}
    (ha : SmoothModes3 T a) (hb : SmoothModes3 T b) :
    SmoothModes3 T fun t k => a t k + b t k := by
  refine ⟨fun k => (ha.contDiffOn k).add (hb.contDiffOn k), fun j m => ?_⟩
  obtain ⟨A, hA⟩ := ha.bound j m
  obtain ⟨B, hB⟩ := hb.bound j m
  refine ⟨A + B, fun t ht k => ?_⟩
  rw [iteratedDerivWithin_fun_add ht (uniqueDiffOn_Icc hT) (ha.contDiffWithinAt j k ht)
    (hb.contDiffWithinAt j k ht)]
  calc _ ≤ sobolevWeight3 k ^ m * (_ + _) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (sobolevWeight3_pos k).le _)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hA t ht k) (hB t ht k)

/-- A multiplier of polynomial growth: derivatives, the Laplacian, the Leray projection, the pressure. -/
theorem SmoothModes3.multiplier {T : ℝ} (hT : 0 < T) {a : ℝ → ScalarMode3} (ha : SmoothModes3 T a)
    {c : Freq3 → ℂ} {C : ℝ} {n : ℕ} (hc : ∀ k, ‖c k‖ ≤ C * sobolevWeight3 k ^ n) :
    SmoothModes3 T fun t k => c k * a t k := by
  refine ⟨fun k => contDiffOn_const.mul (ha.contDiffOn k), fun j m => ?_⟩
  obtain ⟨A, hA⟩ := ha.bound j (m + n)
  refine ⟨|C| * A, fun t ht k => ?_⟩
  have hw := sobolevWeight3_pos k
  rw [iteratedDerivWithin_const_mul ht (uniqueDiffOn_Icc hT) _ (ha.contDiffWithinAt j k ht), norm_mul]
  set D := ‖iteratedDerivWithin j (fun τ => a τ k) (Icc 0 T) t‖
  have hD : 0 ≤ D := norm_nonneg _
  have h1 : ‖c k‖ ≤ |C| * sobolevWeight3 k ^ n :=
    (hc k).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  calc sobolevWeight3 k ^ m * (‖c k‖ * D) ≤ sobolevWeight3 k ^ m * (|C| * sobolevWeight3 k ^ n * D) := by gcongr
    _ = |C| * (sobolevWeight3 k ^ (m + n) * D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hA t ht k) (abs_nonneg C)

/-! ### 3D Convolution products -/

theorem sobolevWeight3_le_mul (k p : Freq3) :
    sobolevWeight3 k ≤ 2 * (sobolevWeight3 p * sobolevWeight3 (k - p)) := by
  have h3 : sobolevWeight3 k ≤ 2 * (1 + freqNormSq3 p + freqNormSq3 (k - p)) := by
    simp only [sobolevWeight3, freqNormSq3, Pi.sub_apply, Int.cast_sub]
    nlinarith [sq_nonneg ((k 0 : ℝ) - 2 * p 0), sq_nonneg ((k 1 : ℝ) - 2 * p 1),
      sq_nonneg ((k 2 : ℝ) - 2 * p 2)]
  have h4 := mul_nonneg (freqNormSq3_nonneg p) (freqNormSq3_nonneg (k - p))
  unfold sobolevWeight3 at *
  nlinarith

theorem summable_weight3_inv_sq : Summable fun k : Freq3 => (sobolevWeight3 k ^ 2)⁻¹ :=
  summable_sobolevWeight3_neg_two.congr fun k => by
    rw [Real.rpow_neg (sobolevWeight3_pos k).le, Real.rpow_two]

/-- One term of the 3D convolution, with the weight of the sum. -/
theorem conv3_term_le {a b : ScalarMode3} {A B : ℝ} {m : ℕ}
    (ha : ∀ k, sobolevWeight3 k ^ (m + 2) * ‖a k‖ ≤ A)
    (hb : ∀ k, sobolevWeight3 k ^ m * ‖b k‖ ≤ B) (k p : Freq3) :
    sobolevWeight3 k ^ m * ‖a p * b (k - p)‖ ≤ 2 ^ m * A * B * (sobolevWeight3 p ^ 2)⁻¹ := by
  have hp := sobolevWeight3_pos p
  have hq := sobolevWeight3_pos (k - p)
  have hk := sobolevWeight3_pos k
  have hA : 0 ≤ A := le_trans (by positivity) (ha p)
  rw [norm_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc sobolevWeight3 k ^ m * (‖a p‖ * ‖b (k - p)‖) * sobolevWeight3 p ^ 2
      ≤ (2 * (sobolevWeight3 p * sobolevWeight3 (k - p))) ^ m * (‖a p‖ * ‖b (k - p)‖) *
          sobolevWeight3 p ^ 2 := by
        gcongr; exact sobolevWeight3_le_mul k p
    _ = 2 ^ m * ((sobolevWeight3 p ^ (m + 2) * ‖a p‖) * (sobolevWeight3 (k - p) ^ m * ‖b (k - p)‖)) := by
        rw [mul_pow, mul_pow]; ring
    _ ≤ 2 ^ m * (A * B) := by
        gcongr
        exacts [ha p, hb (k - p)]
    _ = _ := by ring

theorem conv3_summable {a b : ScalarMode3} {A B : ℝ}
    (ha : ∀ k, sobolevWeight3 k ^ 2 * ‖a k‖ ≤ A)
    (hb : ∀ k, ‖b k‖ ≤ B) (k : Freq3) : Summable fun p => a p * b (k - p) :=
  .of_norm_bounded (summable_weight3_inv_sq.mul_left (2 ^ 0 * A * B)) fun p => by
    simpa using conv3_term_le (m := 0) (a := a) (b := b) (by simpa using ha) (by simpa using hb) k p

theorem conv3_bound {a b : ScalarMode3} {A B : ℝ} {m : ℕ}
    (ha : ∀ k, sobolevWeight3 k ^ (m + 2) * ‖a k‖ ≤ A)
    (hb : ∀ k, sobolevWeight3 k ^ m * ‖b k‖ ≤ B) (k : Freq3) :
    sobolevWeight3 k ^ m * ‖scalarConv3 a b k‖ ≤
      2 ^ m * A * B * ∑' p : Freq3, (sobolevWeight3 p ^ 2)⁻¹ := by
  have hk : 0 < sobolevWeight3 k ^ m := pow_pos (sobolevWeight3_pos k) m
  have hs := (summable_weight3_inv_sq.mul_left (2 ^ m * A * B)).mul_left (sobolevWeight3 k ^ m)⁻¹
  have h : ‖scalarConv3 a b k‖ ≤
      ∑' p : Freq3, (sobolevWeight3 k ^ m)⁻¹ * (2 ^ m * A * B * (sobolevWeight3 p ^ 2)⁻¹) :=
    tsum_of_norm_bounded hs.hasSum fun p => by
      rw [← div_eq_inv_mul, le_div_iff₀ hk, mul_comm]
      exact conv3_term_le ha hb k p
  rw [tsum_mul_left, tsum_mul_left, ← div_eq_inv_mul, le_div_iff₀ hk, mul_comm] at h
  exact h

/-- Termwise derivative within `[0, T]`, with bounds uniform on `[0, T]`. -/
theorem hasDerivWithinAt_tsum_Icc {ι : Type*} {f f' : ι → ℝ → ℂ} {B : ι → ℝ} {t T : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (hB : Summable B)
    (hf : ∀ i, ∀ s ∈ Icc 0 T, HasDerivWithinAt (f i) (f' i s) (Icc 0 T) s)
    (hb : ∀ i, ∀ s ∈ Icc 0 T, ‖f' i s‖ ≤ B i)
    (hs : ∀ s ∈ Icc 0 T, Summable fun i => f i s) :
    HasDerivWithinAt (fun s => ∑' i, f i s) (∑' i, f' i t) (Icc 0 T) t := by
  have hev : ∀ᶠ s in 𝓝[Icc 0 T \ {t}] t, s ∈ Icc 0 T := by
    filter_upwards [self_mem_nhdsWithin] with s h1 using h1.1
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have key : Tendsto (fun s => ∑' i, slope (f i) t s) (𝓝[Icc 0 T \ {t}] t) (𝓝 (∑' i, f' i t)) := by
    refine tendsto_tsum_of_dominated_convergence hB
      (fun i => hasDerivWithinAt_iff_tendsto_slope.1 (hf i t ht)) ?_
    filter_upwards [hev] with s hs i
    have hm := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (hf i) (hb i) ht hs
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

theorem SmoothModes3.bound_zero {T : ℝ} {a : ℝ → ScalarMode3} (ha : SmoothModes3 T a) (m : ℕ) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ k : Freq3, sobolevWeight3 k ^ m * ‖a t k‖ ≤ M := by
  simpa using ha.bound 0 m

theorem SmoothModes3.hasDerivWithinAt {T : ℝ} {a : ℝ → ScalarMode3} (ha : SmoothModes3 T a)
    (k : Freq3) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ => a τ k) (dtMode3 T a t k) (Icc 0 T) t :=
  ((ha.contDiffOn k).differentiableOn (by simp) t ht).hasDerivWithinAt

theorem SmoothModes3.conv_hasDerivWithinAt {T : ℝ} (hT : 0 < T) {a b : ℝ → ScalarMode3}
    (ha : SmoothModes3 T a) (hb : SmoothModes3 T b) (k : Freq3) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ => scalarConv3 (a τ) (b τ) k)
      (scalarConv3 (dtMode3 T a t) (b t) k + scalarConv3 (a t) (dtMode3 T b t) k) (Icc 0 T) t := by
  obtain ⟨A, hA⟩ := ha.bound_zero 2
  obtain ⟨B, hB⟩ := hb.bound_zero 0
  obtain ⟨A', hA'⟩ := (ha.dt hT).bound_zero 2
  obtain ⟨B', hB'⟩ := (hb.dt hT).bound_zero 0
  have s1 := conv3_summable (hA' t ht) (by simpa using hB t ht) k
  have s2 := conv3_summable (hA t ht) (by simpa using hB' t ht) k
  unfold scalarConv3
  rw [← s1.tsum_add s2]
  refine hasDerivWithinAt_tsum_Icc (f := fun p s => a s p * b s (k - p))
    (f' := fun p s => dtMode3 T a s p * b s (k - p) + a s p * dtMode3 T b s (k - p)) ht
    ((summable_weight3_inv_sq.mul_left (2 ^ 0 * A' * B)).add
      (summable_weight3_inv_sq.mul_left (2 ^ 0 * A * B')))
    (fun p s hs => (ha.hasDerivWithinAt p hs).mul (hb.hasDerivWithinAt (k - p) hs))
    (fun p s hs => ?_)
    (fun s hs => conv3_summable (hA s hs) (by simpa using hB s hs) k)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa using conv3_term_le (m := 0) (hA' s hs) (hB s hs) k p
  · simpa using conv3_term_le (m := 0) (hA s hs) (hB' s hs) k p

theorem SmoothModes3.conv_contDiffOn {T : ℝ} (hT : 0 < T) (j : ℕ) : ∀ {a b : ℝ → ScalarMode3},
    SmoothModes3 T a → SmoothModes3 T b →
    ∀ k : Freq3, ContDiffOn ℝ j (fun τ => scalarConv3 (a τ) (b τ) k) (Icc 0 T) := by
  induction j with
  | zero =>
    intro a b ha hb k
    exact contDiffOn_zero.2 fun t ht => (ha.conv_hasDerivWithinAt hT hb k ht).continuousWithinAt
  | succ j ih =>
    intro a b ha hb k
    push_cast
    refine (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hT)).2
      ⟨fun t ht => (ha.conv_hasDerivWithinAt hT hb k ht).differentiableWithinAt, by simp, ?_⟩
    exact ((ih (ha.dt hT) hb k).add (ih ha (hb.dt hT) k)).congr fun t ht =>
      (ha.conv_hasDerivWithinAt hT hb k ht).derivWithin (uniqueDiffOn_Icc hT t ht)

theorem SmoothModes3.conv_bounds {T : ℝ} (hT : 0 < T) (j m : ℕ) : ∀ {a b : ℝ → ScalarMode3},
    SmoothModes3 T a → SmoothModes3 T b → ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ k : Freq3,
      sobolevWeight3 k ^ m *
        ‖iteratedDerivWithin j (fun τ => scalarConv3 (a τ) (b τ) k) (Icc 0 T) t‖ ≤ M := by
  induction j with
  | zero =>
    intro a b ha hb
    obtain ⟨A, hA⟩ := ha.bound_zero (m + 2)
    obtain ⟨B, hB⟩ := hb.bound_zero m
    refine ⟨2 ^ m * A * B * ∑' p : Freq3, (sobolevWeight3 p ^ 2)⁻¹, fun t ht k => ?_⟩
    rw [iteratedDerivWithin_zero]
    exact conv3_bound (hA t ht) (hB t ht) k
  | succ j ih =>
    intro a b ha hb
    obtain ⟨A, hA⟩ := ih (ha.dt hT) hb
    obtain ⟨B, hB⟩ := ih ha (hb.dt hT)
    refine ⟨A + B, fun t ht k => ?_⟩
    have e : EqOn (derivWithin (fun τ => scalarConv3 (a τ) (b τ) k) (Icc 0 T))
        (fun τ => scalarConv3 (dtMode3 T a τ) (b τ) k + scalarConv3 (a τ) (dtMode3 T b τ) k) (Icc 0 T) :=
      fun s hs => (ha.conv_hasDerivWithinAt hT hb k hs).derivWithin (uniqueDiffOn_Icc hT s hs)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr e ht,
      iteratedDerivWithin_fun_add ht (uniqueDiffOn_Icc hT)
        (conv_contDiffOn hT j (ha.dt hT) hb k t ht)
        (conv_contDiffOn hT j ha (hb.dt hT) k t ht)]
    calc _ ≤ sobolevWeight3 k ^ m * (_ + _) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (sobolevWeight3_pos k).le _)
      _ ≤ _ := by rw [mul_add]; exact add_le_add (hA t ht k) (hB t ht k)

theorem SmoothModes3.conv {T : ℝ} (hT : 0 < T) {a b : ℝ → ScalarMode3}
    (ha : SmoothModes3 T a) (hb : SmoothModes3 T b) :
    SmoothModes3 T fun t => scalarConv3 (a t) (b t) :=
  ⟨fun k => contDiffOn_infty.2 fun j => conv_contDiffOn hT j ha hb k,
    fun j m => conv_bounds hT j m ha hb⟩

theorem wave3_mul_wave3 (k p : Freq3) (x : ClayNavierStokes.Space 3) :
    wave3 p x * wave3 (k - p) x = wave3 k x := by
  simp only [wave3, ← Complex.exp_add, Pi.sub_apply]
  congr 1
  push_cast
  ring

theorem RapidScalar3.summable_norm {a : ScalarMode3} (ha : RapidScalar3 a)
    (x : ClayNavierStokes.Space 3) : Summable fun k => ‖a k * wave3 k x‖ := by
  obtain ⟨M, hM⟩ := ha 2
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (summable_weight3_inv_sq.mul_left M)
  have := sobolevWeight3_pos k
  rw [norm_mul, norm_wave3, mul_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hM k

theorem evalScalar3_conv {a b : ScalarMode3} (ha : RapidScalar3 a) (hb : RapidScalar3 b)
    (x : ClayNavierStokes.Space 3) :
    evalScalar3 (scalarConv3 a b) x = evalScalar3 a x * evalScalar3 b x := by
  have hA := ha.summable_norm x
  have hB := hb.summable_norm x
  let e : Freq3 × Freq3 ≃ Freq3 × Freq3 :=
    { toFun := fun q => (q.2, q.1 - q.2)
      invFun := fun q => (q.1 + q.2, q.1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have hs := e.summable_iff.2 (summable_mul_of_summable_norm hA hB)
  unfold evalScalar3
  rw [tsum_mul_tsum_of_summable_norm hA hB, ← e.tsum_eq]
  refine Eq.trans ?_ (Summable.tsum_prod hs).symm
  refine tsum_congr fun k => ?_
  rw [scalarConv3, ← tsum_mul_right]
  refine tsum_congr fun p => ?_
  change _ = a p * wave3 p x * (b (k - p) * wave3 (k - p) x)
  rw [← wave3_mul_wave3 k p x]
  ring

end LeanBoard.NS3D
