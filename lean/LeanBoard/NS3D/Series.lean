import Mathlib
import LeanBoard.NS3D.Modes
import LeanBoard.NS3D.SobolevTorus

/-!
# M10b: Smoothness and term-by-term differentiation of 3D Fourier series on `ℝ³ × [0, T]`

Proves that a 3D Fourier series with `SmoothModes3 T` is `C^∞` on `univ ×ˢ Icc 0 T`, 1-periodic in
space, and differentiates term by term in space and time (up to and including endpoints `0` and `T`).
Plan: `plan/ns-next.md`.
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS3D

/-! ## Term-by-term Fréchet derivatives on a convex set -/

/-- A series may be differentiated term by term within a convex set, including at its boundary. -/
theorem hasFDerivWithinAt_tsum_of_convex3 {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {s : Set E} (hs : Convex ℝ s)
    {f : ι → E → F} {f' : ι → E → E →L[ℝ] F} {u : ι → ℝ} (hu : Summable u)
    (hf : ∀ k, ∀ y ∈ s, HasFDerivWithinAt (f k) (f' k y) s y) (hb : ∀ k, ∀ y ∈ s, ‖f' k y‖ ≤ u k)
    (hsum : ∀ y ∈ s, Summable fun k => f k y) {x : E} (hx : x ∈ s) :
    HasFDerivWithinAt (fun y => ∑' k, f k y) (∑' k, f' k x) s x := by
  have hs' : Summable fun k => f' k x := Summable.of_norm_bounded hu fun k => hb k x hx
  have hR : ∀ y ∈ s, ∀ k, ‖f k y - f k x - f' k x (y - x)‖ ≤ 2 * u k * ‖y - x‖ := fun y hy k =>
    hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' (hf k)
      (fun z hz => (norm_sub_le _ _).trans (by linarith [hb k z hz, hb k x hx])) hx hy
  have hQ : ∀ y ∈ s, ∀ k, ‖y - x‖⁻¹ * ‖f k y - f k x - f' k x (y - x)‖ ≤ 2 * u k := by
    intro y hy k
    have hk : 0 ≤ u k := (norm_nonneg _).trans (hb k x hx)
    rcases (norm_nonneg (y - x)).eq_or_lt with h0 | h0
    · rw [← h0]; simp [hk]
    · rw [inv_mul_le_iff₀ h0]; linarith [hR y hy k]
  have hT : Tendsto (fun y => ∑' k, ‖y - x‖⁻¹ * ‖f k y - f k x - f' k x (y - x)‖) (𝓝[s] x) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[s] x) (hu.mul_left 2)
      (fun k => hasFDerivWithinAt_iff_tendsto.1 (hf k x hx)) (by
        filter_upwards [self_mem_nhdsWithin] with y hy k
        rw [Real.norm_of_nonneg (by positivity)]
        exact hQ y hy k)
    simpa using h
  rw [hasFDerivWithinAt_iff_tendsto]
  refine squeeze_zero' (Eventually.of_forall fun y => by positivity) ?_ hT
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hn : Summable fun k => ‖f k y - f k x - f' k x (y - x)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hR y hy) ((hu.mul_left 2).mul_right _)
  have hL := hs'.hasSum.mapL (ContinuousLinearMap.apply ℝ F (y - x))
  have he : ∑' k, f k y - ∑' k, f k x - (∑' k, f' k x) (y - x) = ∑' k, (f k y - f k x - f' k x (y - x)) :=
    ((((hsum y hy).hasSum.sub (hsum x hx).hasSum).sub hL).tsum_eq).symm
  rw [he, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn) (by positivity)

/-! ## 3D plane waves and Sobolev weights -/

theorem norm_wave3 (k : Freq3) (x : ClayNavierStokes.Space 3) : ‖wave3 k x‖ = 1 := by
  have h : wave3 k x = Complex.exp
      (((2 * Real.pi * ((k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1 + (k 2 : ℝ) * x 2) : ℝ) : ℂ) * Complex.I) := by
    unfold wave3; congr 1; push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem hasFDerivAt_wave3 (k : Freq3) (x : ClayNavierStokes.Space 3) :
    HasFDerivAt (wave3 k) (∑ j : Fin 3, (EuclideanSpace.proj j : ClayNavierStokes.Space 3 →L[ℝ] ℝ).smulRight
      (2 * Real.pi * Complex.I * (k j : ℂ) * wave3 k x)) x := by
  have h := ((∑ j : Fin 3, (EuclideanSpace.proj j : ClayNavierStokes.Space 3 →L[ℝ] ℝ).smulRight
    (2 * Real.pi * Complex.I * (k j : ℂ))).hasFDerivAt (x := x)).cexp
  have hw : ∀ y : ClayNavierStokes.Space 3, Complex.exp ((∑ j : Fin 3,
      (EuclideanSpace.proj j : ClayNavierStokes.Space 3 →L[ℝ] ℝ).smulRight
      (2 * Real.pi * Complex.I * (k j : ℂ))) y) = wave3 k y := by
    intro y
    unfold wave3
    congr 1
    simp [Fin.sum_univ_three]
    ring
  simp only [hw] at h
  convert h using 1
  ext e
  simp [Fin.sum_univ_three]
  ring

theorem abs_freq3_le (k : Freq3) (j : Fin 3) : |(k j : ℝ)| ≤ sobolevWeight3 k := by
  unfold sobolevWeight3 freqNormSq3
  rw [abs_le]
  fin_cases j <;> simp <;> constructor <;>
    nlinarith [sq_nonneg ((k 0 : ℝ) - 1), sq_nonneg ((k 1 : ℝ) - 1), sq_nonneg ((k 2 : ℝ) - 1),
      sq_nonneg ((k 0 : ℝ) + 1), sq_nonneg ((k 1 : ℝ) + 1), sq_nonneg ((k 2 : ℝ) + 1),
      sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]

theorem weight3_mul_diff_le {M : ℝ} (k : Freq3) (j : Fin 3) (m : ℕ) (z : ℂ)
    (h : sobolevWeight3 k ^ (m + 1) * ‖z‖ ≤ M) :
    sobolevWeight3 k ^ m * ‖2 * Real.pi * Complex.I * (k j : ℂ) * z‖ ≤ 2 * Real.pi * M := by
  have hw := sobolevWeight3_pos k
  have hn : ‖2 * Real.pi * Complex.I * (k j : ℂ) * z‖ = 2 * Real.pi * |(k j : ℝ)| * ‖z‖ := by
    simp [abs_of_pos Real.pi_pos]
  rw [hn]
  calc _ ≤ sobolevWeight3 k ^ m * (2 * Real.pi * sobolevWeight3 k * ‖z‖) := by
        gcongr; exact abs_freq3_le k j
    _ = 2 * Real.pi * (sobolevWeight3 k ^ (m + 1) * ‖z‖) := by ring
    _ ≤ _ := by gcongr

theorem le_of_weight3_two {M : ℝ} (k : Freq3) (z : ℂ) (h : sobolevWeight3 k ^ 2 * ‖z‖ ≤ M) :
    ‖z‖ ≤ M * sobolevWeight3 k ^ (-2 : ℝ) := by
  have hw := sobolevWeight3_pos k
  rw [Real.rpow_neg hw.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

/-! ## Operations on `SmoothModes3` -/

theorem SmoothModes3.rapid {T : ℝ} {a : ℝ → ScalarMode3} (ha : SmoothModes3 T a)
    {t : ℝ} (ht : t ∈ Icc 0 T) : RapidScalar3 (a t) := by
  intro m
  obtain ⟨M, hM⟩ := ha.bound 0 m
  exact ⟨M, fun k => by simpa using hM t ht k⟩

theorem RapidScalar3.summable {a : ScalarMode3} (ha : RapidScalar3 a) (x : ClayNavierStokes.Space 3) :
    Summable fun k => a k * wave3 k x := by
  obtain ⟨M, hM⟩ := ha 2
  refine Summable.of_norm_bounded (summable_sobolevWeight3_neg_two.mul_left M) fun k => ?_
  rw [norm_mul, norm_wave3, mul_one]
  exact le_of_weight3_two k _ (hM k)

theorem RapidScalar3.diff {a : ScalarMode3} (ha : RapidScalar3 a) (j : Fin 3) :
    RapidScalar3 (diffMode3 j a) := by
  intro m
  obtain ⟨M, hM⟩ := ha (m + 1)
  exact ⟨2 * Real.pi * M, fun k => weight3_mul_diff_le k j m _ (hM k)⟩

theorem RapidScalar3.smoothModes3 {a : ScalarMode3} (ha : RapidScalar3 a) (T : ℝ) :
    SmoothModes3 T fun _ => a := by
  refine ⟨fun k => contDiffOn_const, fun j m => ?_⟩
  obtain ⟨M, hM⟩ := ha m
  refine ⟨M, fun t _ k => le_trans ?_ (hM k)⟩
  have hw := sobolevWeight3_pos k
  rw [iteratedDerivWithin_const]
  gcongr
  split_ifs <;> simp

theorem SmoothModes3.diff {T : ℝ} {a : ℝ → ScalarMode3} (ha : SmoothModes3 T a) (j : Fin 3) :
    SmoothModes3 T fun t => diffMode3 j (a t) := by
  refine ⟨fun k => contDiffOn_const.mul (ha.contDiffOn k), fun i m => ?_⟩
  obtain ⟨M, hM⟩ := ha.bound i (m + 1)
  refine ⟨2 * Real.pi * M, fun t ht k => ?_⟩
  unfold diffMode3
  rw [iteratedDerivWithin_const_mul_field]
  exact weight3_mul_diff_le k j m _ (hM t ht k)

theorem SmoothModes3.dt {T : ℝ} (hT : 0 < T) {a : ℝ → ScalarMode3} (ha : SmoothModes3 T a) :
    SmoothModes3 T (dtMode3 T a) := by
  refine ⟨fun k => (ha.contDiffOn k).derivWithin (uniqueDiffOn_Icc hT) (by simp), fun i m => ?_⟩
  obtain ⟨M, hM⟩ := ha.bound (i + 1) m
  refine ⟨M, fun t ht k => ?_⟩
  have h := hM t ht k
  rw [iteratedDerivWithin_succ'] at h
  exact h

theorem SmoothModes3.exists_bound {T : ℝ} {a : ℝ → ScalarMode3} (ha : SmoothModes3 T a) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ k : Freq3, ‖a t k‖ ≤ M * sobolevWeight3 k ^ (-2 : ℝ) := by
  obtain ⟨M, hM⟩ := ha.bound 0 2
  exact ⟨M, fun t ht k => le_of_weight3_two k _ (by simpa using hM t ht k)⟩

/-! ## Derivatives in space and time on `univ ×ˢ Icc 0 T` -/

/-- `c ↦ (v ↦ L v * c)`, as a continuous linear map of `c`. -/
noncomputable def smulL3 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] ℝ) :
    ℂ →L[ℝ] V →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun c => L.smulRight c
      map_add' := fun x y => by ext; simp [mul_add]
      map_smul' := fun r x => by ext; simp; ring } ‖L‖
    fun c => (ContinuousLinearMap.norm_smulRight_apply L c).le

theorem smulL3_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] ℝ)
    (c : ℂ) (v : V) : smulL3 L c v = (L v : ℂ) * c := by
  change L v • c = _
  simp

theorem norm_smulL3_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] ℝ)
    {c : ℂ} {r : ℝ} (h : ‖c‖ ≤ r) : ‖smulL3 L c‖ ≤ ‖L‖ * r :=
  (ContinuousLinearMap.norm_smulRight_apply L c).le.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

/-- Coordinate `j` of the 3D space variable. -/
noncomputable def coordL3 (j : Fin 3) : ClayNavierStokes.Space 3 × ℝ →L[ℝ] ℝ :=
  (EuclideanSpace.proj j : ClayNavierStokes.Space 3 →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ (ClayNavierStokes.Space 3) ℝ)

/-- The time variable. -/
noncomputable def timeL3 : ClayNavierStokes.Space 3 × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (ClayNavierStokes.Space 3) ℝ

/-- The linear map `(e, s) ↦ ∑ j : Fin 3, e j * c j + s * d`. -/
noncomputable def gradL3 (c : Fin 3 → ℂ) (d : ℂ) : ClayNavierStokes.Space 3 × ℝ →L[ℝ] ℂ :=
  ∑ j : Fin 3, smulL3 (coordL3 j) (c j) + smulL3 timeL3 d

theorem gradL3_apply (c : Fin 3 → ℂ) (d : ℂ) (p : ClayNavierStokes.Space 3 × ℝ) :
    gradL3 c d p = ∑ j : Fin 3, (p.1 j : ℂ) * c j + (p.2 : ℂ) * d := by
  simp [gradL3, smulL3_apply, coordL3, timeL3, Fin.sum_univ_three]

theorem norm_gradL3_le {c : Fin 3 → ℂ} {d : ℂ} {r : Fin 3 → ℝ} {q : ℝ}
    (hc : ∀ j, ‖c j‖ ≤ r j) (hd : ‖d‖ ≤ q) :
    ‖gradL3 c d‖ ≤ ∑ j : Fin 3, ‖coordL3 j‖ * r j + ‖timeL3‖ * q := by
  unfold gradL3
  have h1 : ‖∑ j : Fin 3, smulL3 (coordL3 j) (c j)‖ ≤ ∑ j : Fin 3, ‖coordL3 j‖ * r j :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_smulL3_le _ (hc j))
  exact (norm_add_le _ _).trans (add_le_add h1 (norm_smulL3_le _ hd))

theorem hasSum_gradL3 {ι : Type*} {c : ι → Fin 3 → ℂ} {d : ι → ℂ} {C : Fin 3 → ℂ} {D : ℂ}
    (hc : ∀ j, HasSum (fun k => c k j) (C j)) (hd : HasSum d D) :
    HasSum (fun k => gradL3 (c k) (d k)) (gradL3 C D) := by
  unfold gradL3
  exact (hasSum_sum fun j _ => (hc j).mapL (smulL3 (coordL3 j))).add (hd.mapL (smulL3 timeL3))

theorem hasFDerivWithinAt_term3 {T : ℝ} {a : ℝ → ScalarMode3} (ha : SmoothModes3 T a) (k : Freq3)
    {p : ClayNavierStokes.Space 3 × ℝ} (hp : p.2 ∈ Icc 0 T) :
    HasFDerivWithinAt (fun q : ClayNavierStokes.Space 3 × ℝ => a q.2 k * wave3 k q.1)
      (gradL3 (fun j => diffMode3 j (a p.2) k * wave3 k p.1) (dtMode3 T a p.2 k * wave3 k p.1))
      (univ ×ˢ Icc 0 T) p := by
  have h1 : HasDerivWithinAt (fun τ => a τ k) (dtMode3 T a p.2 k) (Icc 0 T) p.2 :=
    ((ha.contDiffOn k).differentiableOn (by simp) p.2 hp).hasDerivWithinAt
  have h2 := h1.hasFDerivWithinAt.comp p (hasFDerivWithinAt_snd (𝕜 := ℝ) (s := univ ×ˢ Icc (0 : ℝ) T))
    (fun q hq => hq.2)
  have h3 := (hasFDerivAt_wave3 k p.1).comp_hasFDerivWithinAt p
    (hasFDerivWithinAt_fst (𝕜 := ℝ) (s := (univ : Set (ClayNavierStokes.Space 3)) ×ˢ Icc (0 : ℝ) T))
  refine (h2.mul h3).congr_fderiv ?_
  ext q <;> simp [gradL3_apply, Fin.sum_univ_three, diffMode3] <;> ring

theorem evalScalar3_hasFDerivWithinAt {T : ℝ} (hT : 0 < T) {a : ℝ → ScalarMode3} (ha : SmoothModes3 T a)
    {p : ClayNavierStokes.Space 3 × ℝ} (hp : p.2 ∈ Icc 0 T) :
    HasFDerivWithinAt (fun q : ClayNavierStokes.Space 3 × ℝ => evalScalar3 (a q.2) q.1)
      (gradL3 (fun j => evalScalar3 (diffMode3 j (a p.2)) p.1) (evalScalar3 (dtMode3 T a p.2) p.1))
      (univ ×ˢ Icc 0 T) p := by
  choose M hM using fun j => (ha.diff j).exists_bound
  obtain ⟨N, hN⟩ := (ha.dt hT).exists_bound
  have hu : Summable fun k : Freq3 => ∑ j : Fin 3, ‖coordL3 j‖ * (M j * sobolevWeight3 k ^ (-2 : ℝ)) +
      ‖timeL3‖ * (N * sobolevWeight3 k ^ (-2 : ℝ)) :=
    (summable_sum fun j _ => (summable_sobolevWeight3_neg_two.mul_left (M j)).mul_left _).add
      ((summable_sobolevWeight3_neg_two.mul_left N).mul_left _)
  have h := hasFDerivWithinAt_tsum_of_convex3 (x := p) (convex_univ.prod (convex_Icc (0 : ℝ) T)) hu
    (f := fun (k : Freq3) (q : ClayNavierStokes.Space 3 × ℝ) => a q.2 k * wave3 k q.1)
    (f' := fun k q => gradL3 (fun j => diffMode3 j (a q.2) k * wave3 k q.1) (dtMode3 T a q.2 k * wave3 k q.1))
    (fun k q hq => hasFDerivWithinAt_term3 ha k hq.2)
    (fun k q hq => norm_gradL3_le
      (fun j => by rw [norm_mul, norm_wave3, mul_one]; exact hM j q.2 hq.2 k)
      (by rw [norm_mul, norm_wave3, mul_one]; exact hN q.2 hq.2 k))
    (fun q hq => (ha.rapid hq.2).summable q.1) ⟨mem_univ _, hp⟩
  have hsum : HasSum (fun k => gradL3 (fun j => diffMode3 j (a p.2) k * wave3 k p.1)
      (dtMode3 T a p.2 k * wave3 k p.1))
      (gradL3 (fun j => evalScalar3 (diffMode3 j (a p.2)) p.1) (evalScalar3 (dtMode3 T a p.2) p.1)) :=
    hasSum_gradL3 (fun j => (((ha.diff j).rapid hp).summable p.1).hasSum)
      (((ha.dt hT).rapid hp).summable p.1).hasSum
  rwa [hsum.tsum_eq] at h

theorem evalScalar3_contDiffOn_nat {T : ℝ} (hT : 0 < T) (n : ℕ) : ∀ {a : ℝ → ScalarMode3},
    SmoothModes3 T a →
    ContDiffOn ℝ n (fun p : ClayNavierStokes.Space 3 × ℝ => evalScalar3 (a p.2) p.1) (univ ×ˢ Icc 0 T) := by
  induction n with
  | zero =>
    intro a ha
    exact contDiffOn_zero.2 fun p hp => (evalScalar3_hasFDerivWithinAt hT ha hp.2).continuousWithinAt
  | succ n ih =>
    intro a ha
    push_cast
    refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))).2 ⟨fun h => by simp at h, _, ?_,
        fun p hp => evalScalar3_hasFDerivWithinAt hT ha hp.2⟩
    unfold gradL3
    exact (ContDiffOn.sum fun j _ => (smulL3 (coordL3 j)).contDiff.comp_contDiffOn (ih (ha.diff j))).add
      ((smulL3 timeL3).contDiff.comp_contDiffOn (ih (ha.dt hT)))

theorem wave3_add_single (k : Freq3) (x : ClayNavierStokes.Space 3) (i : Fin 3) :
    wave3 k (x + EuclideanSpace.single i 1) = wave3 k x := by
  have h : ∀ j : Fin 3, (((x + EuclideanSpace.single i (1 : ℝ)) j : ℝ) : ℂ) =
      (x j : ℂ) + if j = i then 1 else 0 := by
    intro j
    by_cases hj : j = i <;> simp [hj]
  unfold wave3
  rw [h 0, h 1, h 2, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k i, ?_⟩
  fin_cases i
  · simp; ring
  · simp; ring
  · simp; ring

theorem evalScalar3_periodic (a : ScalarMode3) : ClayNavierStokes.IsOnePeriodic (evalScalar3 a) := by
  intro x i
  unfold evalScalar3
  simp only [wave3_add_single]

/-- Smooth in 3D space and time together on `ℝ³ × [0, T]`. -/
theorem evalScalar3_contDiffOn {T : ℝ} (hT : 0 < T) {a : ℝ → ScalarMode3} (ha : SmoothModes3 T a) :
    ContDiffOn ℝ ∞ (fun p : ClayNavierStokes.Space 3 × ℝ => evalScalar3 (a p.2) p.1) (univ ×ˢ Icc 0 T) :=
  contDiffOn_infty.2 fun n => evalScalar3_contDiffOn_nat hT n ha

theorem evalScalar3_contDiff {a : ScalarMode3} (ha : RapidScalar3 a) : ContDiff ℝ ∞ (evalScalar3 a) :=
  (evalScalar3_contDiffOn zero_lt_one (ha.smoothModes3 1)).comp_contDiff (f := fun x => (x, (0 : ℝ)))
    (contDiff_id.prodMk contDiff_const) fun x => ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩

theorem evalScalar3_fderiv {a : ScalarMode3} (ha : RapidScalar3 a) (x e : ClayNavierStokes.Space 3) :
    fderiv ℝ (evalScalar3 a) x e = ∑ j : Fin 3, (e j : ℂ) * evalScalar3 (diffMode3 j a) x := by
  have h := (evalScalar3_hasFDerivWithinAt zero_lt_one (ha.smoothModes3 1) (p := (x, 0))
    (left_mem_Icc.2 zero_le_one)).comp_hasFDerivAt
    (f := fun y => (y, (0 : ℝ))) x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (0 : ℝ) x))
    (Eventually.of_forall fun y => ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩)
  have h' : HasFDerivAt (evalScalar3 a) _ x := h
  rw [h'.fderiv]
  simp [gradL3_apply]

theorem evalScalar3_hasDerivWithinAt {T : ℝ} (hT : 0 < T) {a : ℝ → ScalarMode3} (ha : SmoothModes3 T a)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ClayNavierStokes.Space 3) :
    HasDerivWithinAt (fun τ => evalScalar3 (a τ) x) (evalScalar3 (dtMode3 T a t) x) (Icc 0 T) t := by
  have h := (evalScalar3_hasFDerivWithinAt hT ha (p := (x, t)) ht).comp_hasDerivWithinAt
    (f := fun τ => (x, τ)) (s := Icc 0 T) t
    ((hasDerivWithinAt_const t (Icc 0 T) x).prodMk (hasDerivWithinAt_id t (Icc 0 T)))
    (fun τ hτ => ⟨mem_univ _, hτ⟩)
  refine HasDerivWithinAt.congr_deriv h ?_
  simp [gradL3_apply]

end LeanBoard.NS3D
