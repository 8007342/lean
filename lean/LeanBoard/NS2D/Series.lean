import Mathlib
import LeanBoard.NS2D.Modes
import LeanBoard.NS2D.SobolevTorus

/-! L13a: a Fourier series with smooth modes is a smooth function, and may be differentiated term by term.
Plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

/-! ## Term-by-term derivatives on a convex set -/

/-- A series may be differentiated term by term within a convex set, also at its boundary. -/
theorem hasFDerivWithinAt_tsum_of_convex {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

/-! ## Waves and weights -/

theorem norm_wave (k : Freq) (x : ClayNavierStokes.Space 2) : ‖wave k x‖ = 1 := by
  have h : wave k x = Complex.exp (((2 * Real.pi * ((k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1) : ℝ) : ℂ) * Complex.I) := by
    unfold wave; congr 1; push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem hasFDerivAt_wave (k : Freq) (x : ClayNavierStokes.Space 2) :
    HasFDerivAt (wave k) (∑ j : Fin 2, (EuclideanSpace.proj j : ClayNavierStokes.Space 2 →L[ℝ] ℝ).smulRight
      (2 * Real.pi * Complex.I * (k j : ℂ) * wave k x)) x := by
  have h := ((∑ j : Fin 2, (EuclideanSpace.proj j : ClayNavierStokes.Space 2 →L[ℝ] ℝ).smulRight
    (2 * Real.pi * Complex.I * (k j : ℂ))).hasFDerivAt (x := x)).cexp
  have hw : ∀ y : ClayNavierStokes.Space 2, Complex.exp ((∑ j : Fin 2,
      (EuclideanSpace.proj j : ClayNavierStokes.Space 2 →L[ℝ] ℝ).smulRight
      (2 * Real.pi * Complex.I * (k j : ℂ))) y) = wave k y := by
    intro y
    unfold wave
    congr 1
    simp [Fin.sum_univ_two]
    ring
  simp only [hw] at h
  convert h using 1
  ext e
  simp [Fin.sum_univ_two]
  ring

theorem abs_freq_le (k : Freq) (j : Fin 2) : |(k j : ℝ)| ≤ sobolevWeight k := by
  unfold sobolevWeight freqNormSq
  rw [abs_le]
  fin_cases j <;> simp <;> constructor <;>
    nlinarith [sq_nonneg ((k 0 : ℝ) - 1), sq_nonneg ((k 1 : ℝ) - 1), sq_nonneg ((k 0 : ℝ) + 1),
      sq_nonneg ((k 1 : ℝ) + 1), sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]

theorem weight_mul_diff_le {M : ℝ} (k : Freq) (j : Fin 2) (m : ℕ) (z : ℂ)
    (h : sobolevWeight k ^ (m + 1) * ‖z‖ ≤ M) :
    sobolevWeight k ^ m * ‖2 * Real.pi * Complex.I * (k j : ℂ) * z‖ ≤ 2 * Real.pi * M := by
  have hw := sobolevWeight_pos k
  have hn : ‖2 * Real.pi * Complex.I * (k j : ℂ) * z‖ = 2 * Real.pi * |(k j : ℝ)| * ‖z‖ := by
    simp [abs_of_pos Real.pi_pos]
  rw [hn]
  calc _ ≤ sobolevWeight k ^ m * (2 * Real.pi * sobolevWeight k * ‖z‖) := by
        gcongr; exact abs_freq_le k j
    _ = 2 * Real.pi * (sobolevWeight k ^ (m + 1) * ‖z‖) := by ring
    _ ≤ _ := by gcongr

theorem le_of_weight_two {M : ℝ} (k : Freq) (z : ℂ) (h : sobolevWeight k ^ 2 * ‖z‖ ≤ M) :
    ‖z‖ ≤ M * sobolevWeight k ^ (-2 : ℝ) := by
  have hw := sobolevWeight_pos k
  rw [Real.rpow_neg hw.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

/-! ## Operations on smooth modes -/

theorem SmoothModes.rapid {a : ℝ → ScalarMode} (ha : SmoothModes a) {t : ℝ} (ht : 0 ≤ t) : RapidScalar (a t) := by
  intro m
  obtain ⟨M, hM⟩ := ha.bound 0 m t ht
  exact ⟨M, fun k => by simpa using hM t ⟨ht, le_rfl⟩ k⟩

theorem RapidScalar.summable {a : ScalarMode} (ha : RapidScalar a) (x : ClayNavierStokes.Space 2) :
    Summable fun k => a k * wave k x := by
  obtain ⟨M, hM⟩ := ha 2
  refine Summable.of_norm_bounded (summable_sobolevWeight_neg_two.mul_left M) fun k => ?_
  rw [norm_mul, norm_wave, mul_one]
  exact le_of_weight_two k _ (hM k)

theorem RapidScalar.diff {a : ScalarMode} (ha : RapidScalar a) (j : Fin 2) : RapidScalar (diffMode j a) := by
  intro m
  obtain ⟨M, hM⟩ := ha (m + 1)
  exact ⟨2 * Real.pi * M, fun k => weight_mul_diff_le k j m _ (hM k)⟩

theorem RapidScalar.smoothModes {a : ScalarMode} (ha : RapidScalar a) : SmoothModes fun _ => a := by
  refine ⟨fun k => contDiffOn_const, fun j m T _ => ?_⟩
  obtain ⟨M, hM⟩ := ha m
  refine ⟨M, fun t _ k => le_trans ?_ (hM k)⟩
  have hw := sobolevWeight_pos k
  rw [iteratedDerivWithin_const]
  gcongr
  split_ifs <;> simp

theorem SmoothModes.diff {a : ℝ → ScalarMode} (ha : SmoothModes a) (j : Fin 2) :
    SmoothModes fun t => diffMode j (a t) := by
  refine ⟨fun k => contDiffOn_const.mul (ha.contDiffOn k), fun i m T hT => ?_⟩
  obtain ⟨M, hM⟩ := ha.bound i (m + 1) T hT
  refine ⟨2 * Real.pi * M, fun t ht k => ?_⟩
  unfold diffMode
  rw [iteratedDerivWithin_const_mul_field]
  exact weight_mul_diff_le k j m _ (hM t ht k)

theorem SmoothModes.dt {a : ℝ → ScalarMode} (ha : SmoothModes a) : SmoothModes (dtMode a) := by
  refine ⟨fun k => (ha.contDiffOn k).derivWithin (uniqueDiffOn_Ici 0) (by simp), fun i m T hT => ?_⟩
  obtain ⟨M, hM⟩ := ha.bound (i + 1) m T hT
  refine ⟨M, fun t ht k => ?_⟩
  have h := hM t ht k
  rw [iteratedDerivWithin_succ'] at h
  exact h

theorem SmoothModes.exists_bound {a : ℝ → ScalarMode} (ha : SmoothModes a) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ k, ‖a t k‖ ≤ M * sobolevWeight k ^ (-2 : ℝ) := by
  obtain ⟨M, hM⟩ := ha.bound 0 2 T hT
  exact ⟨M, fun t ht k => le_of_weight_two k _ (by simpa using hM t ht k)⟩

/-! ## The derivative in space and time -/

/-- `c ↦ (v ↦ L v * c)`, as a continuous linear map of `c`. -/
noncomputable def smulL {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] ℝ) : ℂ →L[ℝ] V →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun c => L.smulRight c
      map_add' := fun x y => by ext; simp [mul_add]
      map_smul' := fun r x => by ext; simp; ring } ‖L‖
    fun c => (ContinuousLinearMap.norm_smulRight_apply L c).le

theorem smulL_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] ℝ) (c : ℂ) (v : V) :
    smulL L c v = (L v : ℂ) * c := by
  change L v • c = _
  simp

theorem norm_smulL_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] ℝ) {c : ℂ} {r : ℝ}
    (h : ‖c‖ ≤ r) : ‖smulL L c‖ ≤ ‖L‖ * r :=
  (ContinuousLinearMap.norm_smulRight_apply L c).le.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

/-- The coordinate `j` of the space variable. -/
noncomputable def coordL (j : Fin 2) : ClayNavierStokes.Space 2 × ℝ →L[ℝ] ℝ :=
  (EuclideanSpace.proj j : ClayNavierStokes.Space 2 →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ (ClayNavierStokes.Space 2) ℝ)

/-- The time variable. -/
noncomputable def timeL : ClayNavierStokes.Space 2 × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (ClayNavierStokes.Space 2) ℝ

/-- The linear map `(e, s) ↦ ∑ j, e j * c j + s * d`, as a continuous linear function of `c j` and `d`. -/
noncomputable def gradL (c : Fin 2 → ℂ) (d : ℂ) : ClayNavierStokes.Space 2 × ℝ →L[ℝ] ℂ :=
  ∑ j : Fin 2, smulL (coordL j) (c j) + smulL timeL d

theorem gradL_apply (c : Fin 2 → ℂ) (d : ℂ) (p : ClayNavierStokes.Space 2 × ℝ) :
    gradL c d p = ∑ j : Fin 2, (p.1 j : ℂ) * c j + (p.2 : ℂ) * d := by
  simp [gradL, smulL_apply, coordL, timeL, Fin.sum_univ_two]

theorem norm_gradL_le {c : Fin 2 → ℂ} {d : ℂ} {r : Fin 2 → ℝ} {q : ℝ} (hc : ∀ j, ‖c j‖ ≤ r j) (hd : ‖d‖ ≤ q) :
    ‖gradL c d‖ ≤ ∑ j : Fin 2, ‖coordL j‖ * r j + ‖timeL‖ * q := by
  unfold gradL
  have h1 : ‖∑ j : Fin 2, smulL (coordL j) (c j)‖ ≤ ∑ j : Fin 2, ‖coordL j‖ * r j :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_smulL_le _ (hc j))
  exact (norm_add_le _ _).trans (add_le_add h1 (norm_smulL_le _ hd))

theorem hasSum_gradL {ι : Type*} {c : ι → Fin 2 → ℂ} {d : ι → ℂ} {C : Fin 2 → ℂ} {D : ℂ}
    (hc : ∀ j, HasSum (fun k => c k j) (C j)) (hd : HasSum d D) :
    HasSum (fun k => gradL (c k) (d k)) (gradL C D) := by
  unfold gradL
  exact (hasSum_sum fun j _ => (hc j).mapL (smulL (coordL j))).add (hd.mapL (smulL timeL))

theorem hasFDerivWithinAt_term {a : ℝ → ScalarMode} (ha : SmoothModes a) (k : Freq)
    {p : ClayNavierStokes.Space 2 × ℝ} (hp : 0 ≤ p.2) :
    HasFDerivWithinAt (fun q : ClayNavierStokes.Space 2 × ℝ => a q.2 k * wave k q.1)
      (gradL (fun j => diffMode j (a p.2) k * wave k p.1) (dtMode a p.2 k * wave k p.1))
      (univ ×ˢ Ici 0) p := by
  have h1 : HasDerivWithinAt (fun τ => a τ k) (dtMode a p.2 k) (Ici 0) p.2 :=
    ((ha.contDiffOn k).differentiableOn (by simp) p.2 hp).hasDerivWithinAt
  have h2 := h1.hasFDerivWithinAt.comp p (hasFDerivWithinAt_snd (𝕜 := ℝ) (s := univ ×ˢ Ici (0 : ℝ)))
    (fun q hq => hq.2)
  have h3 := (hasFDerivAt_wave k p.1).comp_hasFDerivWithinAt p
    (hasFDerivWithinAt_fst (𝕜 := ℝ) (s := (univ : Set (ClayNavierStokes.Space 2)) ×ˢ Ici (0 : ℝ)))
  refine (h2.mul h3).congr_fderiv ?_
  ext q <;> simp [gradL_apply, Fin.sum_univ_two, diffMode] <;> ring

theorem evalScalar_hasFDerivWithinAt {a : ℝ → ScalarMode} (ha : SmoothModes a)
    {p : ClayNavierStokes.Space 2 × ℝ} (hp : 0 ≤ p.2) :
    HasFDerivWithinAt (fun q : ClayNavierStokes.Space 2 × ℝ => evalScalar (a q.2) q.1)
      (gradL (fun j => evalScalar (diffMode j (a p.2)) p.1) (evalScalar (dtMode a p.2) p.1))
      (univ ×ˢ Ici 0) p := by
  have hT : 0 ≤ p.2 + 1 := by linarith
  choose M hM using fun j => (ha.diff j).exists_bound hT
  obtain ⟨N, hN⟩ := ha.dt.exists_bound hT
  have hsub : (univ : Set (ClayNavierStokes.Space 2)) ×ˢ Icc 0 (p.2 + 1) ⊆ univ ×ˢ Ici 0 :=
    prod_mono_right Icc_subset_Ici_self
  have hu : Summable fun k : Freq => ∑ j : Fin 2, ‖coordL j‖ * (M j * sobolevWeight k ^ (-2 : ℝ)) +
      ‖timeL‖ * (N * sobolevWeight k ^ (-2 : ℝ)) :=
    (summable_sum fun j _ => (summable_sobolevWeight_neg_two.mul_left (M j)).mul_left _).add
      ((summable_sobolevWeight_neg_two.mul_left N).mul_left _)
  have h := hasFDerivWithinAt_tsum_of_convex (x := p) (convex_univ.prod (convex_Icc (0 : ℝ) (p.2 + 1))) hu
    (f := fun (k : Freq) (q : ClayNavierStokes.Space 2 × ℝ) => a q.2 k * wave k q.1)
    (f' := fun k q => gradL (fun j => diffMode j (a q.2) k * wave k q.1) (dtMode a q.2 k * wave k q.1))
    (fun k q hq => (hasFDerivWithinAt_term ha k hq.2.1).mono hsub)
    (fun k q hq => norm_gradL_le
      (fun j => by rw [norm_mul, norm_wave, mul_one]; exact hM j q.2 hq.2 k)
      (by rw [norm_mul, norm_wave, mul_one]; exact hN q.2 hq.2 k))
    (fun q hq => (ha.rapid hq.2.1).summable q.1) ⟨mem_univ _, hp, by linarith⟩
  have hsum : HasSum (fun k => gradL (fun j => diffMode j (a p.2) k * wave k p.1) (dtMode a p.2 k * wave k p.1))
      (gradL (fun j => evalScalar (diffMode j (a p.2)) p.1) (evalScalar (dtMode a p.2) p.1)) :=
    hasSum_gradL (fun j => (((ha.diff j).rapid hp).summable p.1).hasSum) ((ha.dt.rapid hp).summable p.1).hasSum
  rw [hsum.tsum_eq] at h
  refine HasFDerivWithinAt.mono_of_mem_nhdsWithin h ?_
  have hopen : IsOpen {q : ClayNavierStokes.Space 2 × ℝ | q.2 < p.2 + 1} := isOpen_lt continuous_snd continuous_const
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hopen.mem_nhds (show p.2 < p.2 + 1 by linarith))] with q hq hq'
  exact ⟨mem_univ _, hq.2, le_of_lt hq'⟩

theorem evalScalar_contDiffOn_nat (n : ℕ) : ∀ {a : ℝ → ScalarMode}, SmoothModes a →
    ContDiffOn ℝ n (fun p : ClayNavierStokes.Space 2 × ℝ => evalScalar (a p.2) p.1) (univ ×ˢ Ici 0) := by
  induction n with
  | zero =>
    intro a ha
    exact contDiffOn_zero.2 fun p hp => (evalScalar_hasFDerivWithinAt ha hp.2).continuousWithinAt
  | succ n ih =>
    intro a ha
    push_cast
    refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0))).2 ⟨fun h => by simp at h, _, ?_,
        fun p hp => evalScalar_hasFDerivWithinAt ha hp.2⟩
    unfold gradL
    exact (ContDiffOn.sum fun j _ => (smulL (coordL j)).contDiff.comp_contDiffOn (ih (ha.diff j))).add
      ((smulL timeL).contDiff.comp_contDiffOn (ih ha.dt))

theorem wave_add_single (k : Freq) (x : ClayNavierStokes.Space 2) (i : Fin 2) :
    wave k (x + EuclideanSpace.single i 1) = wave k x := by
  have h : ∀ j : Fin 2, (((x + EuclideanSpace.single i (1 : ℝ)) j : ℝ) : ℂ) = (x j : ℂ) + if j = i then 1 else 0 := by
    intro j
    by_cases hj : j = i <;> simp [hj]
  unfold wave
  rw [h 0, h 1, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k i, ?_⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [if_pos rfl, if_neg (by decide)]; ring
  · rw [if_neg (by decide), if_pos rfl]; ring

theorem evalScalar_periodic (a : ScalarMode) : ClayNavierStokes.IsOnePeriodic (evalScalar a) := by
  intro x i
  unfold evalScalar
  simp only [wave_add_single]

/-- Smooth in space and time together, up to and including time 0. -/
theorem evalScalar_contDiffOn {a : ℝ → ScalarMode} (ha : SmoothModes a) :
    ContDiffOn ℝ ∞ (fun p : ClayNavierStokes.Space 2 × ℝ => evalScalar (a p.2) p.1) (univ ×ˢ Ici 0) :=
  contDiffOn_infty.2 fun n => evalScalar_contDiffOn_nat n ha

theorem evalScalar_contDiff {a : ScalarMode} (ha : RapidScalar a) : ContDiff ℝ ∞ (evalScalar a) :=
  (evalScalar_contDiffOn ha.smoothModes).comp_contDiff (f := fun x => (x, (0 : ℝ)))
    (contDiff_id.prodMk contDiff_const) fun x => ⟨mem_univ _, le_refl (0 : ℝ)⟩

theorem evalScalar_fderiv {a : ScalarMode} (ha : RapidScalar a) (x e : ClayNavierStokes.Space 2) :
    fderiv ℝ (evalScalar a) x e = ∑ j : Fin 2, (e j : ℂ) * evalScalar (diffMode j a) x := by
  have h := (evalScalar_hasFDerivWithinAt ha.smoothModes (p := (x, 0)) le_rfl).comp_hasFDerivAt
    (f := fun y => (y, (0 : ℝ))) x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (0 : ℝ) x))
    (Eventually.of_forall fun y => ⟨mem_univ _, le_refl (0 : ℝ)⟩)
  have h' : HasFDerivAt (evalScalar a) _ x := h
  rw [h'.fderiv]
  simp [gradL_apply]

theorem evalScalar_hasDerivWithinAt {a : ℝ → ScalarMode} (ha : SmoothModes a) {t : ℝ} (ht : 0 ≤ t)
    (x : ClayNavierStokes.Space 2) :
    HasDerivWithinAt (fun τ => evalScalar (a τ) x) (evalScalar (dtMode a t) x) (Ici 0) t := by
  have h := (evalScalar_hasFDerivWithinAt ha (p := (x, t)) ht).comp_hasDerivWithinAt
    (f := fun τ => (x, τ)) (s := Ici 0) t
    ((hasDerivWithinAt_const t (Ici 0) x).prodMk (hasDerivWithinAt_id t (Ici 0)))
    (fun τ hτ => ⟨mem_univ _, hτ⟩)
  refine HasDerivWithinAt.congr_deriv h ?_
  simp [gradL_apply]

end LeanBoard.NS2D
