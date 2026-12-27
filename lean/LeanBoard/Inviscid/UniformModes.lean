import LeanBoard.Euler2D.Local
import LeanBoard.Inviscid.Parseval

/-!
# `V3`: one time and one bound in every `H^m` for all viscosities

`NS3D/Compactness.lean` gives a smooth solution for each viscosity `ν ≥ 0`, with bounds that may depend on `ν`. Here the
bounds are proved again for the solution itself. For the waves in the box `[-N, N]³` the energy estimate of
`Euler2D/Local.lean` holds up to an error that comes from the waves outside. The error goes to 0 as `N` grows, and
nothing else in the estimate depends on `ν`. Plan: `plan/ns-after-bkm.md`.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff Laplacian

namespace LeanBoard.Inviscid

/-! ### The waves in a box -/

section Trunc

variable {v : Mode3}

private lemma trunc_mem {N : ℕ} {k : Freq3} (hk : k ∈ freqBox3 N) : truncBox3 N v k = v k := by simp [truncBox3, hk]
private lemma trunc_not_mem {N : ℕ} {k : Freq3} (hk : k ∉ freqBox3 N) : truncBox3 N v k = 0 := by simp [truncBox3, hk]

private lemma trunc_supp (N : ℕ) (v : Mode3) : SupportedIn3 N (truncBox3 N v) := fun _ hk => trunc_not_mem hk

private lemma trunc_rapid (N : ℕ) (v : Mode3) : RapidDecay3 (truncBox3 N v) := fun _ =>
  memH3_of_supportedIn3 (trunc_supp N v) _

private lemma trunc_real (N : ℕ) (h : IsRealMode3 v) : IsRealMode3 (truncBox3 N v) := fun k i => by
  by_cases hk : k ∈ freqBox3 N
  · rw [trunc_mem hk, trunc_mem (neg_mem_freqBox3.2 hk), h]
  · rw [trunc_not_mem hk, trunc_not_mem (fun h => hk (neg_mem_freqBox3.1 h))]
    simp

private lemma trunc_div (N : ℕ) (h : IsDivFreeMode3 v) : IsDivFreeMode3 (truncBox3 N v) := fun k => by
  by_cases hk : k ∈ freqBox3 N
  · rw [trunc_mem hk, h]
  · simp [trunc_not_mem hk]

private lemma trunc_sum (N m : ℕ) (v : Mode3) : sobolevNormSq3 (m : ℝ) (truncBox3 N v) =
    ∑ k ∈ freqBox3 N, sobolevWeight3 k ^ m * vecNormSq3 (v k) := by
  rw [sobolevNormSq3_eq_sum (trunc_supp N v)]
  exact Finset.sum_congr rfl fun k hk => by rw [trunc_mem hk, Real.rpow_natCast]

private lemma trunc_le (N : ℕ) {m : ℕ} (hv : MemH3 (m : ℝ) v) :
    sobolevNormSq3 (m : ℝ) (truncBox3 N v) ≤ sobolevNormSq3 (m : ℝ) v := by
  rw [trunc_sum]
  simp only [← Real.rpow_natCast]
  exact hv.sum_le_tsum _ fun k _ => sobolev_term3_nonneg _ v k

private lemma weight_of_not_mem {N : ℕ} {k : Freq3} (hk : k ∉ freqBox3 N) : (N : ℝ) + 1 ≤ sobolevWeight3 k := by
  simp only [freqBox3, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hk
  obtain ⟨i, hi⟩ := hk
  have h1 : (N : ℤ) + 1 ≤ k i ^ 2 := by
    rcases not_and_or.1 hi with h | h
    · nlinarith
    · nlinarith
  have h2 : (N : ℝ) + 1 ≤ (k i : ℝ) ^ 2 := by exact_mod_cast h1
  unfold sobolevWeight3 freqNormSq3
  fin_cases i
  · change (N : ℝ) + 1 ≤ (k 0 : ℝ) ^ 2 at h2
    nlinarith [sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
  · change (N : ℝ) + 1 ≤ (k 1 : ℝ) ^ 2 at h2
    nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 2 : ℝ)]
  · change (N : ℝ) + 1 ≤ (k 2 : ℝ) ^ 2 at h2
    nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]

/-- The waves outside the box are small, if one more derivative is bounded. -/
private lemma tail_le (hv : RapidDecay3 v) (N m : ℕ) {q : Mode3} (hq : ∀ k ∈ freqBox3 N, q k = 0)
    (hq' : ∀ k, vecNormSq3 (q k) ≤ vecNormSq3 (v k)) :
    sobolevNormSq3 (m : ℝ) q ≤ sobolevNormSq3 ((m + 1 : ℕ) : ℝ) v * ((N : ℝ) + 1)⁻¹ := by
  have hle : ∀ k, sobolevWeight3 k ^ (m : ℝ) * vecNormSq3 (q k) ≤
      sobolevWeight3 k ^ ((m + 1 : ℕ) : ℝ) * vecNormSq3 (v k) * ((N : ℝ) + 1)⁻¹ := fun k => by
    have hw := sobolevWeight3_pos k
    have h0 := vecNormSq3_nonneg (v k)
    by_cases hk : k ∈ freqBox3 N
    · rw [hq k hk]
      have : vecNormSq3 (0 : Fin 3 → ℂ) = 0 := by simp [vecNormSq3]
      rw [this, mul_zero]
      positivity
    · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), Real.rpow_natCast, Real.rpow_natCast]
      calc sobolevWeight3 k ^ m * vecNormSq3 (q k) * ((N : ℝ) + 1) ≤
            sobolevWeight3 k ^ m * vecNormSq3 (v k) * sobolevWeight3 k := by
            gcongr
            exacts [hq' k, weight_of_not_mem hk]
        _ = _ := by ring
  have hs := (hv (m + 1)).mul_right ((N : ℝ) + 1)⁻¹
  have hm : MemH3 (m : ℝ) q := .of_nonneg_of_le (sobolev_term3_nonneg _ q) hle hs
  exact (hm.tsum_le_tsum hle hs).trans_eq tsum_mul_right

/-- A bound for all boxes is a bound for the whole flow. -/
private lemma le_of_trunc_le {m : ℕ} {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L))
    (h : ∀ᶠ N in atTop, sobolevNormSq3 (m : ℝ) (truncBox3 N v) ≤ f N) : sobolevNormSq3 (m : ℝ) v ≤ L := by
  refine Real.tsum_le_of_sum_le (sobolev_term3_nonneg _ v) fun s => ge_of_tendsto hf ?_
  have hbox : ∀ᶠ N : ℕ in atTop, s ⊆ freqBox3 N := by
    refine eventually_atTop.2 ⟨s.sup fun k => ∑ i, (k i).natAbs, fun N hN k hk => ?_⟩
    have h1 : ∑ i, (k i).natAbs ≤ N := (Finset.le_sup (f := fun k : Freq3 => ∑ i, (k i).natAbs) hk).trans hN
    simp only [freqBox3, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have h2 : (k i).natAbs ≤ N :=
      (Finset.single_le_sum (f := fun i => (k i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h1
    omega
  filter_upwards [h, hbox] with N h1 h2
  refine le_trans ?_ h1
  rw [trunc_sum]
  simp only [Real.rpow_natCast]
  exact Finset.sum_le_sum_of_subset_of_nonneg h2 fun k _ _ =>
    mul_nonneg (pow_nonneg (sobolevWeight3_pos k).le _) (vecNormSq3_nonneg _)

end Trunc

/-! ### The error of the transport term -/

private lemma adv_summable {u w : Mode3} (hu : RapidDecay3 u) (hw : RapidDecay3 w) (k : Freq3) (j : Fin 3) :
    Summable fun m : Freq3 => (u m 0 * ((k 0 - m 0 : ℤ) : ℂ) + u m 1 * ((k 1 - m 1 : ℤ) : ℂ) +
      u m 2 * ((k 2 - m 2 : ℤ) : ℂ)) * w (k - m) j := by
  have hu' := rapidScalar_of_rapidDecay hu
  have hw' := rapidScalar_of_rapidDecay hw j
  have h := ((summable_conv3_term (hu' 0) (hw'.diff 0) k).add (summable_conv3_term (hu' 1) (hw'.diff 1) k)).add
    (summable_conv3_term (hu' 2) (hw'.diff 2) k)
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  refine (summable_mul_left_iff hc).1 (h.congr fun m => ?_)
  simp only [diffMode3, Pi.sub_apply]
  ring

/-- The transport of the whole flow minus the transport of its waves in the box. -/
private lemma adv_split {v a : Mode3} (hv : RapidDecay3 v) (ha : RapidDecay3 a) :
    advectMode3 v v - advectMode3 a a = advectMode3 (v - a) v - advectMode3 a (a - v) := by
  funext k j
  have h1 := adv_summable hv hv k j
  have h2 := adv_summable ha ha k j
  have h3 := adv_summable (rapidDecay_sub hv ha) hv k j
  have h4 := adv_summable ha (rapidDecay_sub ha hv) k j
  simp only [Pi.sub_apply, advectMode3] at h3 h4 ⊢
  rw [← mul_sub, ← mul_sub, ← h1.tsum_sub h2, ← h3.tsum_sub h4]
  congr 1
  exact tsum_congr fun m => by ring

private lemma sub_trunc (N : ℕ) (v : Mode3) : (∀ k ∈ freqBox3 N, (v - truncBox3 N v) k = 0) ∧
    (∀ k ∈ freqBox3 N, (truncBox3 N v - v) k = 0) ∧
    (∀ k, vecNormSq3 ((v - truncBox3 N v) k) ≤ vecNormSq3 (v k)) ∧
    ∀ k, vecNormSq3 ((truncBox3 N v - v) k) ≤ vecNormSq3 (v k) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k => ?_, fun k => ?_⟩
  · rw [Pi.sub_apply, trunc_mem hk, sub_self]
  · rw [Pi.sub_apply, trunc_mem hk, sub_self]
  · by_cases hk : k ∈ freqBox3 N
    · rw [Pi.sub_apply, trunc_mem hk, sub_self]
      simpa [vecNormSq3] using vecNormSq3_nonneg (v k)
    · rw [Pi.sub_apply, trunc_not_mem hk, sub_zero]
  · by_cases hk : k ∈ freqBox3 N
    · rw [Pi.sub_apply, trunc_mem hk, sub_self]
      simpa [vecNormSq3] using vecNormSq3_nonneg (v k)
    · rw [Pi.sub_apply, trunc_not_mem hk, zero_sub]
      simp [vecNormSq3]

private lemma adv_error (m : ℕ) (hm : 3 ≤ m) : ∃ C : ℝ, 0 < C ∧ ∀ (v : Mode3) (K : ℝ), RapidDecay3 v →
    sobolevNormSq3 ((m + 2 : ℕ) : ℝ) v ≤ K → ∀ N : ℕ,
    MemH3 (m : ℝ) (advectMode3 v v - advectMode3 (truncBox3 N v) (truncBox3 N v)) ∧
    sobolevNormSq3 (m : ℝ) (advectMode3 v v - advectMode3 (truncBox3 N v) (truncBox3 N v)) ≤
      C * K ^ 2 * ((N : ℝ) + 1)⁻¹ := by
  obtain ⟨C, hC, h⟩ := advectMode3_tame_bound m (by omega)
  refine ⟨8 * C, by positivity, fun v K hv hK N => ?_⟩
  set a := truncBox3 N v with ha
  have hra : RapidDecay3 a := trunc_rapid N v
  have hq := rapidDecay_sub hv hra
  have hq' := rapidDecay_sub hra hv
  obtain ⟨t1, t2, t3, t4⟩ := sub_trunc N v
  have cast : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [cast] at h
  have hK1 : sobolevNormSq3 ((m + 1 : ℕ) : ℝ) v ≤ K :=
    (sobolevNormSq3_mono (Nat.cast_le.2 (by omega)) (hv (m + 2))).trans hK
  have hK0 : 0 ≤ K := (sobolevNormSq3_nonneg _ _).trans hK1
  have hKa : sobolevNormSq3 ((m + 1 : ℕ) : ℝ) a ≤ K := (trunc_le N (hv (m + 1))).trans hK1
  have hN : 0 ≤ ((N : ℝ) + 1)⁻¹ := by positivity
  have b1 : sobolevNormSq3 ((m + 1 : ℕ) : ℝ) (v - a) ≤ K * ((N : ℝ) + 1)⁻¹ :=
    (tail_le hv N (m + 1) t1 t3).trans (mul_le_mul_of_nonneg_right hK hN)
  have b2 : sobolevNormSq3 ((m + 1 : ℕ) : ℝ) (a - v) ≤ K * ((N : ℝ) + 1)⁻¹ :=
    (tail_le hv N (m + 1) t2 t4).trans (mul_le_mul_of_nonneg_right hK hN)
  -- the tame bound with all norms replaced by the largest one
  have tame : ∀ u w : Mode3, RapidDecay3 u → RapidDecay3 w → MemH3 (m : ℝ) (advectMode3 u w) ∧
      sobolevNormSq3 (m : ℝ) (advectMode3 u w) ≤
        2 * C * (sobolevNormSq3 ((m + 1 : ℕ) : ℝ) u * sobolevNormSq3 ((m + 1 : ℕ) : ℝ) w) := fun u w hu hw => by
    obtain ⟨g1, g2⟩ := h u w (hu _) (hw _)
    refine ⟨g1, g2.trans ?_⟩
    have c1 : sobolevNormSq3 2 u ≤ sobolevNormSq3 ((m + 1 : ℕ) : ℝ) u :=
      sobolevNormSq3_mono (by exact_mod_cast (by omega : 2 ≤ m + 1)) (hu _)
    have c2 : sobolevNormSq3 (m : ℝ) u ≤ sobolevNormSq3 ((m + 1 : ℕ) : ℝ) u :=
      sobolevNormSq3_mono (Nat.cast_le.2 (by omega)) (hu _)
    have c3 : sobolevNormSq3 3 w ≤ sobolevNormSq3 ((m + 1 : ℕ) : ℝ) w :=
      sobolevNormSq3_mono (by exact_mod_cast (by omega : 3 ≤ m + 1)) (hw _)
    have n0 := sobolevNormSq3_nonneg ((m + 1 : ℕ) : ℝ) u
    have n1 := sobolevNormSq3_nonneg ((m + 1 : ℕ) : ℝ) w
    have n3 := sobolevNormSq3_nonneg 3 w
    have d1 := mul_le_mul_of_nonneg_right c1 n1
    have d2 := mul_le_mul c2 c3 n3 n0
    nlinarith
  obtain ⟨e1, e2⟩ := tame (v - a) v hq hv
  obtain ⟨f1, f2⟩ := tame a (a - v) hra hq'
  rw [adv_split hv hra]
  obtain ⟨g1, g2⟩ := sobolev_sub e1 f1
  refine ⟨g1, g2.trans ?_⟩
  have k1 := mul_le_mul b1 hK1 (sobolevNormSq3_nonneg _ _) (by positivity)
  have k2 := mul_le_mul hKa b2 (sobolevNormSq3_nonneg _ _) hK0
  have k3 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ 2 * C)
  have k4 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ 2 * C)
  linarith

/-! ### The growth of the waves in the box -/

private lemma young (x y : Fin 3 → ℂ) {s : ℝ} (hs : 0 < s) :
    -2 * (vecInner3 x y).re ≤ s * vecNormSq3 y + s⁻¹ * vecNormSq3 x := by
  have h : ∀ i, -2 * (x i * star (y i)).re ≤ s * ‖y i‖ ^ 2 + s⁻¹ * ‖x i‖ ^ 2 := fun i => by
    have e : s * ‖y i‖ ^ 2 + s⁻¹ * ‖x i‖ ^ 2 - -2 * (x i * star (y i)).re = s⁻¹ * ‖x i + (s : ℂ) * y i‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      field_simp
      ring
    have : 0 ≤ s⁻¹ * ‖x i + (s : ℂ) * y i‖ ^ 2 := by positivity
    linarith
  simp only [vecInner3, vecNormSq3, Complex.add_re]
  linarith [h 0, h 1, h 2]

/-- The equation for the modes on `[0, T]`, as `diagonal_limit_modes3_of_Hm` gives it. -/
private def Solves (nu T : ℝ) (v : ℝ → Mode3) : Prop :=
  (∀ t ∈ Icc 0 T, RapidDecay3 (v t) ∧ IsRealMode3 (v t) ∧ IsDivFreeMode3 (v t)) ∧
  ∀ t ∈ Icc 0 T, ∀ k : Freq3, ∀ i : Fin 3, HasDerivWithinAt (fun τ => v τ k i)
    ((nu : ℂ) * laplacianMode3 (v t) k i - lerayMode3 (advectMode3 (v t) (v t)) k i) (Icc 0 T) t

/-- The `H^m` norm of the waves in the box grows at most like `√(H³) · H^m`, up to an error that goes to 0. The constant
`C` does not depend on the viscosity. -/
private lemma growth (m : ℕ) (hm : 3 ≤ m) : ∃ C : ℝ, 0 < C ∧ ∀ (nu T K : ℝ) (v : ℝ → Mode3), 0 ≤ nu → Solves nu T v →
    (∀ t ∈ Icc 0 T, sobolevNormSq3 ((m + 2 : ℕ) : ℝ) (v t) ≤ K) →
    ∃ δ : ℕ → ℝ, (∀ N, 0 ≤ δ N) ∧ Tendsto δ atTop (𝓝 0) ∧ ∀ N, ∀ t ∈ Icc 0 T, ∃ d,
      HasDerivWithinAt (fun τ => sobolevNormSq3 (m : ℝ) (truncBox3 N (v τ))) d (Icc 0 T) t ∧
      d ≤ C * √(sobolevNormSq3 3 (truncBox3 N (v t))) * sobolevNormSq3 (m : ℝ) (truncBox3 N (v t)) + δ N := by
  obtain ⟨C, hC, h⟩ := Euler2D.galerkin3_nonlin_Hm m hm
  obtain ⟨C', hC', herr⟩ := adv_error m hm
  refine ⟨2 * C, by positivity, fun nu T K v hnu hv hK => ?_⟩
  let s : ℕ → ℝ := fun N => √(((N : ℝ) + 1)⁻¹)
  have hs : ∀ N, 0 < s N := fun N => Real.sqrt_pos.2 (by positivity)
  have hs2 : ∀ N, s N ^ 2 = ((N : ℝ) + 1)⁻¹ := fun N => Real.sq_sqrt (by positivity)
  refine ⟨fun N => s N * (|K| + C' * K ^ 2), fun N => mul_nonneg (hs N).le (by positivity), ?_, fun N t ht => ?_⟩
  · have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto s atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      rwa [Real.sqrt_zero] at this
    have h3 := h2.mul_const (|K| + C' * K ^ 2)
    rwa [zero_mul] at h3
  obtain ⟨hR, hreal, hdiv⟩ := hv.1 t ht
  set a := truncBox3 N (v t) with ha
  set E := advectMode3 (v t) (v t) - advectMode3 a a with hE
  have hd := HasDerivWithinAt.fun_sum (u := freqBox3 N) fun k _ =>
    (hasDerivWithinAt_vecNormSq3 (f := fun τ => v τ k) fun i => hv.2 t ht k i).const_mul (sobolevWeight3 k ^ m)
  refine ⟨_, hd.congr (fun τ _ => trunc_sum N m (v τ)) (trunc_sum N m (v t)), ?_⟩
  -- friction helps; the transport is the one of the box and an error
  have hone : ∀ k ∈ freqBox3 N, sobolevWeight3 k ^ m * (2 * (vecInner3 (fun i => (nu : ℂ) * laplacianMode3 (v t) k i -
      lerayMode3 (advectMode3 (v t) (v t)) k i) (v t k)).re) ≤
      -2 * ((sobolevWeight3 k : ℂ) ^ m * vecInner3 (advectMode3 a a k) (a k)).re +
        (s N * (sobolevWeight3 k ^ (m : ℝ) * vecNormSq3 (v t k)) +
          (s N)⁻¹ * (sobolevWeight3 k ^ (m : ℝ) * vecNormSq3 (E k))) := fun k hk => by
    have e1 : vecInner3 (fun i => (nu : ℂ) * laplacianMode3 (v t) k i - lerayMode3 (advectMode3 (v t) (v t)) k i)
        (v t k) = ((-(nu * (2 * Real.pi) ^ 2 * freqNormSq3 k * vecNormSq3 (v t k)) : ℝ) : ℂ) -
          vecInner3 (lerayMode3 (advectMode3 (v t) (v t)) k) (v t k) := by
      have h0 := Complex.mul_conj' (v t k 0)
      have h1 := Complex.mul_conj' (v t k 1)
      have h2 := Complex.mul_conj' (v t k 2)
      simp only [vecInner3, laplacianMode3, vecNormSq3, Complex.star_def]
      push_cast
      linear_combination (-(nu : ℂ) * (2 * Real.pi) ^ 2 * freqNormSq3 k) * (h0 + h1 + h2)
    have e2 : vecInner3 (lerayMode3 (advectMode3 (v t) (v t)) k) (v t k) =
        vecInner3 (advectMode3 (v t) (v t) k) (v t k) := vecInner3_lerayAt3 k _ _ (hdiv k)
    have e3 : vecInner3 (advectMode3 (v t) (v t) k) (v t k) =
        vecInner3 (advectMode3 a a k) (v t k) + vecInner3 (E k) (v t k) := by
      simp only [vecInner3, hE, Pi.sub_apply]
      ring
    have e4 : a k = v t k := trunc_mem hk
    rw [e1, e2, e3, e4, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re, Complex.add_re,
      Real.rpow_natCast]
    have hw := pow_pos (sobolevWeight3_pos k) m
    have h5 := mul_le_mul_of_nonneg_left (young (E k) (v t k) (hs N)) hw.le
    have h6 : 0 ≤ sobolevWeight3 k ^ m * (nu * (2 * Real.pi) ^ 2 * freqNormSq3 k * vecNormSq3 (v t k)) := by
      have := freqNormSq3_nonneg k
      have := vecNormSq3_nonneg (v t k)
      positivity
    linarith
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := (abs_le.1 (h N a (trunc_supp N _) (trunc_real N hreal) (trunc_div N hdiv))).1
  rw [Complex.re_sum] at h1
  obtain ⟨hEm, hEle⟩ := herr (v t) K hR (hK t ht) N
  have h2 : ∑ k ∈ freqBox3 N, sobolevWeight3 k ^ (m : ℝ) * vecNormSq3 (v t k) ≤ |K| :=
    ((hR m).sum_le_tsum _ fun k _ => sobolev_term3_nonneg _ _ k).trans
      ((sobolevNormSq3_mono (Nat.cast_le.2 (by omega)) (hR (m + 2))).trans ((hK t ht).trans (le_abs_self K)))
  have h3 : ∑ k ∈ freqBox3 N, sobolevWeight3 k ^ (m : ℝ) * vecNormSq3 (E k) ≤ C' * K ^ 2 * s N ^ 2 := by
    rw [hs2]
    exact (hEm.sum_le_tsum _ fun k _ => sobolev_term3_nonneg _ _ k).trans hEle
  have h4 := mul_le_mul_of_nonneg_left h2 (hs N).le
  have h5 := mul_le_mul_of_nonneg_left h3 (inv_pos.2 (hs N)).le
  have h6 : (s N)⁻¹ * (C' * K ^ 2 * s N ^ 2) = s N * (C' * K ^ 2) := by
    have := (hs N).ne'
    field_simp
  rw [h6] at h5
  linarith

/-! ### Two comparison lemmas -/

private lemma barrier {T K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hT : K * T ≤ (1 + A)⁻¹ / 2) {y : ℝ → ℝ} (hy : ∀ t, 0 ≤ y t)
    (hy0 : y 0 ≤ A) (hd : ∀ t ∈ Icc 0 T, ∃ d, HasDerivWithinAt y d (Icc 0 T) t ∧ d ≤ K * (1 + y t) ^ 2) :
    ∀ t ∈ Icc 0 T, y t ≤ 2 * (1 + A) := by
  intro t ht
  choose! d hd1 hd2 using hd
  have hp : ∀ t, 0 < 1 + y t := fun t => by linarith [hy t]
  have hder : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => (1 + y s)⁻¹ + K * s)
      (-d s / (1 + y s) ^ 2 + K * 1) (Icc 0 T) s := fun s hs =>
    (((hd1 s hs).const_add 1).fun_inv (hp s).ne').add ((hasDerivWithinAt_id s _).const_mul K)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (fun s hs => (hder s hs).continuousWithinAt)
    (fun s hs => (hder s (interior_subset hs)).mono interior_subset) fun s hs => by
      have h1 := hd2 s (interior_subset hs)
      have h2 : d s / (1 + y s) ^ 2 ≤ K := (div_le_iff₀ (pow_pos (hp s) 2)).2 h1
      rw [neg_div]
      linarith
  have h1 := hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [mul_zero, add_zero] at h1
  have h2 : (1 + A)⁻¹ ≤ (1 + y 0)⁻¹ := inv_anti₀ (hp 0) (by linarith)
  have h3 : K * t ≤ K * T := mul_le_mul_of_nonneg_left ht.2 hK
  have h4 : (2 * (1 + A))⁻¹ ≤ (1 + y t)⁻¹ := by
    rw [mul_inv]
    linarith
  linarith [(inv_le_inv₀ (by positivity) (hp t)).1 h4]

private lemma gronwall {T G δ : ℝ} (hG : 0 ≤ G) (hδ : 0 ≤ δ) {y : ℝ → ℝ}
    (hd : ∀ t ∈ Icc 0 T, ∃ d, HasDerivWithinAt y d (Icc 0 T) t ∧ d ≤ G * y t + δ) :
    ∀ t ∈ Icc 0 T, y t ≤ (y 0 + δ * t) * Real.exp (G * t) := by
  intro t ht
  choose! d hd1 hd2 using hd
  have hder : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => Real.exp (-G * s) * y s - δ * s)
      (Real.exp (-G * s) * (-G * 1) * y s + Real.exp (-G * s) * d s - δ * 1) (Icc 0 T) s := fun s hs =>
    ((((hasDerivWithinAt_id s _).const_mul (-G)).exp).mul (hd1 s hs)).sub ((hasDerivWithinAt_id s _).const_mul δ)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (fun s hs => (hder s hs).continuousWithinAt)
    (fun s hs => (hder s (interior_subset hs)).mono interior_subset) fun s hs => by
      have hs' := interior_subset hs
      have h1 : Real.exp (-G * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs'.1])
      have h2 := mul_le_mul_of_nonneg_left (hd2 s hs') (Real.exp_pos (-G * s)).le
      have h3 := mul_le_mul_of_nonneg_right h1 hδ
      linarith
  have h1 := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [mul_zero, Real.exp_zero, one_mul, sub_zero] at h1
  have h2 : Real.exp (-G * t) * Real.exp (G * t) = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 := mul_le_mul_of_nonneg_right (by linarith : Real.exp (-G * t) * y t ≤ y 0 + δ * t) (Real.exp_pos (G * t)).le
  calc y t = Real.exp (-G * t) * y t * Real.exp (G * t) := by linear_combination -(y t) * h2
    _ ≤ _ := h3

/-! ### The theorem -/

/-- `reconstruct_solution3`, with the velocity named: it is the series of the modes. -/
theorem reconstruct_solution3_eval {nu T : ℝ} (hT : 0 < T) {u₀ : Space 3 → Space 3} {m₀ : Mode3}
    (hm₀ : ∀ x, evalMode3 m₀ x = u₀ x) {vHat : ℝ → Mode3}
    (hv_reg : ∀ t ∈ Icc 0 T, RapidDecay3 (vHat t) ∧ IsRealMode3 (vHat t) ∧ IsDivFreeMode3 (vHat t))
    (hv_init : vHat 0 = m₀) (hV : ∀ i, SmoothModes3 T fun t k => vHat t k i)
    (hv_ode : ∀ t ∈ Icc 0 T, ∀ k : Freq3, ∀ i : Fin 3, HasDerivWithinAt (fun τ => vHat τ k i)
      ((nu : ℂ) * laplacianMode3 (vHat t) k i - lerayMode3 (advectMode3 (vHat t) (vHat t)) k i) (Icc 0 T) t) :
    LocalNavierStokesPeriodic nu T u₀ (fun x t => evalMode3 (vHat t) x)
      fun x t => (evalScalar3 (pressureMode3 (vHat t)) x).re := by
  have hR : ∀ t ∈ Icc 0 T, ∀ i, RapidScalar3 fun k => vHat t k i := fun t ht i => (hV i).rapid ht
  have hP := smoothModes3_pressureMode3 hT hV
  refine ⟨fun x t ht => ?_, fun x t ht => divergence_evalMode3 (hR t ht) (hv_reg t ht).2.2 x, fun x => ?_,
    (contDiffOn_evalMode3 hT hV).congr fun _ _ => rfl, (contDiffOn_re_evalScalar3 hT hP).congr fun _ _ => rfl,
    fun t _ x i => evalMode3_periodic (vHat t) x i,
    fun t _ x i => congrArg Complex.re (evalScalar3_periodic (pressureMode3 (vHat t)) x i)⟩
  · rw [(evalMode3_hasDerivWithinAt hT hV ht x).derivWithin (uniqueDiffOn_Icc hT t ht)]
    ext i
    have h := congrArg Complex.re (evalScalar3_equation hT hV ht (hv_ode t ht) x i)
    rw [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
      evalScalar3_convAdvect3 (hR t ht) (hv_reg t ht).2.1, ← evalMode3_laplacian (hR t ht),
      ← evalScalar3_fderiv_single (hP.rapid ht), ← fderiv_re_evalScalar3 (hP.rapid ht), ← gradient3_apply] at h
    exact h
  · change evalMode3 (vHat 0) x = u₀ x
    rw [hv_init, hm₀]

/-- **V3.** Uniform-in-`nu` local 3D existence with uniform `H^m` bounds: for every smooth 1-periodic divergence-free
start `u₀` in space, there is one positive time `T > 0` and one sequence of bounds `M : ℕ → ℝ` (independent of `nu`)
such that for every `nu ≥ 0` there is a smooth periodic solution `(v, p)` on `[0, T]` given by Fourier modes `vHat`
satisfying `sobolevNormSq3 m (vHat t) ≤ M m`. -/
theorem uniform_local_modes3 {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∃ (T : ℝ) (M : ℕ → ℝ), 0 < T ∧ (∀ m, 0 ≤ M m) ∧ ∀ (nu : ℝ), 0 ≤ nu →
      ∃ (vHat : ℝ → Mode3) (v : Space 3 → ℝ → Space 3) (p : Space 3 → ℝ → ℝ),
        LocalNavierStokesPeriodic nu T u₀ v p ∧
        (∀ t ∈ Icc 0 T, RapidDecay3 (vHat t) ∧ IsRealMode3 (vHat t)) ∧
        (∀ x, ∀ t ∈ Icc 0 T, v x t = evalMode3 (vHat t) x) ∧
        (∀ m : ℕ, ∀ t ∈ Icc 0 T, MemH3 (m : ℝ) (vHat t) ∧ sobolevNormSq3 (m : ℝ) (vHat t) ≤ M m) := by
  obtain ⟨m₀, -, hdec, hreal, hdiv, heval⟩ := initial_data_to_modes3_coeff hu₀
  set A := sobolevNormSq3 3 m₀ with hAdef
  have hA : 0 ≤ A := sobolevNormSq3_nonneg _ _
  obtain ⟨T₀, hT₀, hgal⟩ := Euler2D.galerkin3_Hm_local A
  choose C hC hgrow using fun m : ℕ => growth (max m 3) (le_max_right _ _)
  set K := C 3 + 1 with hKdef
  have hKpos : 0 < K := by linarith [hC 3]
  set T := min T₀ ((1 + A)⁻¹ / 2 / K) with hTdef
  have hT : 0 < T := lt_min hT₀ (by positivity)
  have hKT : K * T ≤ (1 + A)⁻¹ / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hKpos).1 (min_le_right _ _)
  let G : ℕ → ℝ := fun m => C m * √(2 * (1 + A))
  have hG : ∀ m, 0 ≤ G m := fun m => mul_nonneg (hC m).le (Real.sqrt_nonneg _)
  refine ⟨T, fun m => sobolevNormSq3 ((max m 3 : ℕ) : ℝ) m₀ * Real.exp (G m * T), hT,
    fun m => mul_nonneg (sobolevNormSq3_nonneg _ _) (Real.exp_pos _).le, fun nu hnu => ?_⟩
  obtain ⟨vHat, hv_reg, hv_init, hv_smooth, hv_dt, hv_ode⟩ := diagonal_limit_modes3_of_Hm hnu hT hdec hreal hdiv
    fun m => (hgal m₀ hdec le_rfl m).imp fun M hM N u hu t ht => hM nu N u hnu hu t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have hV : ∀ i, SmoothModes3 T fun t k => vHat t k i := smoothModes3_of_sobolev hv_smooth hv_dt
  refine ⟨vHat, _, _, reconstruct_solution3_eval hT heval hv_reg hv_init hV hv_ode,
    fun t ht => ⟨(hv_reg t ht).1, (hv_reg t ht).2.1⟩, fun _ _ _ => rfl, fun m t ht => ⟨(hv_reg t ht).1 m, ?_⟩⟩
  -- bounds that may depend on `nu`, only for the error
  have hbd : ∀ m : ℕ, ∃ K : ℝ, ∀ t ∈ Icc 0 T, sobolevNormSq3 (m : ℝ) (vHat t) ≤ K := fun m => by
    obtain ⟨M, hM⟩ := hv_dt 0 m
    exact ⟨M, fun t ht => by simpa using (hM t ht).2⟩
  -- first `H³`
  have h3 : ∀ᶠ N in atTop, ∀ t ∈ Icc 0 T, sobolevNormSq3 3 (truncBox3 N (vHat t)) ≤ 2 * (1 + A) := by
    obtain ⟨K₃, hK₃⟩ := hbd (3 + 2)
    obtain ⟨δ, hδ0, hδ, hd⟩ := hgrow 3 nu T K₃ vHat hnu ⟨hv_reg, hv_ode⟩ hK₃
    filter_upwards [hδ.eventually_le_const one_pos] with N hN
    refine barrier hKpos.le hA hKT (fun t => sobolevNormSq3_nonneg _ _) ?_ fun t ht => ?_
    · rw [hv_init]
      exact_mod_cast trunc_le N (hdec 3)
    · obtain ⟨d, d1, d2⟩ := hd N t ht
      norm_num at d1 d2
      refine ⟨d, d1, d2.trans ?_⟩
      have hy := sobolevNormSq3_nonneg 3 (truncBox3 N (vHat t))
      generalize sobolevNormSq3 3 (truncBox3 N (vHat t)) = y at hy ⊢
      have hs : √y ≤ 1 + y := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      have h1 : √y * y ≤ (1 + y) * (1 + y) := mul_le_mul hs (by linarith) hy (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (hC 3).le
      have h3 : 1 ≤ (1 + y) ^ 2 := by nlinarith
      rw [hKdef]
      nlinarith
  -- then every `H^m`
  obtain ⟨Kₘ, hKₘ⟩ := hbd (max m 3 + 2)
  obtain ⟨δ, hδ0, hδ, hd⟩ := hgrow m nu T Kₘ vHat hnu ⟨hv_reg, hv_ode⟩ hKₘ
  refine (sobolevNormSq3_mono (Nat.cast_le.2 (le_max_left m 3)) ((hv_reg t ht).1 _)).trans ?_
  have hlim : Tendsto (fun N => (sobolevNormSq3 ((max m 3 : ℕ) : ℝ) m₀ + δ N * T) * Real.exp (G m * T)) atTop
      (𝓝 (sobolevNormSq3 ((max m 3 : ℕ) : ℝ) m₀ * Real.exp (G m * T))) := by
    simpa using ((hδ.mul_const T).const_add (sobolevNormSq3 ((max m 3 : ℕ) : ℝ) m₀)).mul_const (Real.exp (G m * T))
  refine le_of_trunc_le hlim ?_
  filter_upwards [h3] with N hN
  refine (gronwall (hG m) (hδ0 N) (y := fun τ => sobolevNormSq3 ((max m 3 : ℕ) : ℝ) (truncBox3 N (vHat τ)))
    (fun s hs => ?_) t ht).trans ?_
  · obtain ⟨d, d1, d2⟩ := hd N s hs
    refine ⟨d, d1, d2.trans ?_⟩
    have h1 : √(sobolevNormSq3 3 (truncBox3 N (vHat s))) ≤ √(2 * (1 + A)) := Real.sqrt_le_sqrt (hN s hs)
    have h2 := mul_le_mul_of_nonneg_left h1 (hC m).le
    linarith [mul_le_mul_of_nonneg_right h2 (sobolevNormSq3_nonneg ((max m 3 : ℕ) : ℝ) (truncBox3 N (vHat s)))]
  · have h1 : sobolevNormSq3 ((max m 3 : ℕ) : ℝ) (truncBox3 N (vHat 0)) ≤ sobolevNormSq3 ((max m 3 : ℕ) : ℝ) m₀ := by
      rw [hv_init]
      exact trunc_le N (hdec _)
    have h2 := mul_le_mul_of_nonneg_left ht.2 (hδ0 N)
    have h3 := mul_le_mul_of_nonneg_left ht.2 (hG m)
    have h4 : 0 ≤ sobolevNormSq3 ((max m 3 : ℕ) : ℝ) m₀ := sobolevNormSq3_nonneg _ _
    have h5 := mul_nonneg (hδ0 N) hT.le
    exact mul_le_mul (add_le_add h1 h2) (Real.exp_le_exp.2 h3) (Real.exp_pos _).le (by linarith)

end LeanBoard.Inviscid
