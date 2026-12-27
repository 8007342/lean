import Mathlib
import LeanBoard.NS3D.LocalH1

/-!
# Slow flows, on the waves: the squared gradient never grows

With `G = ∑ |k|² |u(k)|²`, `L = ∑ |k|⁴ |u(k)|²` and `a = ν(2π)²`, every cut-off (Galerkin) solution satisfies
`G' ≤ -2 a L + 4π √(52 G) L`. The wave `k = 0`, the mean velocity, only shifts the phases of the others and drops out.
For the others `(∑_{k ≠ 0} |u(k)|)² ≤ 52 L`, because `∑_{k ≠ 0} |k|⁻⁴ ≤ 52`. So `G` never passes `π² ν² / 52` if it starts
below. This holds for all times and all cut-offs. Used by `SlowFlow.lean`.
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff

namespace LeanBoard.NS3D

/-! ### `∑_{k ≠ 0} |k|⁻⁴ ≤ 52`, by counting the points of the shells of cubes -/

private lemma zero_mem_freqBox3 (N : ℕ) : (0 : Freq3) ∈ freqBox3 N := by
  simp [freqBox3]

private lemma card_freqBox3 (N : ℕ) : (freqBox3 N).card = (2 * N + 1) ^ 3 := by
  rw [freqBox3, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

private lemma one_le_freqNormSq3 {k : Freq3} (hk : k ≠ 0) : 1 ≤ freqNormSq3 k := by
  have h : (0 : ℝ) < freqNormSq3 k := lt_of_le_of_ne (freqNormSq3_nonneg k) (freqNormSq3_ne_zero hk).symm
  have e : freqNormSq3 k = ((k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 : ℤ) : ℝ) := by simp [freqNormSq3]
  rw [e] at h ⊢
  exact_mod_cast h

private lemma sq_le_freqNormSq3 {N : ℕ} {k : Freq3} (hk : k ∉ freqBox3 N) : ((N : ℝ) + 1) ^ 2 ≤ freqNormSq3 k := by
  simp only [freqBox3, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hk
  obtain ⟨i, hi⟩ := hk
  have h1 : (N : ℤ) + 1 ≤ |k i| := by
    by_contra h
    exact hi (abs_le.1 (by omega))
  have h2 : ((N : ℝ) + 1) ≤ |(k i : ℝ)| := by exact_mod_cast h1
  have h3 : ((N : ℝ) + 1) ^ 2 ≤ (k i : ℝ) ^ 2 := by
    rw [← sq_abs (k i : ℝ)]
    exact pow_le_pow_left₀ (by positivity) h2 2
  refine h3.trans ?_
  unfold freqNormSq3
  have a0 := sq_nonneg (k 0 : ℝ)
  have a1 := sq_nonneg (k 1 : ℝ)
  have a2 := sq_nonneg (k 2 : ℝ)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

private lemma shell_step (N : ℕ) : ∑ k ∈ (freqBox3 (N + 1)).erase 0, (freqNormSq3 k ^ 2)⁻¹ ≤
    ∑ k ∈ (freqBox3 N).erase 0, (freqNormSq3 k ^ 2)⁻¹ + 26 / ((N : ℝ) + 1) ^ 2 := by
  have hsub : freqBox3 N ⊆ freqBox3 (N + 1) := fun k hk => by
    simp only [freqBox3, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢
    intro i
    have := hk i
    push_cast
    omega
  have hs2 : (freqBox3 N).erase 0 ⊆ (freqBox3 (N + 1)).erase 0 := Finset.erase_subset_erase _ hsub
  have hd : (freqBox3 (N + 1)).erase 0 \ (freqBox3 N).erase 0 = freqBox3 (N + 1) \ freqBox3 N := by
    ext k
    have h0 := zero_mem_freqBox3 N
    simp only [Finset.mem_sdiff, Finset.mem_erase, not_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h2, h3 h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun h => h2 (h ▸ h0), h1⟩, fun _ => h2⟩
  rw [← Finset.sum_sdiff hs2, hd, add_comm]
  refine add_le_add le_rfl ?_
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 : ∀ k ∈ freqBox3 (N + 1) \ freqBox3 N, (freqNormSq3 k ^ 2)⁻¹ ≤ (((N : ℝ) + 1) ^ 4)⁻¹ := fun k hk => by
    have h := sq_le_freqNormSq3 (Finset.mem_sdiff.1 hk).2
    refine inv_anti₀ (by positivity) ?_
    calc ((N : ℝ) + 1) ^ 4 = (((N : ℝ) + 1) ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h 2
  have hc : ((freqBox3 (N + 1) \ freqBox3 N).card : ℝ) = 24 * ((N : ℝ) + 1) ^ 2 + 2 := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), card_freqBox3, card_freqBox3]
    push_cast
    ring
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul, hc, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 1 ≤ ((N : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
  nlinarith [pow_pos hM 2, mul_le_mul_of_nonneg_right h2 (pow_pos hM 2).le]

/-- The sum of `|k|⁻⁴` over all waves but the constant one is at most 52. -/
theorem sum_inv_freqNormSq3_sq_le (N : ℕ) : ∑ k ∈ (freqBox3 N).erase 0, (freqNormSq3 k ^ 2)⁻¹ ≤ 52 := by
  have h0 : ∑ k ∈ (freqBox3 0).erase 0, (freqNormSq3 k ^ 2)⁻¹ = 0 := by
    have : (freqBox3 0).erase 0 = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (zero_mem_freqBox3 0), card_freqBox3]
      rfl
    rw [this, Finset.sum_empty]
  have h : ∀ M : ℕ, ∑ k ∈ (freqBox3 (M + 1)).erase 0, (freqNormSq3 k ^ 2)⁻¹ ≤ 52 - 26 / ((M : ℝ) + 1) := by
    intro M
    induction M with
    | zero =>
      have := shell_step 0
      rw [h0] at this
      norm_num at this ⊢
      exact this
    | succ M ih =>
      have hs := shell_step (M + 1)
      push_cast at hs ⊢
      have hp : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have h2 : 26 / ((M : ℝ) + 1 + 1) ^ 2 ≤ 26 / ((M : ℝ) + 1) - 26 / ((M : ℝ) + 1 + 1) := by
        rw [div_sub_div _ _ hp.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hp hp, mul_pos (mul_pos hp hp) hp]
      linarith
  rcases N with _ | M
  · rw [h0]
    norm_num
  · have : (0 : ℝ) ≤ 26 / ((M : ℝ) + 1) := by positivity
    linarith [h M]

/-! ### The nonlinear term against the squared gradient -/

private lemma norm_dot_le (a b : Fin 3 → ℂ) :
    ‖a 0 * b 0 + a 1 * b 1 + a 2 * b 2‖ ≤ √(vecNormSq3 a) * √(vecNormSq3 b) := by
  rw [← Real.sqrt_mul (vecNormSq3_nonneg a)]
  apply Real.le_sqrt_of_sq_le
  have h : ‖a 0 * b 0 + a 1 * b 1 + a 2 * b 2‖ ≤ ‖a 0‖ * ‖b 0‖ + ‖a 1‖ * ‖b 1‖ + ‖a 2‖ * ‖b 2‖ := by
    simpa only [norm_mul] using norm_add₃_le (a := a 0 * b 0) (b := a 1 * b 1) (c := a 2 * b 2)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  unfold vecNormSq3
  nlinarith [sq_nonneg (‖a 0‖ * ‖b 1‖ - ‖a 1‖ * ‖b 0‖), sq_nonneg (‖a 0‖ * ‖b 2‖ - ‖a 2‖ * ‖b 0‖),
    sq_nonneg (‖a 1‖ * ‖b 2‖ - ‖a 2‖ * ‖b 1‖)]

private lemma norm_vecInner3_le (a b : Fin 3 → ℂ) : ‖vecInner3 a b‖ ≤ √(vecNormSq3 a) * √(vecNormSq3 b) := by
  have h := norm_dot_le a fun i => star (b i)
  have e : vecNormSq3 (fun i => star (b i)) = vecNormSq3 b := by simp [vecNormSq3]
  rwa [e] at h

/-- One wave of the nonlinear term: the mean velocity gives no real part, the other waves are bounded one by one. -/
private lemma neg_re_advect_le {N : ℕ} {u : Mode3} (hS : SupportedIn3 N u) (hR : IsRealMode3 u) (k : Freq3) :
    -(vecInner3 (advectMode3 u u k) (u k)).re ≤ 2 * Real.pi * ∑ m ∈ (freqBox3 N).erase 0,
      √(vecNormSq3 (u m)) * (√(freqNormSq3 (k - m)) * √(vecNormSq3 (u (k - m))) * √(vecNormSq3 (u k))) := by
  let s : Freq3 → ℂ := fun m => u m 0 * ((k 0 - m 0 : ℤ) : ℂ) + u m 1 * ((k 1 - m 1 : ℤ) : ℂ) +
    u m 2 * ((k 2 - m 2 : ℤ) : ℂ)
  have ha : ∀ j, advectMode3 u u k j = (2 * Real.pi * Complex.I) * ∑ m ∈ freqBox3 N, s m * u (k - m) j := fun j => by
    unfold advectMode3
    rw [tsum_eq_sum fun m hm => by simp [hS m hm]]
  have e : vecInner3 (advectMode3 u u k) (u k) =
      ∑ m ∈ freqBox3 N, (2 * Real.pi * Complex.I) * (s m * vecInner3 (u (k - m)) (u k)) := by
    simp only [vecInner3, ha]
    generalize (2 * Real.pi * Complex.I : ℂ) = c
    rw [mul_assoc c, mul_assoc c, mul_assoc c, ← mul_add, ← mul_add, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hz : ((2 * Real.pi * Complex.I) * (s 0 * vecInner3 (u (k - 0)) (u k))).re = 0 := by
    have hu : ∀ i, (u 0 i).im = 0 := fun i => by
      have h := hR 0 i
      rw [neg_zero] at h
      exact Complex.conj_eq_iff_im.1 h.symm
    have h1 : (s 0).im = 0 := by simp [s, hu]
    have h2 : (vecInner3 (u k) (u k)).im = 0 := by
      simp only [vecInner3, Complex.star_def, Complex.mul_conj]
      norm_cast
    simp [h1, h2]
  rw [e, ← Finset.add_sum_erase _ _ (zero_mem_freqBox3 N), Complex.add_re, hz, zero_add]
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have hs : ‖s m‖ ≤ √(vecNormSq3 (u m)) * √(freqNormSq3 (k - m)) := by
    have h := norm_dot_le (u m) fun i => ((k i - m i : ℤ) : ℂ)
    have e2 : vecNormSq3 (fun i => ((k i - m i : ℤ) : ℂ)) = freqNormSq3 (k - m) := by
      simp only [vecNormSq3, freqNormSq3, Complex.norm_intCast, sq_abs, Pi.sub_apply]
    rwa [e2] at h
  have hc : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
  rw [norm_mul, hc, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ √(vecNormSq3 (u m)) * √(freqNormSq3 (k - m)) * (√(vecNormSq3 (u (k - m))) * √(vecNormSq3 (u k))) :=
        mul_le_mul hs (norm_vecInner3_le _ _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- `-Re ∑ |k|² ⟨(u·∇)u, u⟩ ≤ 2π √(52 G) L`. -/
private lemma gradient_nonlin_le {N : ℕ} {u : Mode3} (hS : SupportedIn3 N u) (hR : IsRealMode3 u) :
    -(∑ k ∈ freqBox3 N, freqNormSq3 k * (vecInner3 (advectMode3 u u k) (u k)).re) ≤
      2 * Real.pi * (√(52 * ∑ k ∈ freqBox3 N, freqNormSq3 k * vecNormSq3 (u k)) *
        ∑ k ∈ freqBox3 N, freqNormSq3 k ^ 2 * vecNormSq3 (u k)) := by
  set G := ∑ k ∈ freqBox3 N, freqNormSq3 k * vecNormSq3 (u k) with hG
  set L := ∑ k ∈ freqBox3 N, freqNormSq3 k ^ 2 * vecNormSq3 (u k) with hL
  have hq := freqNormSq3_nonneg
  have hn := fun k => vecNormSq3_nonneg (u k)
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun k _ => mul_nonneg (hq k) (hn k)
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hn k)
  -- the shifted sum of squares is at most `G`
  have hshift : ∀ m, ∑ k ∈ freqBox3 N, (√(freqNormSq3 (k - m)) * √(vecNormSq3 (u (k - m)))) ^ 2 ≤ G := fun m => by
    have h1 : ∀ k, (√(freqNormSq3 (k - m)) * √(vecNormSq3 (u (k - m)))) ^ 2 =
        freqNormSq3 (k - m) * vecNormSq3 (u (k - m)) := fun k => by
      rw [mul_pow, Real.sq_sqrt (hq _), Real.sq_sqrt (hn _)]
    simp only [h1]
    have hs : Summable fun k => freqNormSq3 k * vecNormSq3 (u k) :=
      summable_of_ne_finset_zero (s := freqBox3 N) fun k hk => by simp [hS k hk, vecNormSq3]
    have hG' : G = ∑' k, freqNormSq3 k * vecNormSq3 (u k) :=
      (tsum_eq_sum fun k hk => by simp [hS k hk, vecNormSq3]).symm
    rw [hG', ← (Equiv.subRight m).tsum_eq fun k => freqNormSq3 k * vecNormSq3 (u k)]
    exact ((Equiv.subRight m).summable_iff.2 hs).sum_le_tsum _ fun k _ => mul_nonneg (hq _) (hn _)
  have hpair : ∀ m, ∑ k ∈ freqBox3 N, (√(freqNormSq3 (k - m)) * √(vecNormSq3 (u (k - m)))) *
      (freqNormSq3 k * √(vecNormSq3 (u k))) ≤ √G * √L := fun m => by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    refine mul_le_mul (Real.sqrt_le_sqrt (hshift m)) (le_of_eq ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hn _)]
  -- the sum of the amplitudes without the mean
  have hamp : ∑ m ∈ (freqBox3 N).erase 0, √(vecNormSq3 (u m)) ≤ √52 * √L := by
    have e : ∀ m ∈ (freqBox3 N).erase 0, √(vecNormSq3 (u m)) =
        (freqNormSq3 m)⁻¹ * (freqNormSq3 m * √(vecNormSq3 (u m))) := fun m hm => by
      rw [inv_mul_cancel_left₀ (freqNormSq3_ne_zero (Finset.ne_of_mem_erase hm))]
    rw [Finset.sum_congr rfl e]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · simpa only [inv_pow] using sum_inv_freqNormSq3_sq_le N
    · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => sq_nonneg _).trans_eq ?_
      exact Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hn _)]
  calc -(∑ k ∈ freqBox3 N, freqNormSq3 k * (vecInner3 (advectMode3 u u k) (u k)).re)
      = ∑ k ∈ freqBox3 N, freqNormSq3 k * -(vecInner3 (advectMode3 u u k) (u k)).re := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ k ∈ freqBox3 N, freqNormSq3 k * (2 * Real.pi * ∑ m ∈ (freqBox3 N).erase 0,
        √(vecNormSq3 (u m)) * (√(freqNormSq3 (k - m)) * √(vecNormSq3 (u (k - m))) * √(vecNormSq3 (u k)))) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (neg_re_advect_le hS hR k) (hq k)
    _ = 2 * Real.pi * ∑ m ∈ (freqBox3 N).erase 0, √(vecNormSq3 (u m)) * ∑ k ∈ freqBox3 N,
        (√(freqNormSq3 (k - m)) * √(vecNormSq3 (u (k - m)))) * (freqNormSq3 k * √(vecNormSq3 (u k))) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 2 * Real.pi * ∑ m ∈ (freqBox3 N).erase 0, √(vecNormSq3 (u m)) * (√G * √L) := by
        gcongr with m _
        exact hpair m
    _ ≤ 2 * Real.pi * (√52 * √L * (√G * √L)) := by
        rw [← Finset.sum_mul]
        gcongr
    _ = _ := by
        rw [Real.sqrt_mul (by norm_num)]
        have := Real.mul_self_sqrt hL0
        linear_combination 2 * Real.pi * √52 * √G * this

/-! ### Bounds for all times -/

/-- **Slow flows, on the waves.** If the squared gradient starts below `π² ν² / 52`, the cut-off solutions keep an `H¹`
bound on every interval `[0, T]`, the same for every cut-off. The conclusion is the hypothesis of
`galerkin3_H2_bound_of_H1`. -/
theorem galerkin3_slow_H1_bound {nu T : ℝ} (hnu : 0 < nu) (hT : 0 ≤ T) {u₀ : Mode3} (hu₀ : MemH3 0 u₀)
    (hslow : ∀ N : ℕ, ∑ k ∈ freqBox3 N, freqNormSq3 k * vecNormSq3 (u₀ k) ≤ Real.pi ^ 2 * nu ^ 2 / 52) :
    ∃ M₁ : ℝ, ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq3 1 (u t) ≤ M₁) ∧
      (∫ t in Icc 0 T, sobolevNormSq3 2 (u t)) ≤ M₁ := by
  set B : ℝ := Real.pi ^ 2 * nu ^ 2 / 52 with hB
  have hB0 : 0 < B := by positivity
  set a : ℝ := nu * (2 * Real.pi) ^ 2 with ha_def
  have ha : 0 < a := by positivity
  have hE0 := sobolevNormSq3_nonneg 0 u₀
  set E₀ := sobolevNormSq3 0 u₀
  refine ⟨E₀ + B + (T * (2 * E₀) + 2 * (B / a)), fun N u hsol => ?_⟩
  let E : ℝ → ℝ := fun t => sobolevNormSq3 0 (u t)
  let G : ℝ → ℝ := fun t => ∑ k ∈ freqBox3 N, freqNormSq3 k * vecNormSq3 (u t k)
  let L : ℝ → ℝ := fun t => ∑ k ∈ freqBox3 N, freqNormSq3 k ^ 2 * vecNormSq3 (u t k)
  have hn := fun t k => vecNormSq3_nonneg (u t k)
  have hG0 : ∀ t, 0 ≤ G t := fun t => Finset.sum_nonneg fun k _ => mul_nonneg (freqNormSq3_nonneg k) (hn t k)
  have hL0 : ∀ t, 0 ≤ L t := fun t => Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hn t k)
  have hGL : ∀ t, G t ≤ L t := fun t => Finset.sum_le_sum fun k _ => by
    refine mul_le_mul_of_nonneg_right ?_ (hn t k)
    by_cases hk : k = 0
    · simp [hk, freqNormSq3]
    · nlinarith [one_le_freqNormSq3 hk]
  -- the energy does not grow
  have hEder : ∀ t, 0 ≤ t → HasDerivWithinAt E (-(2 * a) * G t) (Ici 0) t := fun t ht => by
    obtain ⟨hS, hR, hD⟩ := hsol.1 t ht
    have hc := galerkin3_energy_cancel N hS hS hR hR hD hD
    rw [Complex.re_sum, Finset.sum_congr rfl fun k hk => by rw [vecInner3_galerkin _ _ hD hk]] at hc
    refine ((galerkin3_weighted_hasDerivWithinAt hsol (fun _ => 1) ht).congr
      (fun τ hτ => ?_) ?_).congr_deriv ?_
    · simp only [E, sobolevNormSq3_eq_sum (hsol.1 τ hτ).1, Real.rpow_zero]
    · simp only [E, sobolevNormSq3_eq_sum hS, Real.rpow_zero]
    · simp only [one_mul]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc, mul_zero, sub_zero]
  have hEanti : AntitoneOn E (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (fun t ht => (hEder t ht).continuousWithinAt)
      (fun t ht => (hEder t (interior_subset ht)).mono interior_subset)
      fun t _ => mul_nonpos_of_nonpos_of_nonneg (by linarith) (hG0 t)
  have hEle : ∀ t, 0 ≤ t → E t ≤ E₀ := fun t ht =>
    (hEanti self_mem_Ici ht ht).trans (galerkin3_sobolevNormSq3_zero_le hsol hu₀)
  -- the squared gradient
  have hGder : ∀ t, 0 ≤ t → ∃ d, HasDerivWithinAt G d (Ici 0) t ∧
      d ≤ -(2 * a) * L t + 4 * Real.pi * (√(52 * G t) * L t) := fun t ht => by
    obtain ⟨hS, hR, -⟩ := hsol.1 t ht
    refine ⟨_, galerkin3_weighted_hasDerivWithinAt hsol freqNormSq3 ht, ?_⟩
    have h := gradient_nonlin_le hS hR
    have e : ∑ k ∈ freqBox3 N, freqNormSq3 k * (-(2 * a) * (freqNormSq3 k * vecNormSq3 (u t k)) -
        2 * (vecInner3 (advectMode3 (u t) (u t) k) (u t k)).re) = -(2 * a) * L t +
        2 * -(∑ k ∈ freqBox3 N, freqNormSq3 k * (vecInner3 (advectMode3 (u t) (u t) k) (u t k)).re) := by
      simp only [L]
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    linarith
  choose! d hd hdle using hGder
  have hdB : ∀ t, 0 ≤ t → G t ≤ B → d t ≤ -a * L t := fun t ht hGt => by
    have h1 : √(52 * G t) ≤ Real.pi * nu := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [hB, le_div_iff₀ (by norm_num)] at hGt
      linarith
    have h2 : 4 * Real.pi * (√(52 * G t) * L t) ≤ 4 * Real.pi * (Real.pi * nu * L t) := by
      have := hL0 t
      gcongr
    have h3 : 4 * Real.pi * (Real.pi * nu * L t) = a * L t := by rw [ha_def]; ring
    linarith [hdle t ht]
  have hGc : ContinuousOn G (Ici 0) := fun t ht => (hd t ht).continuousWithinAt
  have hG00 : G 0 ≤ B := by
    refine le_trans (le_of_eq ?_) (hslow N)
    exact Finset.sum_congr rfl fun k hk => by rw [hsol.2.1, truncBox3, if_pos hk]
  -- at the first time at which `G = B` it would have to fall
  have hGle : ∀ t ∈ Icc 0 T, G t ≤ B :=
    image_le_of_deriv_right_lt_deriv_boundary' (hGc.mono Icc_subset_Ici_self)
      (fun t ht => (hd t ht.1).mono (Ici_subset_Ici.2 ht.1)) hG00 continuousOn_const
      (fun t _ => hasDerivWithinAt_const t _ B) fun t ht hGt => by
        have h1 := hdB t ht.1 hGt.le
        have h2 : 0 < a * L t := mul_pos ha (hB0.trans_le (hGt ▸ hGL t))
        linarith
  have hLc : ContinuousOn L (Ici 0) := fun t ht =>
    (galerkin3_weighted_hasDerivWithinAt hsol (fun k => freqNormSq3 k ^ 2) ht).continuousWithinAt
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  have hLi : IntervalIntegrable L volume 0 T := (hLc.mono hsub).intervalIntegrable_of_Icc hT
  -- so friction wins on the whole interval, and the integral of `L` is bounded
  have hI := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT (hGc.mono hsub)
    (fun t ht => (hd t ht.1.le).mono fun x hx => ht.1.le.trans (le_of_lt hx))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 (hLi.const_mul (-a)))
    fun t ht => hdB t ht.1.le (hGle t (Ioo_subset_Icc_self ht))
  rw [intervalIntegral.integral_const_mul] at hI
  have hIL : ∫ t in (0 : ℝ)..T, L t ≤ B / a := by
    rw [le_div_iff₀ ha]
    linarith [hG0 T]
  have hIL0 : 0 ≤ B / a := by positivity
  have hX : ∀ t, 0 ≤ t → sobolevNormSq3 1 (u t) = E t + G t := fun t ht => by
    have hS := (hsol.1 t ht).1
    simp only [E, G, sobolevNormSq3_eq_sum hS, Real.rpow_zero, Real.rpow_one, one_mul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [sobolevWeight3]; ring
  have hY : ∀ t, 0 ≤ t → sobolevNormSq3 2 (u t) ≤ 2 * E₀ + 2 * L t := fun t ht => by
    have hS := (hsol.1 t ht).1
    have h1 : sobolevNormSq3 2 (u t) ≤ 2 * E t + 2 * L t := by
      simp only [E, L, sobolevNormSq3_eq_sum hS, Real.rpow_zero, Real.rpow_two, one_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have h2 : sobolevWeight3 k ^ 2 ≤ 2 + 2 * freqNormSq3 k ^ 2 := by
        unfold sobolevWeight3
        nlinarith [sq_nonneg (freqNormSq3 k - 1)]
      linarith [mul_le_mul_of_nonneg_right h2 (hn t k)]
    linarith [hEle t ht]
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [hX t ht.1]
    have : 0 ≤ T * (2 * E₀) := by positivity
    linarith [hEle t ht.1, hGle t ht]
  · have hYi : IntervalIntegrable (fun t => sobolevNormSq3 2 (u t)) volume 0 T :=
      ((galerkin3_sobolevNormSq3_continuousOn hsol 2).mono hsub).intervalIntegrable_of_Icc hT
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
    have h1 := intervalIntegral.integral_mono_on hT hYi
      (intervalIntegrable_const.add (hLi.const_mul 2)) fun t ht => hY t ht.1
    rw [intervalIntegral.integral_add intervalIntegrable_const (hLi.const_mul 2), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul] at h1
    linarith

end LeanBoard.NS3D
