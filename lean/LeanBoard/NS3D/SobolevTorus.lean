import Mathlib
import LeanBoard.NS3D.Defs

/-!
# M3: 3D Fourier-Sobolev embeddings & tame Moser product bound on `𝕋³`

Proves `summable_sobolevWeight3_neg_two`, `l1_le_H2_3d`, and `advectMode3_tame_bound`
word-for-word from `LeanBoard/Drafts/NSNext.lean` (`plan/ns-next.md`).
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian ENNReal

namespace LeanBoard.NS3D

/-! ## M3a: 3D lattice summability `∑_{k ∈ ℤ³} (1 + |k|²)^{-2} < ∞` -/

theorem summable_int_one_add_sq_rpow : Summable fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) := by
  have h := ((Real.summable_one_div_int_add_rpow (1 / 2) (4 / 3)).2 (by norm_num)).mul_left (2 ^ (2 / 3 : ℝ))
  refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (by positivity) _) (fun n => ?_) h
  have hn : (n : ℝ) + 1 / 2 ≠ 0 := by
    intro h0
    have h1 : (2 * n + 1 : ℝ) = 0 := by linarith
    have h2 : 2 * n + 1 = 0 := by exact_mod_cast h1
    omega
  have habs_pos : 0 < |(n : ℝ) + 1 / 2| := abs_pos.mpr hn
  have hsq : |(n : ℝ) + 1 / 2| ^ 2 ≤ 2 * (1 + (n : ℝ) ^ 2) := by
    rw [sq_abs]
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hpow : (2 * (1 + (n : ℝ) ^ 2)) ^ (-(2 / 3 : ℝ)) ≤ (|(n : ℝ) + 1 / 2| ^ 2) ^ (-(2 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by norm_num)
  have hlhs : (2 * (1 + (n : ℝ) ^ 2)) ^ (-(2 / 3 : ℝ)) =
      (2 ^ (2 / 3 : ℝ))⁻¹ * (1 + (n : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_neg (by norm_num)]
  have hrhs : (|(n : ℝ) + 1 / 2| ^ 2) ^ (-(2 / 3 : ℝ)) = 1 / |(n : ℝ) + 1 / 2| ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul habs_pos.le]
    norm_num
    rw [Real.rpow_neg habs_pos.le, one_div]
  rw [hlhs, hrhs] at hpow
  have h2pos : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
  calc (1 + (n : ℝ) ^ 2) ^ (-(2 / 3 : ℝ))
      = 2 ^ (2 / 3 : ℝ) * ((2 ^ (2 / 3 : ℝ))⁻¹ * (1 + (n : ℝ) ^ 2) ^ (-(2 / 3 : ℝ))) := by
          rw [← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul]
    _ ≤ 2 ^ (2 / 3 : ℝ) * (1 / |(n : ℝ) + 1 / 2| ^ (4 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow h2pos.le

/-- **M3a:** 3D lattice summability: `∑_{k ∈ ℤ³} (1 + |k|²)^{-2} < ∞` (since `2 * 2 = 4 > 3`). -/
theorem summable_sobolevWeight3_neg_two :
    Summable fun k : Freq3 => sobolevWeight3 k ^ (-2 : ℝ) := by
  let f : ℤ → ℝ≥0∞ := fun n => ENNReal.ofReal ((1 + (n : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)))
  have hf_ne : (∑' n : ℤ, f n) ≠ ⊤ := summable_int_one_add_sq_rpow.tsum_ofReal_ne_top
  let e : Freq3 ≃ ℤ × (ℤ × ℤ) :=
    { toFun := fun k => (k 0, (k 1, k 2))
      invFun := fun p i => match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
      left_inv := fun k => by ext i; fin_cases i <;> rfl
      right_inv := fun p => rfl }
  have hprod : (∑' k : Freq3, f (k 0) * (f (k 1) * f (k 2))) ≠ ⊤ := by
    have heq : (∑' k : Freq3, f (k 0) * (f (k 1) * f (k 2))) =
        (∑' n : ℤ, f n) * ((∑' n : ℤ, f n) * (∑' n : ℤ, f n)) := by
      calc ∑' k : Freq3, f (k 0) * (f (k 1) * f (k 2))
          = ∑' p : ℤ × (ℤ × ℤ), f p.1 * (f p.2.1 * f p.2.2) :=
            e.tsum_eq fun p => f p.1 * (f p.2.1 * f p.2.2)
        _ = ∑' a : ℤ, ∑' q : ℤ × ℤ, f a * (f q.1 * f q.2) := tsum_prod'
        _ = ∑' a : ℤ, f a * ∑' q : ℤ × ℤ, f q.1 * f q.2 :=
            tsum_congr fun a => ENNReal.tsum_mul_left
        _ = (∑' a : ℤ, f a) * ∑' q : ℤ × ℤ, f q.1 * f q.2 := ENNReal.tsum_mul_right
        _ = (∑' a : ℤ, f a) * ∑' b : ℤ, ∑' c : ℤ, f b * f c := by rw [tsum_prod']
        _ = (∑' a : ℤ, f a) * ∑' b : ℤ, f b * ∑' c : ℤ, f c := by
            congr 1; exact tsum_congr fun b => ENNReal.tsum_mul_left
        _ = (∑' n : ℤ, f n) * ((∑' n : ℤ, f n) * (∑' n : ℤ, f n)) := by
            rw [ENNReal.tsum_mul_right]
    rw [heq]
    exact ENNReal.mul_ne_top hf_ne (ENNReal.mul_ne_top hf_ne hf_ne)
  have hle : (∑' k : Freq3, ENNReal.ofReal (sobolevWeight3 k ^ (-2 : ℝ))) ≤
      ∑' k : Freq3, f (k 0) * (f (k 1) * f (k 2)) := by
    refine tsum_le_tsum fun k => ?_
    have ha : 0 ≤ (k 0 : ℝ) ^ 2 := sq_nonneg _
    have hb : 0 ≤ (k 1 : ℝ) ^ 2 := sq_nonneg _
    have hc : 0 ≤ (k 2 : ℝ) ^ 2 := sq_nonneg _
    have hcube : (1 + (k 0 : ℝ) ^ 2) * ((1 + (k 1 : ℝ) ^ 2) * (1 + (k 2 : ℝ) ^ 2)) ≤
        sobolevWeight3 k ^ 3 := by
      unfold sobolevWeight3 freqNormSq3
      rw [pow_three]
      have h0 : 1 + (k 0 : ℝ) ^ 2 ≤ 1 + ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2) := by linarith
      have h1 : 1 + (k 1 : ℝ) ^ 2 ≤ 1 + ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2) := by linarith
      have h2 : 1 + (k 2 : ℝ) ^ 2 ≤ 1 + ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2) := by linarith
      gcongr
    have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) hcube (show (-(2 / 3 : ℝ)) ≤ 0 by norm_num)
    have hlhs : (sobolevWeight3 k ^ 3) ^ (-(2 / 3 : ℝ)) = sobolevWeight3 k ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sobolevWeight3_pos k).le]
      norm_num
    have hrhs : ((1 + (k 0 : ℝ) ^ 2) * ((1 + (k 1 : ℝ) ^ 2) * (1 + (k 2 : ℝ) ^ 2))) ^ (-(2 / 3 : ℝ)) =
        (1 + (k 0 : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) *
          ((1 + (k 1 : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) * (1 + (k 2 : ℝ) ^ 2) ^ (-(2 / 3 : ℝ))) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    rw [hlhs, hrhs] at hrpow
    have hmul : ENNReal.ofReal ((1 + (k 0 : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) *
        ((1 + (k 1 : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) * (1 + (k 2 : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)))) =
        f (k 0) * (f (k 1) * f (k 2)) := by
      simp only [f]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    exact (ENNReal.ofReal_le_ofReal hrpow).trans_eq hmul
  refine (ENNReal.summable_toReal (ne_top_of_le_ne_top hprod hle)).congr fun k => ?_
  exact ENNReal.toReal_ofReal (Real.rpow_nonneg (sobolevWeight3_pos k).le _)

/-! ## `ℝ≥0∞` Cauchy–Schwarz, Young's inequality, and 3D Sobolev norms -/

private lemma ennreal_two_mul_le (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to NNReal using ha
  lift b to NNReal using hb
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b)]

private lemma ennreal_add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
    _ ≤ a ^ 2 + b ^ 2 + (a ^ 2 + b ^ 2) := by gcongr; exact ennreal_two_mul_le a b
    _ = _ := by ring

private lemma ennreal_tsum_mul_sq_le {ι : Type*} (f h : ι → ℝ≥0∞) :
    (∑' i, f i * h i) ^ 2 ≤ (∑' i, f i) * ∑' i, f i * h i ^ 2 := by
  have h1 : 2 * (∑' i, f i * h i) ^ 2 ≤ 2 * ((∑' i, f i) * ∑' i, f i * h i ^ 2) := by
    calc 2 * (∑' i, f i * h i) ^ 2 = ∑' i, ∑' j, f i * f j * (2 * (h i * h j)) := by
          rw [sq, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun i => ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun j => by ring
      _ ≤ ∑' i, ∑' j, (f j * (f i * h i ^ 2) + f i * (f j * h j ^ 2)) := by
          refine tsum_le_tsum fun i => tsum_le_tsum fun j => ?_
          calc f i * f j * (2 * (h i * h j)) ≤ f i * f j * (h i ^ 2 + h j ^ 2) := by
                gcongr; exact ennreal_two_mul_le _ _
            _ = _ := by ring
      _ = 2 * ((∑' i, f i) * ∑' i, f i * h i ^ 2) := by
          simp_rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
          rw [ENNReal.tsum_mul_left]
          ring
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h1

private lemma ennreal_young {G : Type*} [AddCommGroup G] (f g : G → ℝ≥0∞) :
    ∑' k, (∑' m, f m * g (k - m)) ^ 2 ≤ (∑' m, f m) ^ 2 * ∑' k, g k ^ 2 := by
  calc ∑' k, (∑' m, f m * g (k - m)) ^ 2
      ≤ ∑' k, (∑' m, f m) * ∑' m, f m * g (k - m) ^ 2 :=
        tsum_le_tsum fun k => ennreal_tsum_mul_sq_le f fun m => g (k - m)
    _ = (∑' m, f m) * ∑' m, f m * ∑' k, g k ^ 2 := by
        rw [ENNReal.tsum_mul_left, tsum_comm]
        congr 1
        refine tsum_congr fun m => ?_
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact (Equiv.subRight m).tsum_eq fun k => g k ^ 2
    _ = _ := by rw [ENNReal.tsum_mul_right]; ring

private lemma ennreal_conv_comm {G : Type*} [AddCommGroup G] (f g : G → ℝ≥0∞) (k : G) :
    ∑' m, f m * g (k - m) = ∑' m, g m * f (k - m) := by
  rw [← (Equiv.subLeft k).tsum_eq]
  exact tsum_congr fun m => by simp [mul_comm]

noncomputable def eJ3 (k : Freq3) : ℝ≥0∞ := ENNReal.ofReal √(sobolevWeight3 k)
noncomputable def eA3 (u : Mode3) (k : Freq3) : ℝ≥0∞ := ENNReal.ofReal √(vecNormSq3 (u k))

lemma eJ3_sq (k : Freq3) : eJ3 k ^ 2 = ENNReal.ofReal (sobolevWeight3 k) := by
  rw [eJ3, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (sobolevWeight3_pos k).le]

lemma eA3_sq (u : Mode3) (k : Freq3) : eA3 u k ^ 2 = ENNReal.ofReal (vecNormSq3 (u k)) := by
  rw [eA3, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (vecNormSq3_nonneg _)]

lemma eJ3_ne_zero (k : Freq3) : eJ3 k ≠ 0 := by
  rw [eJ3, Ne, ENNReal.ofReal_eq_zero, not_le]
  exact Real.sqrt_pos.2 (sobolevWeight3_pos k)

lemma eJ3_ne_top (k : Freq3) : eJ3 k ≠ ⊤ := ENNReal.ofReal_ne_top

lemma ofReal_sobolev_term3 (n : ℕ) (u : Mode3) (k : Freq3) :
    ENNReal.ofReal (sobolevWeight3 k ^ (n : ℝ) * vecNormSq3 (u k)) = (eJ3 k ^ n * eA3 u k) ^ 2 := by
  rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, eJ3_sq, eA3_sq, Real.rpow_natCast,
    ENNReal.ofReal_mul (pow_nonneg (sobolevWeight3_pos k).le _), ENNReal.ofReal_pow (sobolevWeight3_pos k).le]

lemma tsum_eJ3_eA3 {s : ℝ} (n : ℕ) (hs : s = n) {u : Mode3} (hu : MemH3 s u) :
    ∑' k, (eJ3 k ^ n * eA3 u k) ^ 2 = ENNReal.ofReal (sobolevNormSq3 s u) := by
  subst hs
  rw [sobolevNormSq3, ENNReal.ofReal_tsum_of_nonneg (sobolev_term3_nonneg _ u) hu]
  exact tsum_congr fun k => (ofReal_sobolev_term3 n u k).symm

lemma memH3_of_tsum_ne_top (n : ℕ) {u : Mode3} (h : ∑' k, (eJ3 k ^ n * eA3 u k) ^ 2 ≠ ⊤) :
    MemH3 (n : ℝ) u := by
  refine (ENNReal.summable_toReal h).congr fun k => ?_
  rw [← ofReal_sobolev_term3, ENNReal.toReal_ofReal (sobolev_term3_nonneg _ u k)]

theorem MemH3.mono {s t : ℝ} (hst : s ≤ t) {u : Mode3} (hu : MemH3 t u) : MemH3 s u :=
  Summable.of_nonneg_of_le (sobolev_term3_nonneg s u) (fun k => mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_sobolevWeight3 k) hst) (vecNormSq3_nonneg _)) hu

noncomputable def eK3 : ℝ≥0∞ := ∑' k : Freq3, (eJ3 k ^ 4)⁻¹

lemma eK3_ne_top : eK3 ≠ ⊤ := by
  have h : eK3 = ∑' k : Freq3, ENNReal.ofReal (sobolevWeight3 k ^ (-2 : ℝ)) := by
    refine tsum_congr fun k => ?_
    have hw := sobolevWeight3_pos k
    rw [show 4 = 2 * 2 from rfl, pow_mul, eJ3_sq, Real.rpow_neg hw.le, Real.rpow_two,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hw.le]
  rw [h]
  exact summable_sobolevWeight3_neg_two.tsum_ofReal_ne_top

lemma ennreal_l1_le3 (g : Freq3 → ℝ≥0∞) : (∑' k, g k) ^ 2 ≤ eK3 * ∑' k, (eJ3 k ^ 2 * g k) ^ 2 := by
  have h := ennreal_tsum_mul_sq_le (fun k : Freq3 => (eJ3 k ^ 4)⁻¹) fun k => eJ3 k ^ 4 * g k
  have hc : ∀ k, (eJ3 k ^ 4)⁻¹ * eJ3 k ^ 4 = 1 := fun k =>
    ENNReal.inv_mul_cancel (pow_ne_zero _ (eJ3_ne_zero k)) (ENNReal.pow_ne_top (eJ3_ne_top k))
  have h1 : ∀ k, (eJ3 k ^ 4)⁻¹ * (eJ3 k ^ 4 * g k) = g k := fun k => by rw [← mul_assoc, hc, one_mul]
  have h2 : ∀ k, (eJ3 k ^ 4)⁻¹ * (eJ3 k ^ 4 * g k) ^ 2 = (eJ3 k ^ 2 * g k) ^ 2 := fun k => by
    calc _ = ((eJ3 k ^ 4)⁻¹ * eJ3 k ^ 4) * (eJ3 k ^ 2 * g k) ^ 2 := by ring
      _ = _ := by rw [hc, one_mul]
  simp only [h1, h2] at h
  exact h

lemma tsum_eA3_sq_le {u : Mode3} (hu : MemH3 2 u) :
    (∑' k, eA3 u k) ^ 2 ≤ eK3 * ENNReal.ofReal (sobolevNormSq3 2 u) := by
  rw [← tsum_eJ3_eA3 2 (by norm_num) hu]
  exact ennreal_l1_le3 _

lemma tsum_eA3_ne_top {u : Mode3} (hu : MemH3 2 u) : ∑' k, eA3 u k ≠ ⊤ := by
  intro h
  have := tsum_eA3_sq_le hu
  rw [h] at this
  exact ENNReal.mul_ne_top eK3_ne_top ENNReal.ofReal_ne_top (top_le_iff.1 (by simpa using this))

theorem summable_sqrt_vecNormSq3 {u : Mode3} (hu : MemH3 2 u) :
    Summable fun k : Freq3 => √(vecNormSq3 (u k)) := by
  refine (ENNReal.summable_toReal (tsum_eA3_ne_top hu)).congr fun k => ?_
  rw [eA3, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

theorem exists_l1_le_H2_3d : ∃ C : ℝ, 0 < C ∧ ∀ u : Mode3, MemH3 2 u →
    (∑' k : Freq3, √(vecNormSq3 (u k))) ^ 2 ≤ C * sobolevNormSq3 2 u := by
  refine ⟨eK3.toReal + 1, by positivity, fun u hu => ?_⟩
  have hs := sobolevNormSq3_nonneg 2 u
  have h := tsum_eA3_sq_le hu
  have h0 : ∑' k, eA3 u k = ENNReal.ofReal (∑' k : Freq3, √(vecNormSq3 (u k))) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun k => Real.sqrt_nonneg _) (summable_sqrt_vecNormSq3 hu)).symm
  rw [h0, ← ENNReal.ofReal_pow (tsum_nonneg fun k => Real.sqrt_nonneg _), ← ENNReal.ofReal_toReal eK3_ne_top,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  linarith

/-- **M3b:** `H²(𝕋³)` embeds into `ℓ¹(ℤ³)` Fourier coefficients. -/
theorem l1_le_H2_3d {u : Mode3} (hu : MemH3 2 u) :
    ∃ C : ℝ, 0 < C ∧ (∑' k : Freq3, Real.sqrt (vecNormSq3 (u k))) ^ 2 ≤ C * sobolevNormSq3 2 u := by
  obtain ⟨C, hC, h⟩ := exists_l1_le_H2_3d
  exact ⟨C, hC, h u hu⟩

/-! ## M3c: Tame Moser product estimate on `H^r(𝕋³)` for `r ≥ 2` -/

private lemma eJ3_le (k m : Freq3) : eJ3 k ≤ 2 * (eJ3 m + eJ3 (k - m)) := by
  have h : √(sobolevWeight3 k) ≤ 2 * (√(sobolevWeight3 m) + √(sobolevWeight3 (k - m))) := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 := Real.sq_sqrt (sobolevWeight3_pos m).le
    have h2 := Real.sq_sqrt (sobolevWeight3_pos (k - m)).le
    have h3 : sobolevWeight3 k ≤ 2 * (sobolevWeight3 m + sobolevWeight3 (k - m)) := by
      simp only [sobolevWeight3, freqNormSq3, Pi.sub_apply, Int.cast_sub]
      nlinarith [sq_nonneg ((k 0 : ℝ) - 2 * m 0), sq_nonneg ((k 1 : ℝ) - 2 * m 1),
        sq_nonneg ((k 2 : ℝ) - 2 * m 2)]
    have h4 : 0 ≤ √(sobolevWeight3 m) * √(sobolevWeight3 (k - m)) := by positivity
    nlinarith [sobolevWeight3_pos m, sobolevWeight3_pos (k - m)]
  unfold eJ3
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal h

private lemma ennreal_add_pow_le (a b : ℝ≥0∞) (r : ℕ) : (a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ r ≤ (2 * b) ^ r := by rw [two_mul]; gcongr
      _ = 2 ^ r * b ^ r := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact le_add_self
  · calc (a + b) ^ r ≤ (2 * a) ^ r := by rw [two_mul]; gcongr
      _ = 2 ^ r * a ^ r := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact le_self_add

private lemma eJ3_pow_le (r : ℕ) (k m : Freq3) : eJ3 k ^ r ≤ 4 ^ r * (eJ3 m ^ r + eJ3 (k - m) ^ r) := by
  calc eJ3 k ^ r ≤ (2 * (eJ3 m + eJ3 (k - m))) ^ r := by gcongr; exact eJ3_le k m
    _ = 2 ^ r * (eJ3 m + eJ3 (k - m)) ^ r := mul_pow _ _ _
    _ ≤ 2 ^ r * (2 ^ r * (eJ3 m ^ r + eJ3 (k - m) ^ r)) := by gcongr; exact ennreal_add_pow_le _ _ r
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

private lemma enorm_apply_le_eA3 (w : Mode3) (n : Freq3) (j : Fin 3) : ‖w n j‖ₑ ≤ eA3 w n := by
  rw [← ofReal_norm, eA3]
  apply ENNReal.ofReal_le_ofReal
  apply Real.le_sqrt_of_sq_le
  unfold vecNormSq3
  fin_cases j
  · change ‖w n 0‖ ^ 2 ≤ _; linarith [sq_nonneg ‖w n 1‖, sq_nonneg ‖w n 2‖]
  · change ‖w n 1‖ ^ 2 ≤ _; linarith [sq_nonneg ‖w n 0‖, sq_nonneg ‖w n 2‖]
  · change ‖w n 2‖ ^ 2 ≤ _; linarith [sq_nonneg ‖w n 0‖, sq_nonneg ‖w n 1‖]

private lemma enorm_int_le_eJ3 (n : Freq3) (j : Fin 3) : ‖((n j : ℤ) : ℂ)‖ₑ ≤ eJ3 n := by
  rw [← ofReal_norm, eJ3]
  apply ENNReal.ofReal_le_ofReal
  apply Real.le_sqrt_of_sq_le
  rw [Complex.norm_intCast, sq_abs]
  unfold sobolevWeight3 freqNormSq3
  fin_cases j
  · change (n 0 : ℝ) ^ 2 ≤ _; nlinarith [sq_nonneg (n 1 : ℝ), sq_nonneg (n 2 : ℝ)]
  · change (n 1 : ℝ) ^ 2 ≤ _; nlinarith [sq_nonneg (n 0 : ℝ), sq_nonneg (n 2 : ℝ)]
  · change (n 2 : ℝ) ^ 2 ≤ _; nlinarith [sq_nonneg (n 0 : ℝ), sq_nonneg (n 1 : ℝ)]

private noncomputable def eP3 : ℝ≥0∞ := ‖(2 * Real.pi * Complex.I : ℂ)‖ₑ * 3

private lemma enorm_advectMode3_le (u w : Mode3) (k : Freq3) (j : Fin 3) :
    ‖advectMode3 u w k j‖ₑ ≤ eP3 * ∑' m, eA3 u m * (eJ3 (k - m) * eA3 w (k - m)) := by
  unfold advectMode3 eP3
  rw [eNorm_mul, mul_assoc ‖(2 * Real.pi * Complex.I : ℂ)‖ₑ]
  gcongr
  refine le_trans eNorm_tsum_le_tsum_eNorm ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun m => ?_
  have h1 : ‖u m 0 * ((k 0 - m 0 : ℤ) : ℂ) + u m 1 * ((k 1 - m 1 : ℤ) : ℂ) +
      u m 2 * ((k 2 - m 2 : ℤ) : ℂ)‖ₑ ≤
      eA3 u m * eJ3 (k - m) + eA3 u m * eJ3 (k - m) + eA3 u m * eJ3 (k - m) := by
    refine le_trans (eNorm_add_le _ _) (add_le_add (le_trans (eNorm_add_le _ _) ?_) ?_)
    · rw [eNorm_mul, eNorm_mul]
      exact add_le_add (mul_le_mul' (enorm_apply_le_eA3 u m 0) (enorm_int_le_eJ3 (k - m) 0))
        (mul_le_mul' (enorm_apply_le_eA3 u m 1) (enorm_int_le_eJ3 (k - m) 1))
    · rw [eNorm_mul]
      exact mul_le_mul' (enorm_apply_le_eA3 u m 2) (enorm_int_le_eJ3 (k - m) 2)
  rw [eNorm_mul]
  refine (mul_le_mul' h1 (enorm_apply_le_eA3 w (k - m) j)).trans_eq ?_
  ring

private lemma eA3_sq_eq (u : Mode3) (k : Freq3) :
    eA3 u k ^ 2 = ‖u k 0‖ₑ ^ 2 + ‖u k 1‖ₑ ^ 2 + ‖u k 2‖ₑ ^ 2 := by
  rw [eA3_sq, vecNormSq3, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm]

private lemma weighted_conv_le3 (r : ℕ) (a b : Freq3 → ℝ≥0∞) :
    ∑' k, (eJ3 k ^ r * ∑' m, a m * b (k - m)) ^ 2 ≤ (4 ^ r) ^ 2 * 2 *
      ((∑' k, b k) ^ 2 * ∑' k, (eJ3 k ^ r * a k) ^ 2 + (∑' k, a k) ^ 2 * ∑' k, (eJ3 k ^ r * b k) ^ 2) := by
  have hk : ∀ k, (eJ3 k ^ r * ∑' m, a m * b (k - m)) ^ 2 ≤ (4 ^ r) ^ 2 * 2 *
      ((∑' m, b m * (eJ3 (k - m) ^ r * a (k - m))) ^ 2 + (∑' m, a m * (eJ3 (k - m) ^ r * b (k - m))) ^ 2) := by
    intro k
    have h1 : eJ3 k ^ r * ∑' m, a m * b (k - m) ≤ 4 ^ r *
        (∑' m, b m * (eJ3 (k - m) ^ r * a (k - m)) + ∑' m, a m * (eJ3 (k - m) ^ r * b (k - m))) := by
      rw [ennreal_conv_comm b (fun n => eJ3 n ^ r * a n) k, ← tsum_add, ← ENNReal.tsum_mul_left,
        ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun m => ?_
      calc eJ3 k ^ r * (a m * b (k - m)) ≤ 4 ^ r * (eJ3 m ^ r + eJ3 (k - m) ^ r) * (a m * b (k - m)) := by
            gcongr; exact eJ3_pow_le r k m
        _ = _ := by ring
    calc _ ≤ _ := pow_le_pow_left h1 2
      _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        gcongr
        exact ennreal_add_sq_le _ _
  refine (tsum_le_tsum hk).trans ?_
  rw [ENNReal.tsum_mul_left, tsum_add]
  gcongr
  · exact ennreal_young b fun n => eJ3 n ^ r * a n
  · exact ennreal_young a fun n => eJ3 n ^ r * b n

/-- **M3c:** 3D tame Moser product bound on `H^r(𝕋³)` for `r ≥ 2`. -/
theorem advectMode3_tame_bound (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ u w : Mode3, MemH3 (r + 1 : ℝ) u → MemH3 (r + 1 : ℝ) w →
      MemH3 (r : ℝ) (advectMode3 u w) ∧
      sobolevNormSq3 (r : ℝ) (advectMode3 u w) ≤
        C * (sobolevNormSq3 2 u * sobolevNormSq3 (r + 1 : ℝ) w +
             sobolevNormSq3 (r : ℝ) u * sobolevNormSq3 3 w) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set D : ℝ≥0∞ := 3 * eP3 ^ 2 * ((4 ^ r) ^ 2 * 2) * eK3 with hD
  have hDt : D ≠ ⊤ := by
    have h1 : eP3 ≠ ⊤ := ENNReal.mul_ne_top eNorm_ne_top (by norm_num)
    have h2 : ((4 : ℝ≥0∞) ^ r) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num))
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top h1))
      (ENNReal.mul_ne_top h2 (by norm_num))) eK3_ne_top
  refine ⟨D.toReal + 1, by positivity, fun u w hu hw => ?_⟩
  have hu2 : MemH3 2 u := hu.mono (by linarith)
  have hur : MemH3 (r : ℝ) u := hu.mono (by linarith)
  have hw3 : MemH3 3 w := hw.mono (by linarith)
  have n1 := sobolevNormSq3_nonneg 2 u
  have n2 := sobolevNormSq3_nonneg r u
  have n3 := sobolevNormSq3_nonneg 3 w
  have n4 := sobolevNormSq3_nonneg (r + 1) w
  have hA := tsum_eA3_sq_le hu2
  have hB : (∑' k, eJ3 k * eA3 w k) ^ 2 ≤ eK3 * ENNReal.ofReal (sobolevNormSq3 3 w) := by
    rw [← tsum_eJ3_eA3 3 (by norm_num) hw3]
    refine (ennreal_l1_le3 _).trans_eq ?_
    congr 1
    exact tsum_congr fun k => by ring
  have hBr : ∑' k, (eJ3 k ^ r * (eJ3 k * eA3 w k)) ^ 2 = ENNReal.ofReal (sobolevNormSq3 (r + 1) w) := by
    rw [← tsum_eJ3_eA3 (r + 1) (by push_cast; rfl) hw]
    exact tsum_congr fun k => by ring
  have key : ∑' k, (eJ3 k ^ r * eA3 (advectMode3 u w) k) ^ 2 ≤
      D * ENNReal.ofReal (sobolevNormSq3 2 u * sobolevNormSq3 (r + 1) w + sobolevNormSq3 r u * sobolevNormSq3 3 w) := by
    calc ∑' k, (eJ3 k ^ r * eA3 (advectMode3 u w) k) ^ 2
        ≤ ∑' k, 3 * eP3 ^ 2 * (eJ3 k ^ r * ∑' m, eA3 u m * (eJ3 (k - m) * eA3 w (k - m))) ^ 2 := by
          refine tsum_le_tsum fun k => ?_
          rw [mul_pow, eA3_sq_eq]
          calc _ ≤ (eJ3 k ^ r) ^ 2 * ((eP3 * ∑' m, eA3 u m * (eJ3 (k - m) * eA3 w (k - m))) ^ 2 +
                (eP3 * ∑' m, eA3 u m * (eJ3 (k - m) * eA3 w (k - m))) ^ 2 +
                (eP3 * ∑' m, eA3 u m * (eJ3 (k - m) * eA3 w (k - m))) ^ 2) := by
                gcongr <;> exact enorm_advectMode3_le u w k _
            _ = _ := by ring
      _ ≤ 3 * eP3 ^ 2 * ((4 ^ r) ^ 2 * 2 * ((eK3 * ENNReal.ofReal (sobolevNormSq3 3 w)) *
            ENNReal.ofReal (sobolevNormSq3 r u) + (eK3 * ENNReal.ofReal (sobolevNormSq3 2 u)) *
            ENNReal.ofReal (sobolevNormSq3 (r + 1) w))) := by
          rw [ENNReal.tsum_mul_left]
          gcongr
          refine (weighted_conv_le3 r (eA3 u) fun n => eJ3 n * eA3 w n).trans ?_
          rw [hBr, tsum_eJ3_eA3 r rfl hur]
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul n1, ENNReal.ofReal_mul n2, hD]
          ring
  have hmem : MemH3 (r : ℝ) (advectMode3 u w) :=
    memH3_of_tsum_ne_top r (ne_top_of_le_ne_top (ENNReal.mul_ne_top hDt ENNReal.ofReal_ne_top) key)
  refine ⟨hmem, ?_⟩
  have hn : 0 ≤ sobolevNormSq3 2 u * sobolevNormSq3 (r + 1) w + sobolevNormSq3 r u * sobolevNormSq3 3 w := by positivity
  rw [tsum_eJ3_eA3 r rfl hmem, ← ENNReal.ofReal_toReal hDt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  linarith

end LeanBoard.NS3D
