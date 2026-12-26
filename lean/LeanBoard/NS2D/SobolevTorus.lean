import Mathlib
import LeanBoard.NS2D.Defs

/-! L3: Fourier coefficients in Sobolev spaces of the torus.
Statements: `LeanBoard/Drafts/NS2D.lean`; plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian ENNReal

namespace LeanBoard.NS2D

theorem freqNormSq_nonneg (k : Freq) : 0 ≤ freqNormSq k := by unfold freqNormSq; positivity

theorem one_le_sobolevWeight (k : Freq) : 1 ≤ sobolevWeight k := by
  have := freqNormSq_nonneg k
  unfold sobolevWeight; linarith

theorem sobolevWeight_pos (k : Freq) : 0 < sobolevWeight k := by
  linarith [one_le_sobolevWeight k]

theorem vecNormSq_nonneg (w : Fin 2 → ℂ) : 0 ≤ vecNormSq w := by unfold vecNormSq; positivity

theorem summable_int_one_add_sq_inv : Summable fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹ := by
  have h := ((Real.summable_one_div_int_add_rpow (1 / 2) 2).2 (by norm_num)).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
  have hn : (n : ℝ) + 1 / 2 ≠ 0 := by
    intro h0
    have h1 : (2 * n + 1 : ℝ) = 0 := by linarith
    have h2 : 2 * n + 1 = 0 := by exact_mod_cast h1
    omega
  have hp : 0 < ((n : ℝ) + 1 / 2) ^ 2 := by positivity
  rw [Real.rpow_two, sq_abs, mul_one_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) hp]
  nlinarith [sq_nonneg ((n : ℝ) - 1)]

/-- **L3a:** 2D lattice summability: `∑_{k ∈ ℤ²} (1 + |k|²)^{-2} < ∞` (gives `H²(𝕋²) ↪ L^∞(𝕋²)`). -/
theorem summable_sobolevWeight_neg_two :
    Summable fun k : Freq => sobolevWeight k ^ (-2 : ℝ) := by
  have h := summable_int_one_add_sq_inv.mul_of_nonneg summable_int_one_add_sq_inv
    (fun n => by positivity) (fun n => by positivity)
  have h' := (finTwoArrowEquiv ℤ).summable_iff.2 h
  refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (sobolevWeight_pos k).le _) (fun k => ?_) h'
  have hw := sobolevWeight_pos k
  rw [Real.rpow_neg hw.le, Real.rpow_two]
  change _ ≤ (1 + (k 0 : ℝ) ^ 2)⁻¹ * (1 + (k 1 : ℝ) ^ 2)⁻¹
  rw [← mul_inv]
  apply inv_anti₀ (by positivity)
  unfold sobolevWeight freqNormSq
  nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ), mul_nonneg (sq_nonneg (k 0 : ℝ)) (sq_nonneg (k 1 : ℝ)),
    sq_nonneg ((k 0 : ℝ) ^ 2), sq_nonneg ((k 1 : ℝ) ^ 2)]

/-! ### Sums in `ℝ≥0∞`: Cauchy–Schwarz and Young's inequality -/

theorem ennreal_two_mul_le (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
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

theorem ennreal_add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
    _ ≤ a ^ 2 + b ^ 2 + (a ^ 2 + b ^ 2) := by gcongr; exact ennreal_two_mul_le a b
    _ = _ := by ring

/-- Cauchy–Schwarz with a weight `f`: `(∑ f h)² ≤ (∑ f) (∑ f h²)`. -/
theorem ennreal_tsum_mul_sq_le {ι : Type*} (f h : ι → ℝ≥0∞) :
    (∑' i, f i * h i) ^ 2 ≤ (∑' i, f i) * ∑' i, f i * h i ^ 2 := by
  have h1 : 2 * (∑' i, f i * h i) ^ 2 ≤ 2 * ((∑' i, f i) * ∑' i, f i * h i ^ 2) := by
    calc 2 * (∑' i, f i * h i) ^ 2 = ∑' i, ∑' j, f i * f j * (2 * (h i * h j)) := by
          rw [sq, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun i => ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun j => by ring
      _ ≤ ∑' i, ∑' j, (f j * (f i * h i ^ 2) + f i * (f j * h j ^ 2)) := by
          refine ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum fun j => ?_
          calc f i * f j * (2 * (h i * h j)) ≤ f i * f j * (h i ^ 2 + h j ^ 2) := by
                gcongr; exact ennreal_two_mul_le _ _
            _ = _ := by ring
      _ = 2 * ((∑' i, f i) * ∑' i, f i * h i ^ 2) := by
          simp_rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
          rw [ENNReal.tsum_mul_left]
          ring
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h1

/-- Young's inequality `ℓ¹ * ℓ² ⊆ ℓ²` on a commutative group. -/
theorem ennreal_young {G : Type*} [AddCommGroup G] (f g : G → ℝ≥0∞) :
    ∑' k, (∑' m, f m * g (k - m)) ^ 2 ≤ (∑' m, f m) ^ 2 * ∑' k, g k ^ 2 := by
  calc ∑' k, (∑' m, f m * g (k - m)) ^ 2
      ≤ ∑' k, (∑' m, f m) * ∑' m, f m * g (k - m) ^ 2 :=
        ENNReal.tsum_le_tsum fun k => ennreal_tsum_mul_sq_le f fun m => g (k - m)
    _ = (∑' m, f m) * ∑' m, f m * ∑' k, g k ^ 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
        congr 1
        refine tsum_congr fun m => ?_
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact (Equiv.subRight m).tsum_eq fun k => g k ^ 2
    _ = _ := by rw [ENNReal.tsum_mul_right]; ring

theorem ennreal_conv_comm {G : Type*} [AddCommGroup G] (f g : G → ℝ≥0∞) (k : G) :
    ∑' m, f m * g (k - m) = ∑' m, g m * f (k - m) := by
  rw [← (Equiv.subLeft k).tsum_eq]
  exact tsum_congr fun m => by simp [mul_comm]

/-! ### Sobolev norms in `ℝ≥0∞` -/

/-- `(1 + |k|²)^{1/2}` in `ℝ≥0∞`. -/
noncomputable def eJ (k : Freq) : ℝ≥0∞ := ENNReal.ofReal √(sobolevWeight k)

/-- `|u(k)|` in `ℝ≥0∞`. -/
noncomputable def eA (u : Mode2) (k : Freq) : ℝ≥0∞ := ENNReal.ofReal √(vecNormSq (u k))

theorem eJ_sq (k : Freq) : eJ k ^ 2 = ENNReal.ofReal (sobolevWeight k) := by
  rw [eJ, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (sobolevWeight_pos k).le]

theorem eA_sq (u : Mode2) (k : Freq) : eA u k ^ 2 = ENNReal.ofReal (vecNormSq (u k)) := by
  rw [eA, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (vecNormSq_nonneg _)]

theorem eJ_ne_zero (k : Freq) : eJ k ≠ 0 := by
  rw [eJ, Ne, ENNReal.ofReal_eq_zero, not_le]
  exact Real.sqrt_pos.2 (sobolevWeight_pos k)

theorem eJ_ne_top (k : Freq) : eJ k ≠ ⊤ := ENNReal.ofReal_ne_top

theorem sobolev_term_nonneg (s : ℝ) (u : Mode2) (k : Freq) : 0 ≤ sobolevWeight k ^ s * vecNormSq (u k) :=
  mul_nonneg (Real.rpow_nonneg (sobolevWeight_pos k).le _) (vecNormSq_nonneg _)

theorem ofReal_sobolev_term (n : ℕ) (u : Mode2) (k : Freq) :
    ENNReal.ofReal (sobolevWeight k ^ (n : ℝ) * vecNormSq (u k)) = (eJ k ^ n * eA u k) ^ 2 := by
  rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, eJ_sq, eA_sq, Real.rpow_natCast,
    ENNReal.ofReal_mul (pow_nonneg (sobolevWeight_pos k).le _), ENNReal.ofReal_pow (sobolevWeight_pos k).le]

theorem tsum_eJ_eA {s : ℝ} (n : ℕ) (hs : s = n) {u : Mode2} (hu : MemH s u) :
    ∑' k, (eJ k ^ n * eA u k) ^ 2 = ENNReal.ofReal (sobolevNormSq s u) := by
  subst hs
  rw [sobolevNormSq, ENNReal.ofReal_tsum_of_nonneg (sobolev_term_nonneg _ u) hu]
  exact tsum_congr fun k => (ofReal_sobolev_term n u k).symm

theorem memH_of_tsum_ne_top (n : ℕ) {u : Mode2} (h : ∑' k, (eJ k ^ n * eA u k) ^ 2 ≠ ⊤) : MemH (n : ℝ) u := by
  refine (ENNReal.summable_toReal h).congr fun k => ?_
  rw [← ofReal_sobolev_term, ENNReal.toReal_ofReal (sobolev_term_nonneg _ u k)]

theorem MemH.mono {s t : ℝ} (hst : s ≤ t) {u : Mode2} (hu : MemH t u) : MemH s u :=
  Summable.of_nonneg_of_le (sobolev_term_nonneg s u) (fun k => mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_sobolevWeight k) hst) (vecNormSq_nonneg _)) hu

theorem sobolevNormSq_nonneg (s : ℝ) (u : Mode2) : 0 ≤ sobolevNormSq s u :=
  tsum_nonneg (sobolev_term_nonneg s u)

/-- The constant of the embedding `H² ⊆ ℓ¹`. -/
noncomputable def eK : ℝ≥0∞ := ∑' k : Freq, (eJ k ^ 4)⁻¹

theorem eK_ne_top : eK ≠ ⊤ := by
  have h : eK = ∑' k : Freq, ENNReal.ofReal (sobolevWeight k ^ (-2 : ℝ)) := by
    refine tsum_congr fun k => ?_
    have hw := sobolevWeight_pos k
    rw [show 4 = 2 * 2 from rfl, pow_mul, eJ_sq, Real.rpow_neg hw.le, Real.rpow_two,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hw.le]
  rw [h]
  exact summable_sobolevWeight_neg_two.tsum_ofReal_ne_top

theorem ennreal_l1_le (g : Freq → ℝ≥0∞) : (∑' k, g k) ^ 2 ≤ eK * ∑' k, (eJ k ^ 2 * g k) ^ 2 := by
  have h := ennreal_tsum_mul_sq_le (fun k : Freq => (eJ k ^ 4)⁻¹) fun k => eJ k ^ 4 * g k
  have hc : ∀ k, (eJ k ^ 4)⁻¹ * eJ k ^ 4 = 1 := fun k =>
    ENNReal.inv_mul_cancel (pow_ne_zero _ (eJ_ne_zero k)) (ENNReal.pow_ne_top (eJ_ne_top k))
  have h1 : ∀ k, (eJ k ^ 4)⁻¹ * (eJ k ^ 4 * g k) = g k := fun k => by rw [← mul_assoc, hc, one_mul]
  have h2 : ∀ k, (eJ k ^ 4)⁻¹ * (eJ k ^ 4 * g k) ^ 2 = (eJ k ^ 2 * g k) ^ 2 := fun k => by
    calc _ = ((eJ k ^ 4)⁻¹ * eJ k ^ 4) * (eJ k ^ 2 * g k) ^ 2 := by ring
      _ = _ := by rw [hc, one_mul]
  simp only [h1, h2] at h
  exact h

theorem tsum_eA_sq_le {u : Mode2} (hu : MemH 2 u) :
    (∑' k, eA u k) ^ 2 ≤ eK * ENNReal.ofReal (sobolevNormSq 2 u) := by
  rw [← tsum_eJ_eA 2 (by norm_num) hu]
  exact ennreal_l1_le _

theorem tsum_eA_ne_top {u : Mode2} (hu : MemH 2 u) : ∑' k, eA u k ≠ ⊤ := by
  intro h
  have := tsum_eA_sq_le hu
  rw [h] at this
  exact ENNReal.mul_ne_top eK_ne_top ENNReal.ofReal_ne_top (top_le_iff.1 (by simpa using this))

/-- The Fourier coefficients of an `H²` field are absolutely summable. -/
theorem summable_sqrt_vecNormSq {u : Mode2} (hu : MemH 2 u) : Summable fun k : Freq => √(vecNormSq (u k)) := by
  refine (ENNReal.summable_toReal (tsum_eA_ne_top hu)).congr fun k => ?_
  rw [eA, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- `H² ⊆ ℓ¹` with a constant that does not depend on `u`. -/
theorem exists_l1_le_H2 : ∃ C : ℝ, 0 < C ∧ ∀ u : Mode2, MemH 2 u →
    (∑' k : Freq, √(vecNormSq (u k))) ^ 2 ≤ C * sobolevNormSq 2 u := by
  refine ⟨eK.toReal + 1, by positivity, fun u hu => ?_⟩
  have hs := sobolevNormSq_nonneg 2 u
  have h := tsum_eA_sq_le hu
  have h0 : ∑' k, eA u k = ENNReal.ofReal (∑' k : Freq, √(vecNormSq (u k))) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun k => Real.sqrt_nonneg _) (summable_sqrt_vecNormSq hu)).symm
  rw [h0, ← ENNReal.ofReal_pow (tsum_nonneg fun k => Real.sqrt_nonneg _), ← ENNReal.ofReal_toReal eK_ne_top,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  linarith

/-- **L3b:** `H²` embeds into `ℓ¹` Fourier coefficients (`∑_k |u(k)| ≤ C ‖u‖_{H²}`). -/
theorem l1_le_H2 {u : Mode2} (hu : MemH 2 u) :
    ∃ C : ℝ, 0 < C ∧ (∑' k : Freq, Real.sqrt (vecNormSq (u k))) ^ 2 ≤ C * sobolevNormSq 2 u := by
  obtain ⟨C, hC, h⟩ := exists_l1_le_H2
  exact ⟨C, hC, h u hu⟩

/-! ### The product estimate -/

theorem eJ_le (k m : Freq) : eJ k ≤ 2 * (eJ m + eJ (k - m)) := by
  have h : √(sobolevWeight k) ≤ 2 * (√(sobolevWeight m) + √(sobolevWeight (k - m))) := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 := Real.sq_sqrt (sobolevWeight_pos m).le
    have h2 := Real.sq_sqrt (sobolevWeight_pos (k - m)).le
    have h3 : sobolevWeight k ≤ 2 * (sobolevWeight m + sobolevWeight (k - m)) := by
      simp only [sobolevWeight, freqNormSq, Pi.sub_apply, Int.cast_sub]
      nlinarith [sq_nonneg ((k 0 : ℝ) - 2 * m 0), sq_nonneg ((k 1 : ℝ) - 2 * m 1)]
    have h4 : 0 ≤ √(sobolevWeight m) * √(sobolevWeight (k - m)) := by positivity
    nlinarith [sobolevWeight_pos m, sobolevWeight_pos (k - m)]
  unfold eJ
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal h

theorem ennreal_add_pow_le (a b : ℝ≥0∞) (r : ℕ) : (a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ r ≤ (2 * b) ^ r := by rw [two_mul]; gcongr
      _ = 2 ^ r * b ^ r := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact le_add_self
  · calc (a + b) ^ r ≤ (2 * a) ^ r := by rw [two_mul]; gcongr
      _ = 2 ^ r * a ^ r := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact le_self_add

/-- The weight inequality `(1 + |k|²)^{r/2} ≤ 4^r ((1 + |m|²)^{r/2} + (1 + |k-m|²)^{r/2})`. -/
theorem eJ_pow_le (r : ℕ) (k m : Freq) : eJ k ^ r ≤ 4 ^ r * (eJ m ^ r + eJ (k - m) ^ r) := by
  calc eJ k ^ r ≤ (2 * (eJ m + eJ (k - m))) ^ r := by gcongr; exact eJ_le k m
    _ = 2 ^ r * (eJ m + eJ (k - m)) ^ r := mul_pow _ _ _
    _ ≤ 2 ^ r * (2 ^ r * (eJ m ^ r + eJ (k - m) ^ r)) := by gcongr; exact ennreal_add_pow_le _ _ r
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

theorem enorm_apply_le_eA (w : Mode2) (n : Freq) (j : Fin 2) : ‖w n j‖ₑ ≤ eA w n := by
  rw [← ofReal_norm, eA]
  apply ENNReal.ofReal_le_ofReal
  apply Real.le_sqrt_of_sq_le
  unfold vecNormSq
  fin_cases j
  · simpa using sq_nonneg ‖w n 1‖
  · simpa using sq_nonneg ‖w n 0‖

theorem enorm_int_le_eJ (n : Freq) (j : Fin 2) : ‖((n j : ℤ) : ℂ)‖ₑ ≤ eJ n := by
  rw [← ofReal_norm, eJ]
  apply ENNReal.ofReal_le_ofReal
  apply Real.le_sqrt_of_sq_le
  rw [Complex.norm_intCast, sq_abs]
  unfold sobolevWeight freqNormSq
  fin_cases j
  · simp only [Fin.zero_eta]; nlinarith [sq_nonneg (n 1 : ℝ)]
  · simp only [Fin.mk_one]; nlinarith [sq_nonneg (n 0 : ℝ)]

/-- The factor in front of the convolution. -/
noncomputable def eP : ℝ≥0∞ := ‖(2 * Real.pi * Complex.I : ℂ)‖ₑ * 2

theorem enorm_advectMode_le (u w : Mode2) (k : Freq) (j : Fin 2) :
    ‖advectMode u w k j‖ₑ ≤ eP * ∑' m, eA u m * (eJ (k - m) * eA w (k - m)) := by
  unfold advectMode eP
  rw [eNorm_mul, mul_assoc ‖(2 * Real.pi * Complex.I : ℂ)‖ₑ]
  gcongr
  refine le_trans eNorm_tsum_le_tsum_eNorm ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  have h1 : ‖u m 0 * ((k 0 - m 0 : ℤ) : ℂ) + u m 1 * ((k 1 - m 1 : ℤ) : ℂ)‖ₑ ≤
      eA u m * eJ (k - m) + eA u m * eJ (k - m) := by
    refine le_trans (eNorm_add_le _ _) ?_
    rw [eNorm_mul, eNorm_mul]
    exact add_le_add (mul_le_mul' (enorm_apply_le_eA u m 0) (enorm_int_le_eJ (k - m) 0))
      (mul_le_mul' (enorm_apply_le_eA u m 1) (enorm_int_le_eJ (k - m) 1))
  rw [eNorm_mul]
  refine (mul_le_mul' h1 (enorm_apply_le_eA w (k - m) j)).trans_eq ?_
  ring

theorem eA_sq_eq (u : Mode2) (k : Freq) : eA u k ^ 2 = ‖u k 0‖ₑ ^ 2 + ‖u k 1‖ₑ ^ 2 := by
  rw [eA_sq, vecNormSq, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]

/-- The convolution estimate: `∑ (J^r (a * b))² ≤ C ((∑ b)² ∑ (J^r a)² + (∑ a)² ∑ (J^r b)²)`. -/
theorem weighted_conv_le (r : ℕ) (a b : Freq → ℝ≥0∞) :
    ∑' k, (eJ k ^ r * ∑' m, a m * b (k - m)) ^ 2 ≤ (4 ^ r) ^ 2 * 2 *
      ((∑' k, b k) ^ 2 * ∑' k, (eJ k ^ r * a k) ^ 2 + (∑' k, a k) ^ 2 * ∑' k, (eJ k ^ r * b k) ^ 2) := by
  have hk : ∀ k, (eJ k ^ r * ∑' m, a m * b (k - m)) ^ 2 ≤ (4 ^ r) ^ 2 * 2 *
      ((∑' m, b m * (eJ (k - m) ^ r * a (k - m))) ^ 2 + (∑' m, a m * (eJ (k - m) ^ r * b (k - m))) ^ 2) := by
    intro k
    have h1 : eJ k ^ r * ∑' m, a m * b (k - m) ≤ 4 ^ r *
        (∑' m, b m * (eJ (k - m) ^ r * a (k - m)) + ∑' m, a m * (eJ (k - m) ^ r * b (k - m))) := by
      rw [ennreal_conv_comm b (fun n => eJ n ^ r * a n) k, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left,
        ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun m => ?_
      calc eJ k ^ r * (a m * b (k - m)) ≤ 4 ^ r * (eJ m ^ r + eJ (k - m) ^ r) * (a m * b (k - m)) := by
            gcongr; exact eJ_pow_le r k m
        _ = _ := by ring
    calc _ ≤ _ := pow_le_pow_left' h1 2
      _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        gcongr
        exact ennreal_add_sq_le _ _
  refine (ENNReal.tsum_le_tsum hk).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
  gcongr
  · exact ennreal_young b fun n => eJ n ^ r * a n
  · exact ennreal_young a fun n => eJ n ^ r * b n

/-- **L3c:** Tame Moser product estimate on `H^r(𝕋²)` for `r ≥ 2` (15-line Cauchy–Schwarz on Fourier modes):
`‖(u · ∇) w‖_{H^r}² ≤ C_r (‖u‖_{H²}² ‖w‖_{H^{r+1}}² + ‖u‖_{H^r}² ‖w‖_{H³}²)`. -/
theorem advectMode_tame_bound (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ u w : Mode2, MemH (r + 1 : ℝ) u → MemH (r + 1 : ℝ) w →
      MemH (r : ℝ) (advectMode u w) ∧
      sobolevNormSq (r : ℝ) (advectMode u w) ≤
        C * (sobolevNormSq 2 u * sobolevNormSq (r + 1 : ℝ) w +
             sobolevNormSq (r : ℝ) u * sobolevNormSq 3 w) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set D : ℝ≥0∞ := 2 * eP ^ 2 * ((4 ^ r) ^ 2 * 2) * eK with hD
  have hDt : D ≠ ⊤ := by
    have h1 : eP ≠ ⊤ := ENNReal.mul_ne_top eNorm_ne_top (by norm_num)
    have h2 : ((4 : ℝ≥0∞) ^ r) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num))
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top h1))
      (ENNReal.mul_ne_top h2 (by norm_num))) eK_ne_top
  refine ⟨D.toReal + 1, by positivity, fun u w hu hw => ?_⟩
  have hu2 : MemH 2 u := hu.mono (by linarith)
  have hur : MemH (r : ℝ) u := hu.mono (by linarith)
  have hw3 : MemH 3 w := hw.mono (by linarith)
  have n1 := sobolevNormSq_nonneg 2 u
  have n2 := sobolevNormSq_nonneg r u
  have n3 := sobolevNormSq_nonneg 3 w
  have n4 := sobolevNormSq_nonneg (r + 1) w
  have hA := tsum_eA_sq_le hu2
  have hB : (∑' k, eJ k * eA w k) ^ 2 ≤ eK * ENNReal.ofReal (sobolevNormSq 3 w) := by
    rw [← tsum_eJ_eA 3 (by norm_num) hw3]
    refine (ennreal_l1_le _).trans_eq ?_
    congr 1
    exact tsum_congr fun k => by ring
  have hBr : ∑' k, (eJ k ^ r * (eJ k * eA w k)) ^ 2 = ENNReal.ofReal (sobolevNormSq (r + 1) w) := by
    rw [← tsum_eJ_eA (r + 1) (by push_cast; rfl) hw]
    exact tsum_congr fun k => by ring
  have key : ∑' k, (eJ k ^ r * eA (advectMode u w) k) ^ 2 ≤
      D * ENNReal.ofReal (sobolevNormSq 2 u * sobolevNormSq (r + 1) w + sobolevNormSq r u * sobolevNormSq 3 w) := by
    calc ∑' k, (eJ k ^ r * eA (advectMode u w) k) ^ 2
        ≤ ∑' k, 2 * eP ^ 2 * (eJ k ^ r * ∑' m, eA u m * (eJ (k - m) * eA w (k - m))) ^ 2 := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          rw [mul_pow, eA_sq_eq]
          calc _ ≤ (eJ k ^ r) ^ 2 * ((eP * ∑' m, eA u m * (eJ (k - m) * eA w (k - m))) ^ 2 +
                (eP * ∑' m, eA u m * (eJ (k - m) * eA w (k - m))) ^ 2) := by
                gcongr <;> exact enorm_advectMode_le u w k _
            _ = _ := by ring
      _ ≤ 2 * eP ^ 2 * ((4 ^ r) ^ 2 * 2 * ((eK * ENNReal.ofReal (sobolevNormSq 3 w)) *
            ENNReal.ofReal (sobolevNormSq r u) + (eK * ENNReal.ofReal (sobolevNormSq 2 u)) *
            ENNReal.ofReal (sobolevNormSq (r + 1) w))) := by
          rw [ENNReal.tsum_mul_left]
          gcongr
          refine (weighted_conv_le r (eA u) fun n => eJ n * eA w n).trans ?_
          rw [hBr, tsum_eJ_eA r rfl hur]
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul n1, ENNReal.ofReal_mul n2, hD]
          ring
  have hmem : MemH (r : ℝ) (advectMode u w) :=
    memH_of_tsum_ne_top r (ne_top_of_le_ne_top (ENNReal.mul_ne_top hDt ENNReal.ofReal_ne_top) key)
  refine ⟨hmem, ?_⟩
  have hn : 0 ≤ sobolevNormSq 2 u * sobolevNormSq (r + 1) w + sobolevNormSq r u * sobolevNormSq 3 w := by positivity
  rw [tsum_eJ_eA r rfl hmem, ← ENNReal.ofReal_toReal hDt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  linarith

end LeanBoard.NS2D
