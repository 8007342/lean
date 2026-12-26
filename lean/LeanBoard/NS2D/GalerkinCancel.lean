import Mathlib
import LeanBoard.NS2D.Defs

/-! L5: the exact cancellations of the Galerkin system. Statements: `LeanBoard/Drafts/NS2D.lean`; plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

/-- The symbol `u(k - n) · n` of the advection by `u`, from frequency `n` to frequency `k`. -/
private noncomputable def advSym (u : Mode2) (k n : Freq) : ℂ :=
  u (k - n) 0 * (n 0 : ℂ) + u (k - n) 1 * (n 1 : ℂ)

private lemma neg_mem_freqBox {N : ℕ} {k : Freq} : -k ∈ freqBox N ↔ k ∈ freqBox N := by
  simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply]
  constructor <;> intro h i <;> have := h i <;> constructor <;> omega

private lemma normSq_ne {k : Freq} (hk : k ≠ 0) : (k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 ≠ 0 := by
  intro h
  have h' : (k 0) ^ 2 + (k 1) ^ 2 = 0 := by exact_mod_cast h
  apply hk
  have h0 : k 0 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]
  have h1 : k 1 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma freqNormSq_cast (k : Freq) : (freqNormSq k : ℂ) = (k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 := by
  simp [freqNormSq]

/-- For `w` supported in the box the convolution is a finite sum over the frequency of `w`. -/
private lemma advectMode_eq_sum {N : ℕ} (u : Mode2) {w : Mode2} (hw : SupportedIn N w) (k : Freq) (j : Fin 2) :
    advectMode u w k j = (2 * Real.pi * Complex.I) * ∑ n ∈ freqBox N, advSym u k n * w n j := by
  unfold advectMode
  congr 1
  rw [← (Equiv.subLeft k).tsum_eq, tsum_eq_sum (s := freqBox N)]
  · refine Finset.sum_congr rfl fun n _ => ?_
    simp [advSym]
  · intro n hn
    simp [hw n hn]

private lemma advSym_star {u : Mode2} (huR : IsRealMode u) (huD : IsDivFreeMode u) (k n : Freq) :
    star (advSym u k n) = advSym u n k := by
  have hd := huD (n - k)
  have h0 := huR (k - n) 0
  have h1 := huR (k - n) 1
  rw [neg_sub] at h0 h1
  simp only [Pi.sub_apply, Int.cast_sub] at hd
  have e : star (advSym u k n) = u (n - k) 0 * (n 0 : ℂ) + u (n - k) 1 * (n 1 : ℂ) := by
    simp [advSym, h0, h1]
  rw [e, advSym]
  linear_combination hd

/-- The core of the cancellations: advection by a real divergence-free field is Hermitian (before the factor `2πi`). -/
private lemma core_im {u : Mode2} (huR : IsRealMode u) (huD : IsDivFreeMode u) (B : Finset Freq) (a : ScalarMode) :
    (∑ k ∈ B, (∑ n ∈ B, advSym u k n * a n) * star (a k)).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  change star _ = _
  simp only [Finset.sum_mul, star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  rw [star_mul', star_mul', advSym_star huR huD, star_star]
  ring

private lemma re_twoPiI_mul {z : ℂ} (hz : z.im = 0) : ((2 * Real.pi * Complex.I) * z).re = 0 := by
  simp [Complex.mul_re, hz]

private lemma lerayAt_div (k : Freq) (x : Fin 2 → ℂ) :
    (k 0 : ℂ) * lerayAt k x 0 + (k 1 : ℂ) * lerayAt k x 1 = 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · have h := normSq_ne hk
    simp only [lerayAt, if_neg hk, freqNormSq_cast]
    field_simp
    ring

private lemma lerayAt_neg_star (k : Freq) (x y : Fin 2 → ℂ) (h : ∀ i, y i = star (x i)) (i : Fin 2) :
    lerayAt (-k) y i = star (lerayAt k x i) := by
  by_cases hk : k = 0
  · simp [hk, lerayAt, h]
  · simp only [lerayAt, if_neg hk, if_neg (neg_ne_zero.mpr hk), freqNormSq_cast, h]
    simp
    ring

private lemma vecInner_lerayAt (k : Freq) (x v : Fin 2 → ℂ) (hv : (k 0 : ℂ) * v 0 + (k 1 : ℂ) * v 1 = 0) :
    vecInner (lerayAt k x) v = vecInner x v := by
  by_cases hk : k = 0
  · simp [hk, lerayAt]
  · have hs : (k 0 : ℂ) * star (v 0) + (k 1 : ℂ) * star (v 1) = 0 := by
      simpa using congrArg star hv
    simp only [lerayAt, if_neg hk, vecInner]
    linear_combination (-(((k 0 : ℂ) * x 0 + (k 1 : ℂ) * x 1) / (freqNormSq k : ℂ))) * hs

private lemma vecInner_galerkin {N : ℕ} (u w : Mode2) {v : Mode2} (hv : IsDivFreeMode v) {k : Freq}
    (hk : k ∈ freqBox N) :
    vecInner (galerkinNonlin N u w k) (v k) = vecInner (advectMode u w k) (v k) := by
  simp only [galerkinNonlin, truncBox, if_pos hk, lerayMode]
  exact vecInner_lerayAt k _ _ (hv k)

/-- `|m|² a = (m × a) m^⊥` for `a ⟂ m`, in components. -/
private lemma perp_components {m0 m1 a0 a1 : ℂ} (h : m0 * a0 + m1 * a1 = 0) :
    (m0 ^ 2 + m1 ^ 2) * a0 = -m1 * (m0 * a1 - m1 * a0) ∧
    (m0 ^ 2 + m1 ^ 2) * a1 = m0 * (m0 * a1 - m1 * a0) :=
  ⟨by linear_combination m0 * h, by linear_combination m1 * h⟩

/-- No vortex stretching in two dimensions: the extra term of the curl is antisymmetric. -/
private lemma stretch_antisymm (m n : Freq) (a b : Fin 2 → ℂ)
    (ha : (m 0 : ℂ) * a 0 + (m 1 : ℂ) * a 1 = 0) (hb : (n 0 : ℂ) * b 0 + (n 1 : ℂ) * b 1 = 0) :
    (b 0 * (m 0 : ℂ) + b 1 * (m 1 : ℂ)) * ((n 0 : ℂ) * a 1 - (n 1 : ℂ) * a 0) =
      -((a 0 * (n 0 : ℂ) + a 1 * (n 1 : ℂ)) * ((m 0 : ℂ) * b 1 - (m 1 : ℂ) * b 0)) := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨a0, a1⟩ := perp_components ha
  obtain ⟨b0, b1⟩ := perp_components hb
  have hM := normSq_ne hm
  have hN := normSq_ne hn
  generalize (m 0 : ℂ) * a 1 - (m 1 : ℂ) * a 0 = c at a0 a1
  generalize (n 0 : ℂ) * b 1 - (n 1 : ℂ) * b 0 = d at b0 b1
  rw [mul_comm] at a0 a1 b0 b1
  rw [← eq_div_iff hM] at a0 a1
  rw [← eq_div_iff hN] at b0 b1
  rw [a0, a1, b0, b1]
  field_simp
  ring

private lemma stretch_sum {N : ℕ} {u : Mode2} (huS : SupportedIn N u) (huD : IsDivFreeMode u) (k : Freq) :
    ∑ n ∈ freqBox N, advSym u k n * (((k - n) 0 : ℤ) * u n 1 - ((k - n) 1 : ℤ) * u n 0) = 0 := by
  have e : ∑' n : Freq, advSym u k n * (((k - n) 0 : ℤ) * u n 1 - ((k - n) 1 : ℤ) * u n 0) =
      ∑ n ∈ freqBox N, advSym u k n * (((k - n) 0 : ℤ) * u n 1 - ((k - n) 1 : ℤ) * u n 0) :=
    tsum_eq_sum fun n hn => by simp [huS n hn]
  rw [← e]
  rw [← self_eq_neg, ← tsum_neg]
  conv_lhs => rw [← (Equiv.subLeft k).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.subLeft_apply, advSym, sub_sub_cancel]
  exact stretch_antisymm (k - n) n (u (k - n)) (u n) (huD _) (huD _)

/-- The curl of the advection of `u` by itself is the advection of the curl. -/
private lemma curl_advect {N : ℕ} {u : Mode2} (huS : SupportedIn N u) (huD : IsDivFreeMode u) (k : Freq) :
    (k 0 : ℂ) * advectMode u u k 1 - (k 1 : ℂ) * advectMode u u k 0 =
      (2 * Real.pi * Complex.I) *
        ∑ n ∈ freqBox N, advSym u k n * ((n 0 : ℂ) * u n 1 - (n 1 : ℂ) * u n 0) := by
  rw [advectMode_eq_sum u huS, advectMode_eq_sum u huS, ← sub_eq_zero]
  trans (2 * Real.pi * Complex.I) *
    ∑ n ∈ freqBox N, advSym u k n * (((k - n) 0 : ℤ) * u n 1 - ((k - n) 1 : ℤ) * u n 0)
  · simp only [mul_left_comm _ (2 * Real.pi * Complex.I : ℂ), ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Pi.sub_apply, Int.cast_sub]
    ring
  · rw [stretch_sum huS huD, mul_zero]

private lemma advectMode_real {N : ℕ} {u w : Mode2} (hwS : SupportedIn N w)
    (huR : IsRealMode u) (hwR : IsRealMode w) : IsRealMode (advectMode u w) := by
  intro k j
  rw [advectMode_eq_sum u hwS, advectMode_eq_sum u hwS, star_mul', star_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_equiv (Equiv.neg _) (fun n => neg_mem_freqBox.symm) fun n _ => ?_
  have h0 := huR (k - -n) 0
  have h1 := huR (k - -n) 1
  have hw := hwR (-n) j
  rw [neg_neg] at hw
  rw [show -(k - -n) = -k - n by abel] at h0 h1
  simp only [advSym, Equiv.neg_apply, h0, h1, hw]
  simp
  ring

/-- **L5a:** `B_N` preserves reality and divergence-free conditions on `B_N`-supported real modes. -/
theorem galerkinNonlin_preserves (N : ℕ) {u w : Mode2}
    (huS : SupportedIn N u) (hwS : SupportedIn N w)
    (huR : IsRealMode u) (hwR : IsRealMode w) :
    SupportedIn N (galerkinNonlin N u w) ∧
    IsRealMode (galerkinNonlin N u w) ∧
    IsDivFreeMode (galerkinNonlin N u w) := by
  refine ⟨fun k hk => by simp [galerkinNonlin, truncBox, hk], fun k i => ?_, fun k => ?_⟩
  · by_cases hk : k ∈ freqBox N
    · simp only [galerkinNonlin, truncBox, if_pos hk, if_pos (neg_mem_freqBox.mpr hk), lerayMode]
      exact lerayAt_neg_star k _ _ (advectMode_real hwS huR hwR k) i
    · have hk' : -k ∉ freqBox N := fun h => hk (neg_mem_freqBox.mp h)
      simp [galerkinNonlin, truncBox, hk, hk']
  · by_cases hk : k ∈ freqBox N
    · simp only [galerkinNonlin, truncBox, if_pos hk, lerayMode]
      exact lerayAt_div k _
    · simp [galerkinNonlin, truncBox, hk]

/-- **L5b:** Exact Galerkin energy cancellation: `Re ∑_{k ∈ B_N} ⟨B_N(u, w)(k), w(k)⟩ = 0`
whenever `u, w` are real, divergence-free, and supported in `B_N`. -/
theorem galerkin_energy_cancel (N : ℕ) {u w : Mode2}
    (huS : SupportedIn N u) (hwS : SupportedIn N w)
    (huR : IsRealMode u) (hwR : IsRealMode w)
    (huD : IsDivFreeMode u) (hwD : IsDivFreeMode w) :
    (∑ k ∈ freqBox N, vecInner (galerkinNonlin N u w k) (w k)).re = 0 := by
  have e : ∑ k ∈ freqBox N, vecInner (galerkinNonlin N u w k) (w k) =
      (2 * Real.pi * Complex.I) *
        (∑ k ∈ freqBox N, (∑ n ∈ freqBox N, advSym u k n * w n 0) * star (w k 0) +
          ∑ k ∈ freqBox N, (∑ n ∈ freqBox N, advSym u k n * w n 1) * star (w k 1)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [vecInner_galerkin u w hwD hk, vecInner, advectMode_eq_sum u hwS, advectMode_eq_sum u hwS]
    ring
  rw [e]
  apply re_twoPiI_mul
  rw [Complex.add_im, core_im huR huD _ fun n => w n 0, core_im huR huD _ fun n => w n 1, add_zero]

/-- **L5c:** Exact 2D Galerkin enstrophy cancellation (zero vortex stretching in 2D):
`Re ∑_{k ∈ B_N} |k|² ⟨B_N(u, u)(k), u(k)⟩ = 0` for real divergence-free `u` supported in `B_N`. -/
theorem galerkin_enstrophy_cancel (N : ℕ) {u : Mode2}
    (huS : SupportedIn N u) (huR : IsRealMode u) (huD : IsDivFreeMode u) :
    (∑ k ∈ freqBox N, (freqNormSq k : ℂ) * vecInner (galerkinNonlin N u u k) (u k)).re = 0 := by
  have e : ∑ k ∈ freqBox N, (freqNormSq k : ℂ) * vecInner (galerkinNonlin N u u k) (u k) =
      (2 * Real.pi * Complex.I) *
        ∑ k ∈ freqBox N, (∑ n ∈ freqBox N, advSym u k n * ((n 0 : ℂ) * u n 1 - (n 1 : ℂ) * u n 0)) *
          star ((k 0 : ℂ) * u k 1 - (k 1 : ℂ) * u k 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [vecInner_galerkin u u huD hk, vecInner, ← mul_assoc, ← curl_advect huS huD, freqNormSq_cast]
    have hs : (k 0 : ℂ) * star (u k 0) + (k 1 : ℂ) * star (u k 1) = 0 := by
      simpa using congrArg star (huD k)
    obtain ⟨h0, h1⟩ := perp_components hs
    have hc : star ((k 0 : ℂ) * u k 1 - (k 1 : ℂ) * u k 0) =
        (k 0 : ℂ) * star (u k 1) - (k 1 : ℂ) * star (u k 0) := by simp
    rw [hc]
    linear_combination advectMode u u k 0 * h0 + advectMode u u k 1 * h1
  rw [e]
  exact re_twoPiI_mul (core_im huR huD _ fun n => (n 0 : ℂ) * u n 1 - (n 1 : ℂ) * u n 0)

/-- **L5d:** Exact `H²` top-order cancellation:
`Re ∑_{k ∈ B_N} ⟨B_N(u, Δ u)(k), (Δ u)(k)⟩ = 0` for real divergence-free `u` supported in `B_N`.
This is the exact cancellation that eliminates the `‖u‖_{H²}⁴` Riccati term in L8. -/
theorem galerkin_H2_top_cancel (N : ℕ) {u : Mode2}
    (huS : SupportedIn N u) (huR : IsRealMode u) (huD : IsDivFreeMode u) :
    (∑ k ∈ freqBox N, vecInner (galerkinNonlin N u (laplacianMode u) k) (laplacianMode u k)).re = 0 := by
  refine galerkin_energy_cancel N huS (fun k hk => ?_) huR (fun k i => ?_) huD (fun k => ?_)
  · ext i
    simp [laplacianMode, huS k hk]
  · simp [laplacianMode, huR k i, freqNormSq]
  · simp only [laplacianMode]
    linear_combination (-(2 * Real.pi) ^ 2 * freqNormSq k : ℂ) * huD k

end LeanBoard.NS2D
