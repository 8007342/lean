import Mathlib
import LeanBoard.NS3D.Defs

/-!
# M4: Exact 3D Galerkin cancellations & symmetry preservation on `freqBox3 N`

Proves `galerkinNonlin3_preserves` and `galerkin3_energy_cancel` word-for-word from
`LeanBoard/Drafts/NSNext.lean` (`plan/ns-next.md`), plus reusable Leray inner-product helpers.
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS3D

/-- The 3D advection symbol `u(k - n) · n`. -/
private noncomputable def advSym3 (u : Mode3) (k n : Freq3) : ℂ :=
  u (k - n) 0 * (n 0 : ℂ) + u (k - n) 1 * (n 1 : ℂ) + u (k - n) 2 * (n 2 : ℂ)

private lemma normSq3_ne {k : Freq3} (hk : k ≠ 0) :
    (k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2 ≠ 0 := by
  rw [← freqNormSq3_cast]
  exact_mod_cast freqNormSq3_ne_zero hk

private lemma advectMode3_eq_sum {N : ℕ} (u : Mode3) {w : Mode3} (hw : SupportedIn3 N w)
    (k : Freq3) (j : Fin 3) :
    advectMode3 u w k j = (2 * Real.pi * Complex.I) * ∑ n ∈ freqBox3 N, advSym3 u k n * w n j := by
  unfold advectMode3
  congr 1
  rw [← (Equiv.subLeft k).tsum_eq, tsum_eq_sum (s := freqBox3 N)]
  · refine Finset.sum_congr rfl fun n _ => ?_
    simp [advSym3]
  · intro n hn
    simp [hw n hn]

private lemma advSym3_star {u : Mode3} (huR : IsRealMode3 u) (huD : IsDivFreeMode3 u) (k n : Freq3) :
    star (advSym3 u k n) = advSym3 u n k := by
  have hd := huD (n - k)
  have h0 := huR (k - n) 0
  have h1 := huR (k - n) 1
  have h2 := huR (k - n) 2
  rw [neg_sub] at h0 h1 h2
  simp only [Pi.sub_apply, Int.cast_sub] at hd
  have e : star (advSym3 u k n) =
      u (n - k) 0 * (n 0 : ℂ) + u (n - k) 1 * (n 1 : ℂ) + u (n - k) 2 * (n 2 : ℂ) := by
    simp [advSym3, h0, h1, h2]
  rw [e, advSym3]
  linear_combination hd

private lemma core_im3 {u : Mode3} (huR : IsRealMode3 u) (huD : IsDivFreeMode3 u)
    (B : Finset Freq3) (a : ScalarMode3) :
    (∑ k ∈ B, (∑ n ∈ B, advSym3 u k n * a n) * star (a k)).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  change star _ = _
  simp only [Finset.sum_mul, star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  rw [star_mul', star_mul', advSym3_star huR huD, star_star]
  ring

private lemma re_twoPiI_mul {z : ℂ} (hz : z.im = 0) : ((2 * Real.pi * Complex.I) * z).re = 0 := by
  simp [Complex.mul_re, hz]

lemma lerayAt3_div (k : Freq3) (x : Fin 3 → ℂ) :
    (k 0 : ℂ) * lerayAt3 k x 0 + (k 1 : ℂ) * lerayAt3 k x 1 + (k 2 : ℂ) * lerayAt3 k x 2 = 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · have h := normSq3_ne hk
    simp only [lerayAt3, hk, ↓reduceIte, freqNormSq3_cast]
    field_simp
    ring

lemma lerayAt3_neg_star (k : Freq3) (x y : Fin 3 → ℂ) (h : ∀ i, y i = star (x i)) (i : Fin 3) :
    lerayAt3 (-k) y i = star (lerayAt3 k x i) := by
  by_cases hk : k = 0
  · simp [hk, lerayAt3, h]
  · simp only [lerayAt3, hk, neg_ne_zero.mpr hk, ↓reduceIte, freqNormSq3_cast, h]
    simp
    ring

lemma vecInner3_lerayAt3 (k : Freq3) (x v : Fin 3 → ℂ)
    (hv : (k 0 : ℂ) * v 0 + (k 1 : ℂ) * v 1 + (k 2 : ℂ) * v 2 = 0) :
    vecInner3 (lerayAt3 k x) v = vecInner3 x v := by
  by_cases hk : k = 0
  · simp [hk, lerayAt3]
  · have hs : (k 0 : ℂ) * star (v 0) + (k 1 : ℂ) * star (v 1) + (k 2 : ℂ) * star (v 2) = 0 := by
      simpa using congrArg star hv
    simp only [lerayAt3, hk, ↓reduceIte, vecInner3]
    linear_combination (-(((k 0 : ℂ) * x 0 + (k 1 : ℂ) * x 1 + (k 2 : ℂ) * x 2) / (freqNormSq3 k : ℂ))) * hs

lemma vecNormSq3_lerayAt3_le (k : Freq3) (x : Fin 3 → ℂ) :
    vecNormSq3 (lerayAt3 k x) ≤ vecNormSq3 x := by
  by_cases hk : k = 0
  · simp [hk, lerayAt3]
  · have hpos : 0 < freqNormSq3 k := lt_of_le_of_ne (freqNormSq3_nonneg k) (Ne.symm (freqNormSq3_ne_zero hk))
    have horth : vecInner3 (lerayAt3 k x) (fun i => x i - lerayAt3 k x i) = 0 := by
      have hd := lerayAt3_div k x
      have hd' : (k 0 : ℂ) * lerayAt3 k x 0 + (k 1 : ℂ) * lerayAt3 k x 1 + (k 2 : ℂ) * lerayAt3 k x 2 = 0 := hd
      simp only [vecInner3, lerayAt3, hk, ↓reduceIte, sub_sub_cancel]
      simp only [star_mul', Complex.star_def, map_intCast, ← mul_assoc]
      have hdot : ∀ c : ℂ, lerayAt3 k x 0 * (c * (k 0 : ℂ)) + lerayAt3 k x 1 * (c * (k 1 : ℂ)) +
          lerayAt3 k x 2 * (c * (k 2 : ℂ)) = 0 := fun c => by linear_combination c * hd'
      simpa [lerayAt3, hk, mul_assoc, mul_left_comm, mul_comm] using
        hdot (starRingEnd ℂ (((k 0 : ℂ) * x 0 + (k 1 : ℂ) * x 1 + (k 2 : ℂ) * x 2) / (freqNormSq3 k : ℂ)))
    have hpyth : vecNormSq3 x = vecNormSq3 (lerayAt3 k x) + vecNormSq3 (fun i => x i - lerayAt3 k x i) := by
      have hre : ∀ w : Fin 3 → ℂ, (vecInner3 w w).re = vecNormSq3 w := fun w => by
        simp only [vecInner3, vecNormSq3, Complex.add_re, Complex.star_def, Complex.mul_conj',
          ← Complex.ofReal_pow, Complex.ofReal_re]
      have hsplit : vecInner3 x x =
          vecInner3 (lerayAt3 k x) (lerayAt3 k x) +
          vecInner3 (fun i => x i - lerayAt3 k x i) (fun i => x i - lerayAt3 k x i) +
          vecInner3 (lerayAt3 k x) (fun i => x i - lerayAt3 k x i) +
          star (vecInner3 (lerayAt3 k x) (fun i => x i - lerayAt3 k x i)) := by
        simp only [vecInner3, star_add, star_sub, star_mul', star_star]
        ring
      have h := congrArg Complex.re hsplit
      simp only [Complex.add_re] at h
      rw [hre, hre, hre, horth] at h
      simpa using h
    linarith [vecNormSq3_nonneg (fun i => x i - lerayAt3 k x i)]

lemma vecInner3_galerkin {N : ℕ} (u w : Mode3) {v : Mode3} (hv : IsDivFreeMode3 v) {k : Freq3}
    (hk : k ∈ freqBox3 N) :
    vecInner3 (galerkinNonlin3 N u w k) (v k) = vecInner3 (advectMode3 u w k) (v k) := by
  simp only [galerkinNonlin3, truncBox3, hk, ↓reduceIte, lerayMode3]
  exact vecInner3_lerayAt3 k _ _ (hv k)

private lemma advectMode3_real {N : ℕ} {u w : Mode3} (hwS : SupportedIn3 N w)
    (huR : IsRealMode3 u) (hwR : IsRealMode3 w) : IsRealMode3 (advectMode3 u w) := by
  intro k j
  rw [advectMode3_eq_sum u hwS, advectMode3_eq_sum u hwS, star_mul', star_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_equiv (Equiv.neg _) (fun _ => neg_mem_freqBox3.symm) fun n _ => ?_
  have h0 := huR (k - -n) 0
  have h1 := huR (k - -n) 1
  have h2 := huR (k - -n) 2
  have hw := hwR (-n) j
  rw [neg_neg] at hw
  rw [show -(k - -n) = -k - n by abel] at h0 h1 h2
  simp only [advSym3, Equiv.neg_apply, h0, h1, h2, hw]
  simp
  ring

/-- **M4a:** 3D Galerkin nonlinearity preserves box support, reality, and incompressibility. -/
theorem galerkinNonlin3_preserves (N : ℕ) {u w : Mode3}
    (huS : SupportedIn3 N u) (hwS : SupportedIn3 N w)
    (huR : IsRealMode3 u) (hwR : IsRealMode3 w) :
    SupportedIn3 N (galerkinNonlin3 N u w) ∧
    IsRealMode3 (galerkinNonlin3 N u w) ∧
    IsDivFreeMode3 (galerkinNonlin3 N u w) := by
  have _ := huS
  have _ := hwR
  refine ⟨fun k hk => by simp [galerkinNonlin3, truncBox3, hk], fun k i => ?_, fun k => ?_⟩
  · by_cases hk : k ∈ freqBox3 N
    · simp only [galerkinNonlin3, truncBox3, hk, neg_mem_freqBox3.mpr hk, ↓reduceIte, lerayMode3]
      exact lerayAt3_neg_star k _ _ (advectMode3_real hwS huR hwR k) i
    · have hk' : -k ∉ freqBox3 N := fun h => hk (neg_mem_freqBox3.mp h)
      simp [galerkinNonlin3, truncBox3, hk, hk']
  · by_cases hk : k ∈ freqBox3 N
    · simp only [galerkinNonlin3, truncBox3, hk, ↓reduceIte, lerayMode3]
      exact lerayAt3_div k _
    · simp [galerkinNonlin3, truncBox3, hk]

/-- **M4b:** Exact 3D Galerkin energy cancellation. -/
theorem galerkin3_energy_cancel (N : ℕ) {u w : Mode3}
    (huS : SupportedIn3 N u) (hwS : SupportedIn3 N w)
    (huR : IsRealMode3 u) (hwR : IsRealMode3 w)
    (huD : IsDivFreeMode3 u) (hwD : IsDivFreeMode3 w) :
    (∑ k ∈ freqBox3 N, vecInner3 (galerkinNonlin3 N u w k) (w k)).re = 0 := by
  have _ := huS
  have _ := hwR
  have e : ∑ k ∈ freqBox3 N, vecInner3 (galerkinNonlin3 N u w k) (w k) =
      (2 * Real.pi * Complex.I) *
        (∑ k ∈ freqBox3 N, (∑ n ∈ freqBox3 N, advSym3 u k n * w n 0) * star (w k 0) +
         ∑ k ∈ freqBox3 N, (∑ n ∈ freqBox3 N, advSym3 u k n * w n 1) * star (w k 1) +
         ∑ k ∈ freqBox3 N, (∑ n ∈ freqBox3 N, advSym3 u k n * w n 2) * star (w k 2)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [vecInner3_galerkin u w hwD hk, vecInner3,
      advectMode3_eq_sum u hwS, advectMode3_eq_sum u hwS, advectMode3_eq_sum u hwS]
    ring
  rw [e]
  apply re_twoPiI_mul
  rw [Complex.add_im, Complex.add_im,
    core_im3 huR huD _ fun n => w n 0,
    core_im3 huR huD _ fun n => w n 1,
    core_im3 huR huD _ fun n => w n 2]
  norm_num

end LeanBoard.NS3D
