import LeanBoard.NS3D.LocalUniform
import LeanBoard.NS3D.Compactness
import LeanBoard.NS3D.Reconstruct

/-!
# Flows in space without friction, for a short time

Friction paid for the lost derivative in `NS3D/LocalH2.lean`. Here nothing pays for it, so it must not be lost: the
nonlinear term is antisymmetric, and only the difference of the weights at `k` and `n` is left (`galerkin3_nonlin_Hm`).
Milestones `E1` to `E3` of `plan/euler-2d.md`. Statements: `LeanBoard/Drafts/Euler2D.lean`.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff Laplacian

namespace LeanBoard.Euler2D

/-! ### The difference of two weights -/

/-- `√(1 + |k|²)`. -/
private noncomputable def wt (k : Freq3) : ℝ := √(sobolevWeight3 k)
/-- `|u(k)|`. -/
private noncomputable def am (u : Mode3) (k : Freq3) : ℝ := √(vecNormSq3 (u k))

private lemma wt_sq (k : Freq3) : wt k ^ 2 = sobolevWeight3 k := Real.sq_sqrt (sobolevWeight3_pos k).le
private lemma am_sq (u : Mode3) (k : Freq3) : am u k ^ 2 = vecNormSq3 (u k) := Real.sq_sqrt (vecNormSq3_nonneg _)
private lemma one_le_wt (k : Freq3) : 1 ≤ wt k := Real.one_le_sqrt.2 (one_le_sobolevWeight3 k)
private lemma wt_nonneg (k : Freq3) : 0 ≤ wt k := Real.sqrt_nonneg _
private lemma am_nonneg (u : Mode3) (k : Freq3) : 0 ≤ am u k := Real.sqrt_nonneg _

private lemma wt_le_add (k n : Freq3) : wt k ≤ wt n + wt (k - n) := by
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (wt_nonneg _) (wt_nonneg _), ?_⟩
  have h1 := wt_sq n
  have h2 := wt_sq (k - n)
  have h : (n 0 : ℝ) * (k 0 - n 0) + n 1 * (k 1 - n 1) + n 2 * (k 2 - n 2) ≤ wt n * wt (k - n) := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg (wt_nonneg _) (wt_nonneg _)))
    rw [mul_pow, h1, h2]
    simp only [sobolevWeight3, freqNormSq3, Pi.sub_apply, Int.cast_sub]
    generalize (n 0 : ℝ) = a, (n 1 : ℝ) = b, (n 2 : ℝ) = c
    generalize (k 0 : ℝ) - a = x, (k 1 : ℝ) - b = y, (k 2 : ℝ) - c = z
    nlinarith [sq_nonneg (a * y - b * x), sq_nonneg (a * z - c * x), sq_nonneg (b * z - c * y), sq_nonneg a,
      sq_nonneg b, sq_nonneg c, sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have e : sobolevWeight3 k + 1 = sobolevWeight3 n + sobolevWeight3 (k - n) +
      2 * ((n 0 : ℝ) * (k 0 - n 0) + n 1 * (k 1 - n 1) + n 2 * (k 2 - n 2)) := by
    simp only [sobolevWeight3, freqNormSq3, Pi.sub_apply, Int.cast_sub]
    ring
  nlinarith

private lemma wt_neg_sub (k n : Freq3) : wt (n - k) = wt (k - n) := by
  rw [wt, wt, sobolevWeight3, sobolevWeight3, ← freqNormSq3_neg, neg_sub]

/-- `x^m - y^m ≤ m (x - y) x^(m-1)`, and `x` splits into `y` and `z`. -/
private lemma pow_diff_le {m : ℕ} (hm : 1 ≤ m) {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hyx : y ≤ x) (hx : x ≤ y + z) :
    (x ^ (2 * m) - y ^ (2 * m)) * y ≤ (m * 2 ^ m) * (z * x ^ m * y ^ m + z ^ m * x ^ m * y) := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  have hx0 : 0 ≤ x := hy.trans hyx
  have h1 : x ^ (p + 1) - y ^ (p + 1) ≤ (p + 1 : ℕ) * z * x ^ p := by
    have h := (le_abs_self _).trans (abs_pow_sub_pow_le x y (p + 1))
    rw [abs_of_nonneg (sub_nonneg.2 hyx), abs_of_nonneg hx0, abs_of_nonneg hy, max_eq_left hyx, Nat.add_sub_cancel] at h
    refine h.trans ?_
    have h4 : x - y ≤ z := by linarith
    calc (x - y) * (p + 1 : ℕ) * x ^ p ≤ z * (p + 1 : ℕ) * x ^ p := by gcongr
      _ = _ := by ring
  have h2 : x ^ p ≤ 2 ^ p * (y ^ p + z ^ p) := by
    refine (pow_le_pow_left₀ hx0 hx p).trans ?_
    rcases le_total y z with h | h
    · calc (y + z) ^ p ≤ (2 * z) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
        _ = 2 ^ p * z ^ p := mul_pow _ _ _
        _ ≤ _ := by gcongr; linarith [pow_nonneg hy p]
    · calc (y + z) ^ p ≤ (2 * y) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
        _ = 2 ^ p * y ^ p := mul_pow _ _ _
        _ ≤ _ := by gcongr; linarith [pow_nonneg hz p]
  have h3 : y ^ (p + 1) ≤ x ^ (p + 1) := pow_le_pow_left₀ hy hyx _
  have h0 : 0 ≤ x ^ (p + 1) := pow_nonneg hx0 _
  calc (x ^ (2 * (p + 1)) - y ^ (2 * (p + 1))) * y
      = (x ^ (p + 1) - y ^ (p + 1)) * ((x ^ (p + 1) + y ^ (p + 1)) * y) := by ring
    _ ≤ ((p + 1 : ℕ) * z * x ^ p) * ((2 * x ^ (p + 1)) * y) := by
        refine mul_le_mul h1 ?_ (by positivity) (by positivity)
        gcongr
        linarith
    _ ≤ ((p + 1 : ℕ) * z * (2 ^ p * (y ^ p + z ^ p))) * ((2 * x ^ (p + 1)) * y) := by gcongr
    _ = _ := by ring

/-- Both orders of `x` and `y` together. -/
private lemma weight_diff_le {m : ℕ} (hm : 1 ≤ m) {x y z : ℝ} (hx0 : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hx : x ≤ y + z)
    (hyx : y ≤ x + z) : |x ^ (2 * m) - y ^ (2 * m)| * min x y ≤
      (m * 2 ^ m) * (z * x ^ m * y ^ m + z ^ m * x ^ m * y + z ^ m * y ^ m * x) := by
  rcases le_total y x with h | h
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hy h _))]
    refine (pow_diff_le hm hy hz h hx).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · rw [min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hx0 h _))]
    refine (pow_diff_le hm hx0 hz h hyx).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : 0 ≤ z ^ m * x ^ m * y := by positivity
    nlinarith

/-! ### The antisymmetric form -/

private noncomputable def sym (u : Mode3) (k n : Freq3) : ℂ :=
  u (k - n) 0 * (n 0 : ℂ) + u (k - n) 1 * (n 1 : ℂ) + u (k - n) 2 * (n 2 : ℂ)

private lemma sym_div {u : Mode3} (hD : IsDivFreeMode3 u) (k n : Freq3) :
    sym u k n = u (k - n) 0 * (k 0 : ℂ) + u (k - n) 1 * (k 1 : ℂ) + u (k - n) 2 * (k 2 : ℂ) := by
  have h := hD (k - n)
  simp only [Pi.sub_apply, Int.cast_sub] at h
  rw [sym]
  linear_combination -h

private lemma sym_star {u : Mode3} (hR : IsRealMode3 u) (hD : IsDivFreeMode3 u) (k n : Freq3) :
    star (sym u k n) = sym u n k := by
  have h0 := hR (k - n) 0
  have h1 := hR (k - n) 1
  have h2 := hR (k - n) 2
  rw [neg_sub] at h0 h1 h2
  rw [sym_div hD n k, sym, h0, h1, h2]
  simp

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

private lemma norm_int_le (n : Freq3) : √(vecNormSq3 fun i => (n i : ℂ)) ≤ wt n := by
  refine Real.sqrt_le_sqrt ?_
  simp only [vecNormSq3, Complex.norm_intCast, sq_abs, sobolevWeight3, freqNormSq3]
  linarith

private lemma norm_sym_le {u : Mode3} (hD : IsDivFreeMode3 u) (k n : Freq3) :
    ‖sym u k n‖ ≤ am u (k - n) * min (wt k) (wt n) := by
  rw [mul_min_of_nonneg _ _ (am_nonneg _ _)]
  refine le_min ?_ ?_
  · rw [sym_div hD]
    exact (norm_dot_le (u (k - n)) fun i => (k i : ℂ)).trans
      (mul_le_mul_of_nonneg_left (norm_int_le k) (Real.sqrt_nonneg _))
  · exact (norm_dot_le (u (k - n)) fun i => (n i : ℂ)).trans
      (mul_le_mul_of_nonneg_left (norm_int_le n) (Real.sqrt_nonneg _))

private lemma norm_inner_le (a b : Fin 3 → ℂ) : ‖vecInner3 a b‖ ≤ √(vecNormSq3 a) * √(vecNormSq3 b) := by
  have h := norm_dot_le a fun i => star (b i)
  have e : vecNormSq3 (fun i => star (b i)) = vecNormSq3 b := by simp [vecNormSq3]
  rwa [e] at h

/-- The real part of one term of the triple sum. -/
private noncomputable def term (u : Mode3) (k n : Freq3) : ℝ :=
  ((2 * Real.pi * Complex.I) * (sym u k n * vecInner3 (u n) (u k))).re

private lemma term_antisymm {u : Mode3} (hR : IsRealMode3 u) (hD : IsDivFreeMode3 u) (k n : Freq3) :
    term u n k = -term u k n := by
  have h : (2 * Real.pi * Complex.I) * (sym u n k * vecInner3 (u k) (u n)) =
      -star ((2 * Real.pi * Complex.I) * (sym u k n * vecInner3 (u n) (u k))) := by
    rw [star_mul', star_mul' (sym u k n), sym_star hR hD]
    have hc : star (2 * Real.pi * Complex.I : ℂ) = -(2 * Real.pi * Complex.I) := by simp
    rw [hc]
    simp only [vecInner3, star_add, star_mul', star_star]
    ring
  rw [term, h, Complex.neg_re, Complex.star_def, Complex.conj_re, term]

private lemma abs_term_le {u : Mode3} (hD : IsDivFreeMode3 u) (k n : Freq3) :
    |term u k n| ≤ 2 * Real.pi * (am u (k - n) * min (wt k) (wt n) * (am u n * am u k)) := by
  refine (Complex.abs_re_le_norm _).trans ?_
  have hc : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
  rw [norm_mul, hc, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul (norm_sym_le hD k n) (norm_inner_le _ _) (norm_nonneg _)
    (mul_nonneg (am_nonneg _ _) (le_min (wt_nonneg _) (wt_nonneg _)))

private lemma inner_eq_sum {N : ℕ} {u : Mode3} (hS : SupportedIn3 N u) (m : ℕ) (k : Freq3) :
    ((sobolevWeight3 k : ℂ) ^ m * vecInner3 (advectMode3 u u k) (u k)).re =
      ∑ n ∈ freqBox3 N, sobolevWeight3 k ^ m * term u k n := by
  have ha : ∀ j, advectMode3 u u k j = (2 * Real.pi * Complex.I) * ∑ n ∈ freqBox3 N, sym u k n * u n j := fun j => by
    unfold advectMode3
    congr 1
    rw [← (Equiv.subLeft k).tsum_eq, tsum_eq_sum (s := freqBox3 N)]
    · exact Finset.sum_congr rfl fun n _ => by simp [sym]
    · intro n hn
      simp [hS n hn]
  have e : vecInner3 (advectMode3 u u k) (u k) =
      ∑ n ∈ freqBox3 N, (2 * Real.pi * Complex.I) * (sym u k n * vecInner3 (u n) (u k)) := by
    simp only [vecInner3, ha]
    generalize (2 * Real.pi * Complex.I : ℂ) = c
    rw [mul_assoc c, mul_assoc c, mul_assoc c, ← mul_add, ← mul_add, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, e, Complex.re_sum, Finset.mul_sum]
  rfl

/-- `∑ (1 + |k|²)^(1/2) |u(k)|` is bounded by the `H³` norm. -/
private lemma exists_l1_grad : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (u : Mode3), SupportedIn3 N u →
    (Summable fun k => wt k * am u k) ∧ ∑' k, wt k * am u k ≤ C * √(sobolevNormSq3 3 u) := by
  obtain ⟨C, hC, h⟩ := exists_l1_le_H2_3d
  refine ⟨√C, by positivity, fun N u hS => ?_⟩
  let w : Mode3 := fun k i => (wt k : ℂ) * u k i
  have hv : ∀ k, vecNormSq3 (w k) = sobolevWeight3 k * vecNormSq3 (u k) := fun k => by
    simp only [w, vecNormSq3, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, wt_sq]
    ring
  have hw : ∀ k, √(vecNormSq3 (w k)) = wt k * am u k := fun k => by
    rw [hv, Real.sqrt_mul (sobolevWeight3_pos k).le]
    rfl
  have hSw : SupportedIn3 N w := fun k hk => by
    ext i
    simp [w, hS k hk]
  have hm := memH3_of_supportedIn3 hSw 2
  have h1 := h w hm
  have e : sobolevNormSq3 2 w = sobolevNormSq3 3 u := by
    refine tsum_congr fun k => ?_
    rw [hv, ← mul_assoc, show (3 : ℝ) = 2 + 1 by norm_num, Real.rpow_add (sobolevWeight3_pos k), Real.rpow_one]
  simp only [hw, e] at h1
  refine ⟨(summable_sqrt_vecNormSq3 hm).congr hw, ?_⟩
  rw [← Real.sqrt_mul hC.le]
  exact Real.le_sqrt_of_sq_le h1

private lemma two_mul_le' (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by linarith [two_mul_le_add_sq a b]

/-- **E1.** In `H^m`, `m ≥ 3`, the nonlinear term costs no derivative: its product with the flow is at most the `H³`
norm times the square of the `H^m` norm. This is the replacement for friction. -/
theorem galerkin3_nonlin_Hm (m : ℕ) (hm : 3 ≤ m) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (u : Mode3), SupportedIn3 N u →
    IsRealMode3 u → IsDivFreeMode3 u →
    |(∑ k ∈ freqBox3 N, (sobolevWeight3 k : ℂ) ^ m * vecInner3 (advectMode3 u u k) (u k)).re| ≤
      C * √(sobolevNormSq3 3 u) * sobolevNormSq3 m u := by
  obtain ⟨C, hC, hl⟩ := exists_l1_grad
  refine ⟨Real.pi * (m * 2 ^ m) * (3 * C), by positivity, fun N u hS hR hD => ?_⟩
  obtain ⟨hsF, hF⟩ := hl N u hS
  let F : Freq3 → ℝ := fun k => wt k * am u k
  let P : Freq3 → ℝ := fun k => wt k ^ m * am u k
  have hF0 : ∀ k, 0 ≤ F k := fun k => mul_nonneg (wt_nonneg _) (am_nonneg _ _)
  have hP0 : ∀ k, 0 ≤ P k := fun k => mul_nonneg (pow_nonneg (wt_nonneg _) _) (am_nonneg _ _)
  have hP2 : ∀ k, P k ^ 2 = sobolevWeight3 k ^ (m : ℝ) * vecNormSq3 (u k) := fun k => by
    rw [mul_pow, am_sq, ← pow_mul, mul_comm m 2, pow_mul, wt_sq, Real.rpow_natCast]
  have hsP : Summable fun k => P k ^ 2 := by
    simp only [hP2]
    exact memH3_of_supportedIn3 hS _
  have hY : ∑' k, P k ^ 2 = sobolevNormSq3 m u := tsum_congr hP2
  set W := ∑' k, F k with hWdef
  set Y := sobolevNormSq3 m u with hYdef
  have hW0 : 0 ≤ W := tsum_nonneg hF0
  have hY0 : 0 ≤ Y := sobolevNormSq3_nonneg _ _
  set B := freqBox3 N
  -- sums over shifted boxes
  have s1 : ∀ {f : Freq3 → ℝ}, (∀ k, 0 ≤ f k) → Summable f → ∀ n, ∑ k ∈ B, f (k - n) ≤ ∑' k, f k := by
    intro f h0 hs n
    rw [← (Equiv.subRight n).tsum_eq f]
    exact ((Equiv.subRight n).summable_iff.2 hs).sum_le_tsum _ fun k _ => h0 _
  have s2 : ∀ {f : Freq3 → ℝ}, (∀ k, 0 ≤ f k) → Summable f → ∀ k, ∑ n ∈ B, f (k - n) ≤ ∑' k, f k := by
    intro f h0 hs k
    rw [← (Equiv.subLeft k).tsum_eq f]
    exact ((Equiv.subLeft k).summable_iff.2 hs).sum_le_tsum _ fun n _ => h0 _
  have sB : ∀ {f : Freq3 → ℝ}, (∀ k, 0 ≤ f k) → Summable f → ∑ k ∈ B, f k ≤ ∑' k, f k := fun h0 hs =>
    hs.sum_le_tsum _ fun k _ => h0 _
  have hsq : ∀ k, 0 ≤ P k ^ 2 := fun k => sq_nonneg _
  -- three Young sums
  have t1 : ∑ k ∈ B, ∑ n ∈ B, F (k - n) * (P k * P n) ≤ W * Y := by
    calc _ ≤ ∑ k ∈ B, ∑ n ∈ B, (F (k - n) * P k ^ 2 / 2 + F (k - n) * P n ^ 2 / 2) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun n _ => by
            have := mul_le_mul_of_nonneg_left (two_mul_le' (P k) (P n)) (hF0 (k - n))
            linarith
      _ = ∑ k ∈ B, (∑ n ∈ B, F (k - n)) * (P k ^ 2 / 2) + ∑ n ∈ B, (∑ k ∈ B, F (k - n)) * (P n ^ 2 / 2) := by
          simp only [Finset.sum_add_distrib]
          congr 1
          · exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ k ∈ B, W * (P k ^ 2 / 2) + ∑ n ∈ B, W * (P n ^ 2 / 2) := by
          gcongr with k _ n _
          · exact s2 hF0 hsF k
          · exact s1 hF0 hsF n
      _ = W * ∑ k ∈ B, P k ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ W * Y := by
          gcongr
          exact (sB hsq hsP).trans_eq hY
  have t2 : ∑ k ∈ B, ∑ n ∈ B, P (k - n) * (P k * F n) ≤ W * Y := by
    calc _ ≤ ∑ k ∈ B, ∑ n ∈ B, (P (k - n) ^ 2 * (F n / 2) + F n * (P k ^ 2 / 2)) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun n _ => by
            have := mul_le_mul_of_nonneg_left (two_mul_le' (P (k - n)) (P k)) (hF0 n)
            linarith
      _ = ∑ n ∈ B, (∑ k ∈ B, P (k - n) ^ 2) * (F n / 2) + (∑ n ∈ B, F n) * ((∑ k ∈ B, P k ^ 2) / 2) := by
          simp only [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
          · rw [Finset.sum_div, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
      _ ≤ ∑ n ∈ B, Y * (F n / 2) + W * (Y / 2) := by
          have b1 : ∑ k ∈ B, P k ^ 2 ≤ Y := (sB hsq hsP).trans_eq hY
          have b2 : ∑ n ∈ B, F n ≤ W := sB hF0 hsF
          have b3 : ∀ n, 0 ≤ F n / 2 := fun n => div_nonneg (hF0 n) zero_le_two
          refine add_le_add (Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right ?_ (b3 n)) ?_
          · exact (s1 (f := fun k => P k ^ 2) hsq hsP n).trans_eq hY
          · exact mul_le_mul b2 (by linarith) (div_nonneg (Finset.sum_nonneg fun k _ => hsq k) zero_le_two) hW0
      _ ≤ W * Y := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
          nlinarith [mul_le_mul_of_nonneg_left (sB hF0 hsF) hY0]
  have hneg : ∀ k n, P (n - k) = P (k - n) := fun k n => by
    have h : am u (n - k) = am u (k - n) := by
      rw [am, am, ← neg_sub k n]
      simp only [vecNormSq3, hR (k - n), norm_star]
    simp only [P, h, wt_neg_sub k n]
  have t3 : ∑ k ∈ B, ∑ n ∈ B, P (k - n) * (P n * F k) ≤ W * Y := by
    rw [Finset.sum_comm]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_) t2
    rw [hneg]
  -- the antisymmetric form
  have hsum : (∑ k ∈ B, (sobolevWeight3 k : ℂ) ^ m * vecInner3 (advectMode3 u u k) (u k)).re =
      2⁻¹ * ∑ k ∈ B, ∑ n ∈ B, (sobolevWeight3 k ^ m - sobolevWeight3 n ^ m) * term u k n := by
    rw [Complex.re_sum, Finset.sum_congr rfl fun k _ => inner_eq_sum hS m k]
    have h2 : ∑ k ∈ B, ∑ n ∈ B, sobolevWeight3 n ^ m * term u k n =
        -∑ k ∈ B, ∑ n ∈ B, sobolevWeight3 k ^ m * term u k n := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun n _ => by rw [term_antisymm hR hD]; ring
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [h2]
    ring
  have hone : ∀ k n, |(sobolevWeight3 k ^ m - sobolevWeight3 n ^ m) * term u k n| ≤ 2 * Real.pi * (m * 2 ^ m) *
      (F (k - n) * (P k * P n) + P (k - n) * (P k * F n) + P (k - n) * (P n * F k)) := fun k n => by
    have h1 := weight_diff_le (m := m) (by omega) (wt_nonneg k) (wt_nonneg n) (wt_nonneg (k - n)) (wt_le_add k n)
      (by rw [← wt_neg_sub]; exact wt_le_add n k)
    simp only [pow_mul, wt_sq] at h1
    have h0 : 0 ≤ 2 * Real.pi * (am u (k - n) * (am u n * am u k)) := by
      have := am_nonneg u
      have := Real.pi_pos
      exact mul_nonneg (by positivity) (mul_nonneg (am_nonneg _ _) (mul_nonneg (am_nonneg _ _) (am_nonneg _ _)))
    rw [abs_mul]
    calc _ ≤ |sobolevWeight3 k ^ m - sobolevWeight3 n ^ m| *
          (2 * Real.pi * (am u (k - n) * min (wt k) (wt n) * (am u n * am u k))) :=
          mul_le_mul_of_nonneg_left (abs_term_le hD k n) (abs_nonneg _)
      _ = |sobolevWeight3 k ^ m - sobolevWeight3 n ^ m| * min (wt k) (wt n) *
          (2 * Real.pi * (am u (k - n) * (am u n * am u k))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 h0
      _ = _ := by simp only [F, P]; ring
  rw [hsum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  calc _ ≤ 2⁻¹ * ∑ k ∈ B, ∑ n ∈ B, 2 * Real.pi * (m * 2 ^ m) *
        (F (k - n) * (P k * P n) + P (k - n) * (P k * F n) + P (k - n) * (P n * F k)) := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => hone k n)
    _ = Real.pi * (m * 2 ^ m) * (∑ k ∈ B, ∑ n ∈ B, F (k - n) * (P k * P n) +
        ∑ k ∈ B, ∑ n ∈ B, P (k - n) * (P k * F n) + ∑ k ∈ B, ∑ n ∈ B, P (k - n) * (P n * F k)) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        ring
    _ ≤ Real.pi * (m * 2 ^ m) * (3 * (W * Y)) := by
        gcongr
        linarith
    _ ≤ Real.pi * (m * 2 ^ m) * (3 * (C * √(sobolevNormSq3 3 u) * Y)) := by gcongr
    _ = _ := by ring

/-! ### One time and one bound for all cut-offs -/

private lemma eq_sum {N : ℕ} {u : Mode3} (hu : SupportedIn3 N u) (m : ℕ) :
    sobolevNormSq3 (m : ℝ) u = ∑ k ∈ freqBox3 N, sobolevWeight3 k ^ m * vecNormSq3 (u k) := by
  simp only [sobolevNormSq3_eq_sum hu, Real.rpow_natCast]

/-- The `H^m` norm grows at most like `√(H³) · H^m`, with friction or without. -/
private lemma exists_growth (m : ℕ) (hm : 3 ≤ m) : ∃ C : ℝ, 0 < C ∧ ∀ (nu : ℝ) (N : ℕ) (u₀ : Mode3) (u : ℝ → Mode3),
    0 ≤ nu → IsGalerkinSol3 N nu u₀ u → ∀ t, 0 ≤ t →
    ∃ d, HasDerivWithinAt (fun τ => sobolevNormSq3 m (u τ)) d (Ici 0) t ∧
      d ≤ C * √(sobolevNormSq3 3 (u t)) * sobolevNormSq3 m (u t) := by
  obtain ⟨C, hC, h⟩ := galerkin3_nonlin_Hm m hm
  refine ⟨2 * C, by positivity, fun nu N u₀ u hnu hsol t ht => ?_⟩
  obtain ⟨hS, hR, hD⟩ := hsol.1 t ht
  refine ⟨_, (galerkin3_weighted_hasDerivWithinAt hsol (fun k => sobolevWeight3 k ^ m) ht).congr
    (fun τ hτ => eq_sum (hsol.1 τ hτ).1 m) (eq_sum hS m), ?_⟩
  have h1 := (abs_le.1 (h N (u t) hS hR hD)).1
  rw [Complex.re_sum] at h1
  have h2 : ∀ k ∈ freqBox3 N, sobolevWeight3 k ^ m *
      (-(2 * (nu * (2 * Real.pi) ^ 2)) * (freqNormSq3 k * vecNormSq3 (u t k)) -
      2 * (vecInner3 (advectMode3 (u t) (u t) k) (u t k)).re) ≤
      -2 * ((sobolevWeight3 k : ℂ) ^ m * vecInner3 (advectMode3 (u t) (u t) k) (u t k)).re := fun k _ => by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    have h3 : 0 ≤ sobolevWeight3 k ^ m * ((nu * (2 * Real.pi) ^ 2) * (freqNormSq3 k * vecNormSq3 (u t k))) :=
      mul_nonneg (pow_nonneg (sobolevWeight3_pos k).le _) (mul_nonneg (by positivity)
        (mul_nonneg (freqNormSq3_nonneg k) (vecNormSq3_nonneg _)))
    linarith
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum]
  linarith

/-- **E2.** One time and one bound in every `H^m` for all cut-offs. The time depends only on the `H³` norm of the
start. -/
theorem galerkin3_Hm_local (R : ℝ) : ∃ T : ℝ, 0 < T ∧ ∀ u₀ : Mode3, RapidDecay3 u₀ → sobolevNormSq3 3 u₀ ≤ R →
    ∀ m : ℕ, ∃ M : ℝ, ∀ (nu : ℝ) (N : ℕ) (u : ℝ → Mode3), 0 ≤ nu → IsGalerkinSol3 N nu u₀ u →
      ∀ t ∈ Icc 0 T, sobolevNormSq3 m (u t) ≤ M := by
  obtain ⟨C, hC, h3⟩ := exists_growth 3 le_rfl
  set A := max R 0 with hAdef
  have hA : 0 ≤ A := le_max_right _ _
  have hTpos : 0 < ((1 + A) ^ 1)⁻¹ / 2 / C := by positivity
  refine ⟨((1 + A) ^ 1)⁻¹ / 2 / C, hTpos, fun u₀ hu₀ hR m => ?_⟩
  set T := ((1 + A) ^ 1)⁻¹ / 2 / C with hTdef
  have hH3 : ∀ (nu : ℝ) (N : ℕ) (u : ℝ → Mode3), 0 ≤ nu → IsGalerkinSol3 N nu u₀ u →
      ∀ t ∈ Icc 0 T, sobolevNormSq3 3 (u t) ≤ 2 * (1 + A) := fun nu N u hnu hsol t ht => by
    have hb := (barrier_bound (n := 1) (a := 1) (K := C) (R := A) (T := T) (y := fun t => sobolevNormSq3 3 (u t))
      (z := fun _ => 0) le_rfl one_pos hC hA hTpos.le (by rw [hTdef]; push_cast; field_simp; rfl)
      (galerkin3_sobolevNormSq3_continuousOn hsol 3) continuousOn_const (fun t => sobolevNormSq3_nonneg _ _)
      (fun _ => le_rfl)
      ((galerkin3_sobolevNormSq3_zero_le hsol (by simpa using hu₀ 3)).trans (hR.trans (le_max_left _ _)))
      fun t ht => ?_).1 t ht
    · linarith
    · obtain ⟨d, hd, hle⟩ := h3 nu N u₀ u hnu hsol t ht
      push_cast at hd hle
      refine ⟨d, hd, hle.trans ?_⟩
      have hy := sobolevNormSq3_nonneg 3 (u t)
      generalize sobolevNormSq3 3 (u t) = y at hy ⊢
      have hs : √y ≤ 1 + y := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      have : √y * y ≤ (1 + y) * (1 + y) := mul_le_mul hs (by linarith) hy (by linarith)
      calc C * √y * y = C * (√y * y) := by ring
        _ ≤ C * ((1 + y) * (1 + y)) := mul_le_mul_of_nonneg_left this hC.le
        _ = _ := by ring
  obtain ⟨K, hK, hm⟩ := exists_growth (max m 3) (le_max_right _ _)
  refine ⟨sobolevNormSq3 (max m 3 : ℕ) u₀ * Real.exp (K * √(2 * (1 + A)) * T), fun nu N u hnu hsol t ht => ?_⟩
  refine (sobolevNormSq3_mono (s := (m : ℝ)) (r := ((max m 3 : ℕ) : ℝ)) (Nat.cast_le.2 (le_max_left m 3))
    (memH3_of_supportedIn3 (hsol.1 t ht.1).1 _)).trans ?_
  refine (LeanBoard.NS2D.gronwall_integral_bound (nu := 0) (G := K * √(2 * (1 + A)) * T) hTpos.le
    (galerkin3_sobolevNormSq3_continuousOn hsol (max m 3 : ℕ)) (z := fun _ => 0) continuousOn_const
    (g := fun _ => K * √(2 * (1 + A))) continuousOn_const (fun t => sobolevNormSq3_nonneg _ _) (fun _ => le_rfl)
    (fun _ => by positivity) le_rfl (galerkin3_sobolevNormSq3_zero_le hsol (hu₀ _)) 
    (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm])
    fun t ht => ?_).1 t ht
  obtain ⟨d, hd, hle⟩ := hm nu N u₀ u hnu hsol t ht.1
  refine ⟨d, hd, ?_⟩
  rw [zero_mul, add_zero]
  refine hle.trans (mul_le_mul_of_nonneg_right ?_ (sobolevNormSq3_nonneg _ _))
  gcongr
  exact hH3 nu N u hnu hsol t ht

/-- **E3.** Smooth periodic flows without friction in space, for a time that depends only on the `H³` norm. -/
theorem euler3_local (R : ℝ) : ∃ T : ℝ, 0 < T ∧ ∀ (u₀ : Space 3 → Space 3) (m₀ : Mode3), RapidDecay3 m₀ →
    IsRealMode3 m₀ → IsDivFreeMode3 m₀ → (∀ x, evalMode3 m₀ x = u₀ x) → sobolevNormSq3 3 m₀ ≤ R →
    ∃ v p, LocalNavierStokesPeriodic 0 T u₀ v p := by
  obtain ⟨T, hT, h⟩ := galerkin3_Hm_local R
  refine ⟨T, hT, fun u₀ m₀ hdec hreal hdiv heval hR => ?_⟩
  obtain ⟨vHat, hv_reg, hv_init, hv_smooth, hv_dt, hv_ode⟩ := diagonal_limit_modes3_of_Hm le_rfl hT hdec hreal hdiv
    fun m => (h m₀ hdec hR m).imp fun M hM N u hu => hM 0 N u le_rfl hu
  exact reconstruct_solution3 hT heval hv_reg hv_init hv_smooth hv_dt hv_ode

end LeanBoard.Euler2D
