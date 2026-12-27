import Mathlib
import LeanBoard.NS3D.LocalUniform
import LeanBoard.NS3D.LocalBootstrap

/-!
# X2 and X3: a local time that depends only on the `H¹` norm of the start

With `X`, `Y`, `D` the squared norms in `H¹`, `H²`, `H³` and `a = ν(2π)²`:
`X' + a Y ≤ K (1 + X)^5`, and, as long as `X ≤ M`, `Y' + a D ≤ (K₀ + K₁ Y) Y` with `∫ Y ≤ M`.
Both rest on `(∑ |u(k)|)² ≤ C (η Y + η⁻³ X)` for every `η > 0`, which holds because `∑ (1 + |k|²)^(-7/4)` converges
in three dimensions. Statements: `LeanBoard/Drafts/NSExtend.lean`; plan: `plan/ns-next.md`, Phase 2.
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian ENNReal

namespace LeanBoard.NS3D

/-! ### The coefficients are summable, with a small factor before the higher norm -/

private lemma summable_int_weight {b : ℝ} (hb : 1 / 2 < b) : Summable fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ (-b) := by
  have h1 : Summable fun n : ℤ => |(n : ℝ)| ^ (-(2 * b)) := Real.summable_abs_int_rpow (by linarith)
  have h2 : Summable fun n : ℤ => if n = 0 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => if_neg (by simpa using hn)
  refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (by positivity) _) (fun n => ?_) (h1.add h2)
  by_cases hn : n = 0
  · subst hn
    have : 0 ≤ |((0 : ℤ) : ℝ)| ^ (-(2 * b)) := Real.rpow_nonneg (abs_nonneg _) _
    simpa using this
  · have hp : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
    rw [if_neg hn, add_zero, show -(2 * b) = 2 * -b by ring, Real.rpow_mul hp.le, Real.rpow_two, sq_abs]
    exact Real.rpow_le_rpow_of_nonpos (by rw [← sq_abs]; positivity) (by linarith) (by linarith)

private lemma summable_mul_prod {ι : Type*} {f : ℤ → ℝ} {g : ι → ℝ} (h0 : ∀ n, 0 ≤ f n) (g0 : ∀ n, 0 ≤ g n)
    (hf : Summable f) (hg : Summable g) : Summable fun q : ℤ × ι => f q.1 * g q.2 :=
  Summable.mul_of_nonneg hf hg h0 g0

private lemma split_injective : Function.Injective fun k : Freq3 => (k 0, (k 1, k 2)) := fun k l h => by
  simp only [Prod.mk.injEq] at h
  funext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private lemma summable_split {g : ℤ × (ℤ × ℤ) → ℝ} (h : Summable g) :
    Summable (g ∘ fun k : Freq3 => (k 0, (k 1, k 2))) := h.comp_injective split_injective

private lemma summable_prod3 {f : ℤ → ℝ} (h0 : ∀ n, 0 ≤ f n) (hf : Summable f) :
    Summable fun k : Freq3 => f (k 0) * (f (k 1) * f (k 2)) :=
  summable_split (g := fun q => f q.1 * (f q.2.1 * f q.2.2))
    (summable_mul_prod (g := fun q : ℤ × ℤ => f q.1 * f q.2) h0 (fun q => mul_nonneg (h0 _) (h0 _)) hf
      (summable_mul_prod h0 h0 hf hf))

/-- `∑_{k ∈ ℤ³} (1 + |k|²)^(-s)` converges for every `s > 3/2`. -/
theorem summable_sobolevWeight3_rpow {s : ℝ} (hs : 3 / 2 < s) :
    Summable fun k : Freq3 => sobolevWeight3 k ^ (-s) := by
  have h0 : ∀ n : ℤ, 0 ≤ (1 + (n : ℝ) ^ 2) ^ (-(s / 3)) := fun n => Real.rpow_nonneg (by positivity) _
  refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (sobolevWeight3_pos k).le _) (fun k => ?_)
    (summable_prod3 h0 (summable_int_weight (b := s / 3) (by linarith)))
  have hw := sobolevWeight3_pos k
  have one : ∀ i, 1 + (k i : ℝ) ^ 2 ≤ sobolevWeight3 k →
      sobolevWeight3 k ^ (-(s / 3)) ≤ (1 + (k i : ℝ) ^ 2) ^ (-(s / 3)) := fun i h =>
    Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)
  have e : sobolevWeight3 k ^ (-s) =
      sobolevWeight3 k ^ (-(s / 3)) * (sobolevWeight3 k ^ (-(s / 3)) * sobolevWeight3 k ^ (-(s / 3))) := by
    rw [← Real.rpow_add hw, ← Real.rpow_add hw]
    congr 1
    ring
  rw [e]
  have p := Real.rpow_nonneg hw.le (-(s / 3))
  have hd : sobolevWeight3 k = 1 + ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2) := rfl
  have a0 := sq_nonneg (k 0 : ℝ)
  have a1 := sq_nonneg (k 1 : ℝ)
  have a2 := sq_nonneg (k 2 : ℝ)
  exact mul_le_mul (one 0 (by linarith)) (mul_le_mul (one 1 (by linarith)) (one 2 (by linarith)) p (h0 _))
    (mul_nonneg p p) (h0 _)

private lemma weight_interp {w η : ℝ} (hw : 0 < w) (hη : 0 < η) :
    w ^ (7 / 4 : ℝ) ≤ η * w ^ 2 + η⁻¹ ^ 3 * w := by
  set x := w ^ (1 / 4 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hw _
  have e7 : w ^ (7 / 4 : ℝ) = x ^ 7 := by rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hw.le]; norm_num
  have e4 : w = x ^ 4 := by rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hw.le]; norm_num
  rw [e7]
  conv_rhs => rw [e4]
  have hy : (η * x) ^ 3 ≤ (η * x) ^ 4 + 1 := by
    have h0 : 0 < η * x := by positivity
    rcases le_total (η * x) 1 with h | h
    · linarith [pow_le_one₀ (n := 3) h0.le h, pow_pos h0 4]
    · linarith [pow_le_pow_right₀ h (show 3 ≤ 4 by norm_num)]
  have h1 : η * (x ^ 4) ^ 2 + η⁻¹ ^ 3 * x ^ 4 - x ^ 7 = η⁻¹ ^ 3 * x ^ 4 * ((η * x) ^ 4 + 1 - (η * x) ^ 3) := by
    field_simp
  have h2 : 0 ≤ η⁻¹ ^ 3 * x ^ 4 * ((η * x) ^ 4 + 1 - (η * x) ^ 3) := by
    have : 0 ≤ (η * x) ^ 4 + 1 - (η * x) ^ 3 := by linarith
    positivity
  linarith

/-- `(∑ (1 + |k|²)^(j/2) |u(k)|)² ≤ K (η |u|²_{H^(j+2)} + η⁻³ |u|²_{H^(j+1)})` for every `η > 0`. -/
private lemma exists_l1_interp : ∃ K : ℝ, 0 < K ∧ ∀ (j : ℕ) (s r : ℝ), s = (j + 1 : ℕ) → r = (j + 2 : ℕ) →
    ∀ u : Mode3, MemH3 r u → ∀ η : ℝ, 0 < η →
      (∑' k, eJ3 k ^ j * eA3 u k) ^ 2 ≤
        ENNReal.ofReal (K * (η * sobolevNormSq3 r u + η⁻¹ ^ 3 * sobolevNormSq3 s u)) := by
  have hK := summable_sobolevWeight3_rpow (s := 7 / 4) (by norm_num)
  have hK0 : ∀ k : Freq3, 0 ≤ sobolevWeight3 k ^ (-(7 / 4 : ℝ)) := fun k =>
    Real.rpow_nonneg (sobolevWeight3_pos k).le _
  have hKt : 0 ≤ ∑' k : Freq3, sobolevWeight3 k ^ (-(7 / 4 : ℝ)) := tsum_nonneg hK0
  refine ⟨(∑' k : Freq3, sobolevWeight3 k ^ (-(7 / 4 : ℝ))) + 1, by positivity, ?_⟩
  rintro j s r rfl rfl u hu η hη
  have hu1 : MemH3 ((j + 1 : ℕ) : ℝ) u := hu.mono (by push_cast; linarith)
  have hsum : Summable fun k => η * (sobolevWeight3 k ^ ((j + 2 : ℕ) : ℝ) * vecNormSq3 (u k)) +
      η⁻¹ ^ 3 * (sobolevWeight3 k ^ ((j + 1 : ℕ) : ℝ) * vecNormSq3 (u k)) := (hu.mul_left η).add (hu1.mul_left _)
  have hts : ∑' k, (η * (sobolevWeight3 k ^ ((j + 2 : ℕ) : ℝ) * vecNormSq3 (u k)) +
      η⁻¹ ^ 3 * (sobolevWeight3 k ^ ((j + 1 : ℕ) : ℝ) * vecNormSq3 (u k))) =
      η * sobolevNormSq3 ((j + 2 : ℕ) : ℝ) u + η⁻¹ ^ 3 * sobolevNormSq3 ((j + 1 : ℕ) : ℝ) u := by
    rw [(hu.mul_left η).tsum_add (hu1.mul_left _), tsum_mul_left, tsum_mul_left]
    rfl
  have h := ennreal_tsum_mul_sq_le (fun k : Freq3 => ENNReal.ofReal (sobolevWeight3 k ^ (-(7 / 4 : ℝ))))
    fun k => ENNReal.ofReal (sobolevWeight3 k ^ (7 / 4 : ℝ)) * (eJ3 k ^ j * eA3 u k)
  have hc : ∀ k : Freq3, ENNReal.ofReal (sobolevWeight3 k ^ (-(7 / 4 : ℝ))) *
      ENNReal.ofReal (sobolevWeight3 k ^ (7 / 4 : ℝ)) = 1 := fun k => by
    rw [← ENNReal.ofReal_mul (hK0 k), ← Real.rpow_add (sobolevWeight3_pos k)]
    norm_num
  have h1 : ∀ k, ENNReal.ofReal (sobolevWeight3 k ^ (-(7 / 4 : ℝ))) *
      (ENNReal.ofReal (sobolevWeight3 k ^ (7 / 4 : ℝ)) * (eJ3 k ^ j * eA3 u k)) = eJ3 k ^ j * eA3 u k := fun k => by
    rw [← mul_assoc, hc, one_mul]
  have h2 : ∀ k, ENNReal.ofReal (sobolevWeight3 k ^ (-(7 / 4 : ℝ))) *
      (ENNReal.ofReal (sobolevWeight3 k ^ (7 / 4 : ℝ)) * (eJ3 k ^ j * eA3 u k)) ^ 2 ≤
      ENNReal.ofReal (η * (sobolevWeight3 k ^ ((j + 2 : ℕ) : ℝ) * vecNormSq3 (u k)) +
        η⁻¹ ^ 3 * (sobolevWeight3 k ^ ((j + 1 : ℕ) : ℝ) * vecNormSq3 (u k))) := fun k => by
    have hw := sobolevWeight3_pos k
    calc _ = (ENNReal.ofReal (sobolevWeight3 k ^ (-(7 / 4 : ℝ))) * ENNReal.ofReal (sobolevWeight3 k ^ (7 / 4 : ℝ))) *
          (ENNReal.ofReal (sobolevWeight3 k ^ (7 / 4 : ℝ)) * (eJ3 k ^ j * eA3 u k) ^ 2) := by ring
      _ = ENNReal.ofReal (sobolevWeight3 k ^ (7 / 4 : ℝ) * (sobolevWeight3 k ^ (j : ℝ) * vecNormSq3 (u k))) := by
          rw [hc, one_mul, ← ofReal_sobolev_term3, ← ENNReal.ofReal_mul (Real.rpow_nonneg hw.le _)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 := mul_le_mul_of_nonneg_right (weight_interp hw hη) (sobolev_term3_nonneg j u k)
          refine h3.trans_eq ?_
          simp only [Real.rpow_natCast]
          ring
  simp only [h1] at h
  refine h.trans ((mul_le_mul_right (tsum_le_tsum h2) _).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg hK0 hK, ← ENNReal.ofReal_tsum_of_nonneg (fun k => ?_) hsum,
    ← ENNReal.ofReal_mul hKt, hts]
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) ?_)
    have := sobolevNormSq3_nonneg ((j + 2 : ℕ) : ℝ) u
    have := sobolevNormSq3_nonneg ((j + 1 : ℕ) : ℝ) u
    positivity
  · have := sobolev_term3_nonneg ((j + 2 : ℕ) : ℝ) u k
    have := sobolev_term3_nonneg ((j + 1 : ℕ) : ℝ) u k
    positivity

/-! ### The nonlinearity in `L²` and in `H¹` -/

private lemma eP3_ne_top : eP3 ≠ ⊤ := ENNReal.mul_ne_top eNorm_ne_top (by norm_num)

private lemma advect_pointwise (r : ℕ) (u : Mode3) (k : Freq3) :
    (eJ3 k ^ r * eA3 (advectMode3 u u) k) ^ 2 ≤
      3 * eP3 ^ 2 * (eJ3 k ^ r * ∑' m, eA3 u m * (eJ3 (k - m) * eA3 u (k - m))) ^ 2 := by
  rw [mul_pow, eA3_sq_eq]
  calc _ ≤ (eJ3 k ^ r) ^ 2 * ((eP3 * ∑' m, eA3 u m * (eJ3 (k - m) * eA3 u (k - m))) ^ 2 +
        (eP3 * ∑' m, eA3 u m * (eJ3 (k - m) * eA3 u (k - m))) ^ 2 +
        (eP3 * ∑' m, eA3 u m * (eJ3 (k - m) * eA3 u (k - m))) ^ 2) := by
        gcongr <;> exact enorm_advectMode3_le u u k _
    _ = _ := by ring

/-- `|(u·∇)u|²_{L²} ≤ C (η |u|²_{H²} + η⁻³ |u|²_{H¹}) |u|²_{H¹}` for every `η > 0`. -/
private lemma exists_advect_L2 : ∃ C : ℝ, 0 < C ∧ ∀ u : Mode3, MemH3 2 u → ∀ η : ℝ, 0 < η →
    MemH3 0 (advectMode3 u u) ∧ sobolevNormSq3 0 (advectMode3 u u) ≤
      C * ((η * sobolevNormSq3 2 u + η⁻¹ ^ 3 * sobolevNormSq3 1 u) * sobolevNormSq3 1 u) := by
  obtain ⟨K, hK, hl⟩ := exists_l1_interp
  have hDt : 3 * eP3 ^ 2 ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top eP3_ne_top)
  refine ⟨((3 * eP3 ^ 2).toReal + 1) * K, by positivity, fun u hu η hη => ?_⟩
  have hu1 : MemH3 1 u := hu.mono (by norm_num)
  have n1 := sobolevNormSq3_nonneg 1 u
  have n2 := sobolevNormSq3_nonneg 2 u
  have h0 := hl 0 1 2 (by norm_num) (by norm_num) u hu η hη
  simp only [pow_zero, one_mul] at h0
  set S : ℝ := η * sobolevNormSq3 2 u + η⁻¹ ^ 3 * sobolevNormSq3 1 u with hS
  have hS0 : 0 ≤ S := by positivity
  have key : ∑' k, (eJ3 k ^ 0 * eA3 (advectMode3 u u) k) ^ 2 ≤
      3 * eP3 ^ 2 * ENNReal.ofReal (K * S * sobolevNormSq3 1 u) := by
    refine (tsum_le_tsum (advect_pointwise 0 u)).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by positivity), ← tsum_eJ3_eA3 1 (by norm_num) hu1]
    gcongr
    simp only [pow_zero, one_mul, pow_one]
    exact (ennreal_young (eA3 u) fun n => eJ3 n * eA3 u n).trans (by gcongr)
  have hm := memH3_of_tsum_ne_top 0 (ne_top_of_le_ne_top (ENNReal.mul_ne_top hDt ENNReal.ofReal_ne_top) key)
  rw [Nat.cast_zero] at hm
  refine ⟨hm, ?_⟩
  rw [tsum_eJ3_eA3 0 (by norm_num) hm, ← ENNReal.ofReal_toReal hDt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  have : 0 ≤ K * S * sobolevNormSq3 1 u := by positivity
  linarith

/-- `|(u·∇)u|²_{H¹} ≤ C ((η |u|²_{H³} + η⁻³ |u|²_{H²}) |u|²_{H¹} + |u|²_{H²} |u|²_{H²})` for every `η > 0`. -/
private lemma exists_advect_H1 : ∃ C : ℝ, 0 < C ∧ ∀ u : Mode3, MemH3 3 u → ∀ η : ℝ, 0 < η →
    MemH3 1 (advectMode3 u u) ∧ sobolevNormSq3 1 (advectMode3 u u) ≤
      C * ((η * sobolevNormSq3 3 u + η⁻¹ ^ 3 * sobolevNormSq3 2 u) * sobolevNormSq3 1 u +
        sobolevNormSq3 2 u * sobolevNormSq3 2 u) := by
  obtain ⟨K, hK, hl⟩ := exists_l1_interp
  set D : ℝ≥0∞ := 3 * eP3 ^ 2 * ((4 ^ 1) ^ 2 * 2) with hD
  have hDt : D ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top eP3_ne_top))
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num))) (by norm_num))
  refine ⟨(D.toReal + 1) * (2 * K), by positivity, fun u hu η hη => ?_⟩
  have hu2 : MemH3 2 u := hu.mono (by norm_num)
  have hu1 : MemH3 1 u := hu.mono (by norm_num)
  have n1 := sobolevNormSq3_nonneg 1 u
  have n2 := sobolevNormSq3_nonneg 2 u
  have n3 := sobolevNormSq3_nonneg 3 u
  have h12 : sobolevNormSq3 1 u ≤ sobolevNormSq3 2 u := sobolevNormSq3_mono (by norm_num) hu2
  have h0 := hl 0 1 2 (by norm_num) (by norm_num) u hu2 1 one_pos
  have h1 := hl 1 2 3 (by norm_num) (by norm_num) u hu η hη
  simp only [pow_zero, one_mul, inv_one, one_pow] at h0
  simp only [pow_one] at h1
  set S : ℝ := η * sobolevNormSq3 3 u + η⁻¹ ^ 3 * sobolevNormSq3 2 u with hS
  have hS0 : 0 ≤ S := by positivity
  have h2 : (∑' k, eA3 u k) ^ 2 ≤ ENNReal.ofReal (2 * K * sobolevNormSq3 2 u) :=
    h0.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  have e2 : ∑' k, (eJ3 k ^ 1 * (eJ3 k * eA3 u k)) ^ 2 = ENNReal.ofReal (sobolevNormSq3 2 u) := by
    rw [← tsum_eJ3_eA3 2 (by norm_num) hu2]
    exact tsum_congr fun k => by ring
  have key : ∑' k, (eJ3 k ^ 1 * eA3 (advectMode3 u u) k) ^ 2 ≤
      D * ENNReal.ofReal (K * S * sobolevNormSq3 1 u + 2 * K * sobolevNormSq3 2 u * sobolevNormSq3 2 u) := by
    refine (tsum_le_tsum (advect_pointwise 1 u)).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := K * S) (by positivity),
      ENNReal.ofReal_mul (p := 2 * K * sobolevNormSq3 2 u) (by positivity),
      hD, mul_assoc (3 * eP3 ^ 2)]
    gcongr
    refine (weighted_conv_le3 1 (eA3 u) fun n => eJ3 n * eA3 u n).trans ?_
    rw [e2, tsum_eJ3_eA3 1 (by norm_num) hu1]
    gcongr
  have hm := memH3_of_tsum_ne_top 1 (ne_top_of_le_ne_top (ENNReal.mul_ne_top hDt ENNReal.ofReal_ne_top) key)
  rw [Nat.cast_one] at hm
  refine ⟨hm, ?_⟩
  rw [tsum_eJ3_eA3 1 (by norm_num) hm, ← ENNReal.ofReal_toReal hDt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  have a1 : 0 ≤ K * (S * sobolevNormSq3 1 u) := by positivity
  have a2 : 0 ≤ K * (sobolevNormSq3 2 u * sobolevNormSq3 2 u) := by positivity
  have a3 := mul_nonneg (ENNReal.toReal_nonneg (a := D)) a1
  linarith

/-! ### The two differential inequalities -/

/-- The right side of the weighted energy identity in `H^s`, with the nonlinearity one level lower and the solution one
level higher. -/
private lemma energy_rhs_le {N : ℕ} {u : Mode3} (hS : SupportedIn3 N u) {s r l : ℝ} (hr : r = s + 1) (hl : s = l + 1)
    (hB : MemH3 l (advectMode3 u u)) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∑ k ∈ freqBox3 N, sobolevWeight3 k ^ s * (-(2 * a) * (freqNormSq3 k * vecNormSq3 (u k)) -
        2 * (vecInner3 (advectMode3 u u k) (u k)).re) ≤
      -(2 * a) * (sobolevNormSq3 r u - sobolevNormSq3 s u) +
        (ε⁻¹ * sobolevNormSq3 l (advectMode3 u u) + ε * sobolevNormSq3 r u) := by
  have h1 : ∑ k ∈ freqBox3 N, sobolevWeight3 k ^ l * vecNormSq3 (advectMode3 u u k) ≤
      sobolevNormSq3 l (advectMode3 u u) := hB.sum_le_tsum _ fun k _ => sobolev_term3_nonneg l _ k
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left h1 (inv_pos.2 hε).le) le_rfl))
  rw [sobolevNormSq3_eq_sum hS r, sobolevNormSq3_eq_sum hS s, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hw := sobolevWeight3_pos k
  have er : sobolevWeight3 k ^ r = sobolevWeight3 k ^ s * sobolevWeight3 k := by
    rw [hr, Real.rpow_add hw, Real.rpow_one]
  have es : sobolevWeight3 k ^ s = sobolevWeight3 k ^ l * sobolevWeight3 k := by
    rw [hl, Real.rpow_add hw, Real.rpow_one]
  have h2 := mul_le_mul_of_nonneg_left (neg_two_re_vecInner3_le (ε := ε⁻¹ * (sobolevWeight3 k)⁻¹) (by positivity)
    (advectMode3 u u k) (u k)) (Real.rpow_nonneg hw.le s)
  have e3 : sobolevWeight3 k ^ s * (ε⁻¹ * (sobolevWeight3 k)⁻¹ * vecNormSq3 (advectMode3 u u k) +
      (ε⁻¹ * (sobolevWeight3 k)⁻¹)⁻¹ * vecNormSq3 (u k)) =
      ε⁻¹ * (sobolevWeight3 k ^ l * vecNormSq3 (advectMode3 u u k)) +
        ε * (sobolevWeight3 k ^ r * vecNormSq3 (u k)) := by
    rw [er, mul_inv, inv_inv, inv_inv, es]
    field_simp
  rw [e3] at h2
  have e4 : sobolevWeight3 k ^ r * vecNormSq3 (u k) - sobolevWeight3 k ^ s * vecNormSq3 (u k) =
      sobolevWeight3 k ^ s * (freqNormSq3 k * vecNormSq3 (u k)) := by
    rw [er]
    simp only [sobolevWeight3]
    ring
  rw [e4]
  linarith

/-- `X' + ν(2π)² Y ≤ K (1 + X)^5`, with `K` depending only on `ν`. -/
private theorem exists_H1_riccati {nu : ℝ} (hnu : 0 < nu) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (u₀ : Mode3) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u → ∀ t : ℝ, 0 ≤ t →
      ∃ X' : ℝ, HasDerivWithinAt (fun τ => sobolevNormSq3 1 (u τ)) X' (Ici 0) t ∧
        X' ≤ K * (1 + sobolevNormSq3 1 (u t)) ^ (4 + 1) - nu * (2 * Real.pi) ^ 2 * sobolevNormSq3 2 (u t) := by
  obtain ⟨C, hC, hB⟩ := exists_advect_L2
  set a : ℝ := nu * (2 * Real.pi) ^ 2 with ha_def
  have ha : 0 < a := by positivity
  set b : ℝ := 4 * C / a ^ 2 with hb_def
  have hb : 0 < b := by positivity
  refine ⟨2 * a + 2 / a * C * b ^ 3, by positivity, fun N u₀ u hsol t ht => ?_⟩
  have hS := (hsol.1 t ht).1
  refine ⟨_, (galerkin3_weighted_hasDerivWithinAt hsol (fun k => sobolevWeight3 k ^ (1 : ℝ)) ht).congr
    (fun τ hτ => sobolevNormSq3_eq_sum (hsol.1 τ hτ).1 1) (sobolevNormSq3_eq_sum hS 1), ?_⟩
  have hX := sobolevNormSq3_nonneg 1 (u t)
  have hY := sobolevNormSq3_nonneg 2 (u t)
  have hη : 0 < (b * (1 + sobolevNormSq3 1 (u t)))⁻¹ := by positivity
  obtain ⟨hB1, hB2⟩ := hB (u t) (memH3_of_supportedIn3 hS 2) _ hη
  have h := energy_rhs_le hS (s := 1) (r := 2) (l := 0) (by norm_num) (by norm_num) hB1 a (half_pos ha)
  refine h.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hB2 (inv_pos.2 (half_pos ha)).le
  generalize sobolevNormSq3 0 (advectMode3 (u t) (u t)) = B at *
  generalize sobolevNormSq3 1 (u t) = X at *
  generalize sobolevNormSq3 2 (u t) = Y at *
  have e : (a / 2)⁻¹ * (C * (((b * (1 + X))⁻¹ * Y + (b * (1 + X))⁻¹⁻¹ ^ 3 * X) * X)) =
      a / 2 * Y * (X / (1 + X)) + 2 / a * C * b ^ 3 * ((1 + X) ^ 3 * X ^ 2) := by
    rw [inv_inv, add_mul, mul_add, mul_add]
    congr 1
    · rw [hb_def]
      field_simp
      ring
    · field_simp
  rw [e] at h1
  have h2 : a / 2 * Y * (X / (1 + X)) ≤ a / 2 * Y :=
    mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have h3 : (1 + X) ^ 3 * X ^ 2 ≤ (1 + X) ^ (4 + 1) := by
    calc _ ≤ (1 + X) ^ 3 * (1 + X) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 / a * C * b ^ 3 by positivity)
  have h5 : X ≤ (1 + X) ^ (4 + 1) := by
    linarith [le_self_pow₀ (show 1 ≤ 1 + X by linarith) (show 4 + 1 ≠ 0 by norm_num)]
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * a by positivity)
  generalize (a / 2)⁻¹ * B = V at *
  generalize a / 2 * Y * (X / (1 + X)) = W at *
  generalize 2 / a * C * b ^ 3 = c at *
  generalize (1 + X) ^ 3 * X ^ 2 = Q at *
  generalize (1 + X) ^ (4 + 1) = P at *
  linarith

/-- `Y' + ν(2π)² D ≤ (K + K Y) Y` as long as `X ≤ A`, with `K` depending only on `ν` and `A`. -/
private theorem exists_H2_linear {nu : ℝ} (hnu : 0 < nu) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (u₀ : Mode3) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u → ∀ t : ℝ, 0 ≤ t →
      sobolevNormSq3 1 (u t) ≤ A →
      ∃ Y' : ℝ, HasDerivWithinAt (fun τ => sobolevNormSq3 2 (u τ)) Y' (Ici 0) t ∧
        Y' + nu * (2 * Real.pi) ^ 2 * sobolevNormSq3 3 (u t) ≤
          (K + K * sobolevNormSq3 2 (u t)) * sobolevNormSq3 2 (u t) := by
  obtain ⟨C, hC, hB⟩ := exists_advect_H1
  set a : ℝ := nu * (2 * Real.pi) ^ 2 with ha_def
  have ha : 0 < a := by positivity
  set b : ℝ := 4 * C * (1 + A) / a ^ 2 with hb_def
  have hb : 0 < b := by positivity
  refine ⟨2 * a + 2 / a * C * (b ^ 3 * A) + 2 / a * C, by positivity, fun N u₀ u hsol t ht hXA => ?_⟩
  have hS := (hsol.1 t ht).1
  refine ⟨_, (galerkin3_weighted_hasDerivWithinAt hsol (fun k => sobolevWeight3 k ^ (2 : ℝ)) ht).congr
    (fun τ hτ => sobolevNormSq3_eq_sum (hsol.1 τ hτ).1 2) (sobolevNormSq3_eq_sum hS 2), ?_⟩
  have hX := sobolevNormSq3_nonneg 1 (u t)
  have hY := sobolevNormSq3_nonneg 2 (u t)
  have hD := sobolevNormSq3_nonneg 3 (u t)
  obtain ⟨hB1, hB2⟩ := hB (u t) (memH3_of_supportedIn3 hS 3) _ (inv_pos.2 hb)
  have h := energy_rhs_le hS (s := 2) (r := 3) (l := 1) (by norm_num) (by norm_num) hB1 a (half_pos ha)
  refine (add_le_add h le_rfl).trans ?_
  have h0 := mul_le_mul_of_nonneg_left hB2 (inv_pos.2 (half_pos ha)).le
  generalize sobolevNormSq3 1 (advectMode3 (u t) (u t)) = B at *
  generalize sobolevNormSq3 1 (u t) = X at *
  generalize sobolevNormSq3 2 (u t) = Y at *
  generalize sobolevNormSq3 3 (u t) = D at *
  have h1 : (a / 2)⁻¹ * (C * ((b⁻¹ * D + b⁻¹⁻¹ ^ 3 * Y) * X + Y * Y)) ≤
      (a / 2)⁻¹ * (C * ((b⁻¹ * D + b⁻¹⁻¹ ^ 3 * Y) * A + Y * Y)) := by gcongr
  have e : (a / 2)⁻¹ * (C * ((b⁻¹ * D + b⁻¹⁻¹ ^ 3 * Y) * A + Y * Y)) =
      a / 2 * D * (A / (1 + A)) + 2 / a * C * (b ^ 3 * A) * Y + 2 / a * C * Y * Y := by
    have e1 : (a / 2)⁻¹ * (C * (b⁻¹ * D * A)) = a / 2 * D * (A / (1 + A)) := by
      rw [hb_def]
      field_simp
      ring
    rw [inv_inv, ← e1]
    field_simp
  rw [e] at h1
  have h2 : a / 2 * D * (A / (1 + A)) ≤ a / 2 * D :=
    mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have h3 : 0 ≤ (2 * a + 2 / a * C * (b ^ 3 * A)) * Y * Y := by positivity
  have h4 : 0 ≤ 2 / a * C * Y := by positivity
  linarith

/-! ### The statements -/

/-- **X2:** the local `H¹` bound; the time depends only on `ν` and a bound of `|u₀|²_{H¹}`. -/
theorem galerkin3_local_H1_bound_uniform {nu : ℝ} (hnu : 0 < nu) (R : ℝ) :
    ∃ T M : ℝ, 0 < T ∧ 0 ≤ M ∧ ∀ u₀ : Mode3, MemH3 1 u₀ → sobolevNormSq3 1 u₀ ≤ R →
      ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
        (∀ t ∈ Icc 0 T, sobolevNormSq3 1 (u t) ≤ M) ∧
        (∫ t in Icc 0 T, sobolevNormSq3 2 (u t)) ≤ M := by
  obtain ⟨K, hK, hric⟩ := exists_H1_riccati hnu
  have ha : 0 < nu * (2 * Real.pi) ^ 2 := by positivity
  have hS : 0 ≤ max R 0 := le_max_right _ _
  set S := max R 0
  set T : ℝ := ((1 + S) ^ 4)⁻¹ / 2 / (4 * K) with hTdef
  have hT : 0 < T := by positivity
  set I : ℝ := (S + T * (K * (2 * (1 + S)) ^ (4 + 1))) / (nu * (2 * Real.pi) ^ 2)
  have hI : 0 ≤ I := by positivity
  refine ⟨T, 2 * (1 + S) + I, hT, by positivity, fun u₀ hu₀ hR N u hsol => ?_⟩
  obtain ⟨h1, h2⟩ := barrier_bound (n := 4) (by norm_num) ha hK hS hT.le
    (by rw [hTdef]; apply le_of_eq; push_cast; field_simp)
    (galerkin3_sobolevNormSq3_continuousOn hsol 1) (galerkin3_sobolevNormSq3_continuousOn hsol 2)
    (fun t => sobolevNormSq3_nonneg _ _) (fun t => sobolevNormSq3_nonneg _ _)
    ((galerkin3_sobolevNormSq3_zero_le hsol hu₀).trans (hR.trans (le_max_left _ _))) (hric N u₀ u hsol)
  exact ⟨fun t ht => by linarith [h1 t ht], h2.trans (by linarith)⟩

/-- **X3:** as long as the `H¹` bound holds, the `H²` bound holds. The conclusion is the hypothesis of M7. -/
theorem galerkin3_H2_bound_of_H1 {nu T : ℝ} (hnu : 0 < nu) (hT : 0 ≤ T) {u₀ : Mode3} (hu₀ : MemH3 2 u₀)
    (hH1 : ∃ M₁ : ℝ, ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq3 1 (u t) ≤ M₁) ∧
      (∫ t in Icc 0 T, sobolevNormSq3 2 (u t)) ≤ M₁) :
    ∃ M₂ : ℝ, ∀ (N : ℕ) (u : ℝ → Mode3), IsGalerkinSol3 N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq3 2 (u t) ≤ M₂) ∧
      (∫ t in Icc 0 T, sobolevNormSq3 3 (u t)) ≤ M₂ := by
  obtain ⟨M₁, hM₁⟩ := hH1
  have hA : 0 ≤ max M₁ 0 := le_max_right _ _
  set A := max M₁ 0
  obtain ⟨K, hK, hdiff⟩ := exists_H2_linear hnu hA
  have ha : 0 < nu * (2 * Real.pi) ^ 2 := by positivity
  set a := nu * (2 * Real.pi) ^ 2
  have hY := sobolevNormSq3_nonneg 2 u₀
  set Y := sobolevNormSq3 2 u₀
  set G := K * T + K * A with hGdef
  have hG : 0 ≤ G := by positivity
  set P := Y * Real.exp G
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ (Y + P * G) / a := by positivity
  refine ⟨P + (Y + P * G) / a, fun N u hsol => ?_⟩
  obtain ⟨hb, hi⟩ := hM₁ N u hsol
  have hc := galerkin3_sobolevNormSq3_continuousOn hsol
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  have hint : ∫ t in (0 : ℝ)..T, (K + K * sobolevNormSq3 2 (u t)) ≤ G := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((((hc 2).mono hsub).intervalIntegrable_of_Icc hT).const_mul K), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      smul_eq_mul, sub_zero]
    linarith [mul_le_mul_of_nonneg_left (hi.trans (le_max_left M₁ 0)) hK.le]
  obtain ⟨h1, h2⟩ := LeanBoard.NS2D.gronwall_integral_bound (Y := Y) (G := G) hT (hc 2) (hc 3)
    (g := fun t => K + K * sobolevNormSq3 2 (u t)) (continuousOn_const.add ((hc 2).const_smul K))
    (fun t => sobolevNormSq3_nonneg _ _) (fun t => sobolevNormSq3_nonneg _ _)
    (fun t => add_nonneg hK.le (mul_nonneg hK.le (sobolevNormSq3_nonneg _ _))) ha.le
    (galerkin3_sobolevNormSq3_zero_le hsol hu₀) hint
    (fun t ht => hdiff N u₀ u hsol t ht.1 ((hb t ht).trans (le_max_left _ _)))
  refine ⟨fun t ht => (h1 t ht).trans (le_add_of_nonneg_right hQ), ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  refine le_trans ?_ (le_add_of_nonneg_left hP)
  rw [le_div_iff₀ ha, mul_comm]
  exact h2

end LeanBoard.NS3D
