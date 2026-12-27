import Mathlib
import LeanBoard.NS2D.AprioriH1
import LeanBoard.NS2D.SobolevTorus

/-! L8: the H² bound that does not depend on N.
Statements: `LeanBoard/Drafts/NS2D.lean`; plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

/-! ### A lattice count and the trilinear estimate -/

/-- The sup norm `max |k₀| |k₁|` of a frequency. -/
private def supF (k : Freq) : ℕ := max (k 0).natAbs (k 1).natAbs

private lemma mem_freqBox_iff {R : ℕ} {k : Freq} : k ∈ freqBox R ↔ supF k ≤ R := by
  simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc, Fin.forall_fin_two, supF]
  omega

private lemma card_freqBox (R : ℕ) : (freqBox R).card = (2 * R + 1) ^ 2 := by
  have h : ((R : ℤ) + 1 + (R : ℤ)).toNat = 2 * R + 1 := by omega
  simp [freqBox, Fintype.card_piFinset, Int.card_Icc, h]

private lemma sum_inv_supF_le (R : ℕ) : ∑ n ∈ freqBox R, (1 + (supF n : ℝ))⁻¹ ≤ 8 * (1 + R) := by
  induction R with
  | zero =>
    have h : ∑ n ∈ freqBox 0, (1 + (supF n : ℝ))⁻¹ ≤ (freqBox 0).card • (1 : ℝ) :=
      Finset.sum_le_card_nsmul _ _ _ fun n _ => inv_le_one_of_one_le₀ (by linarith [(supF n).cast_nonneg (α := ℝ)])
    rw [card_freqBox] at h
    norm_num at h ⊢
    linarith
  | succ R ih =>
    have hsub : freqBox R ⊆ freqBox (R + 1) := fun k hk =>
      mem_freqBox_iff.2 ((mem_freqBox_iff.1 hk).trans (Nat.le_succ R))
    have hcard : (freqBox (R + 1) \ freqBox R).card = 8 * R + 8 := by
      rw [Finset.card_sdiff_of_subset hsub, card_freqBox, card_freqBox]
      have : (2 * (R + 1) + 1) ^ 2 = (2 * R + 1) ^ 2 + (8 * R + 8) := by ring
      omega
    have h : ∑ n ∈ freqBox (R + 1) \ freqBox R, (1 + (supF n : ℝ))⁻¹ ≤
        (freqBox (R + 1) \ freqBox R).card • ((R : ℝ) + 2)⁻¹ := by
      refine Finset.sum_le_card_nsmul _ _ _ fun n hn => ?_
      have h1 : R + 1 ≤ supF n := by
        have := (Finset.mem_sdiff.1 hn).2
        rw [mem_freqBox_iff] at this
        omega
      have h2 : (R : ℝ) + 1 ≤ supF n := by exact_mod_cast h1
      exact inv_anti₀ (by positivity) (by linarith)
    rw [hcard, nsmul_eq_mul] at h
    have h3 : ((8 * R + 8 : ℕ) : ℝ) * ((R : ℝ) + 2)⁻¹ ≤ 8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      push_cast
      linarith
    rw [← Finset.sum_sdiff hsub]
    push_cast
    linarith

/-- The pointwise form of the trilinear estimate. -/
private lemma tri_pointwise {ε a b c J L : ℝ} (hε : 0 < ε) (hJ : 0 < J) (hJL : J ≤ L) :
    a * b * c ≤ ε * (L * c ^ 2) * J⁻¹ + a ^ 2 * b ^ 2 / (4 * ε) := by
  have hL : 0 < L := hJ.trans_le hJL
  have h1 : a * b * c ≤ ε * (L * c ^ 2) * J⁻¹ + a ^ 2 * b ^ 2 / (4 * ε) * (J / L) := by
    have e : ε * (L * c ^ 2) * J⁻¹ + a ^ 2 * b ^ 2 / (4 * ε) * (J / L) - a * b * c =
        (2 * ε * L * c - a * b * J) ^ 2 / (4 * ε * L * J) := by
      field_simp
      ring
    have : 0 ≤ (2 * ε * L * c - a * b * J) ^ 2 / (4 * ε * L * J) := by positivity
    linarith
  have h2 : a ^ 2 * b ^ 2 / (4 * ε) * (J / L) ≤ a ^ 2 * b ^ 2 / (4 * ε) :=
    mul_le_of_le_one_right (by positivity) ((div_le_one hL).2 hJL)
  linarith

/-- **Trilinear estimate**, the Fourier form of Ladyzhenskaya's inequality in two dimensions. -/
private lemma trilinear_le (N : ℕ) (a b : Freq → ℝ) {A ε : ℝ} (hε : 0 < ε)
    (h1 : ∀ n, ∑ k ∈ freqBox N, a (k - n) ^ 2 ≤ A) (h2 : ∀ k, ∑ n ∈ freqBox N, a (k - n) ^ 2 ≤ A) :
    ∑ k ∈ freqBox N, ∑ n ∈ freqBox N, a (k - n) * b n * b k ≤
      16 * ε * ∑ k ∈ freqBox N, (1 + (supF k : ℝ)) ^ 2 * b k ^ 2 + A / (2 * ε) * ∑ k ∈ freqBox N, b k ^ 2 := by
  set B := freqBox N
  set g : Freq → Freq → ℝ := fun k n =>
    if supF n ≤ supF k then ε * ((1 + (supF k : ℝ)) * b k ^ 2) * (1 + (supF n : ℝ))⁻¹ else 0 with hg
  have hg0 : ∀ k n, 0 ≤ g k n := fun k n => by
    simp only [hg]; split_ifs <;> positivity
  have hpt : ∀ k n, a (k - n) * b n * b k ≤
      g k n + g n k + (a (k - n) ^ 2 * b n ^ 2 / (4 * ε) + a (k - n) ^ 2 * b k ^ 2 / (4 * ε)) := by
    intro k n
    have p1 : 0 ≤ a (k - n) ^ 2 * b n ^ 2 / (4 * ε) := by positivity
    have p2 : 0 ≤ a (k - n) ^ 2 * b k ^ 2 / (4 * ε) := by positivity
    rcases le_total (supF n) (supF k) with h | h
    · have h' : (1 : ℝ) + supF n ≤ 1 + supF k := by gcongr
      have := tri_pointwise (a := a (k - n)) (b := b n) (c := b k) hε (by positivity) h'
      have e : g k n = ε * ((1 + (supF k : ℝ)) * b k ^ 2) * (1 + (supF n : ℝ))⁻¹ := if_pos h
      linarith [hg0 n k]
    · have h' : (1 : ℝ) + supF k ≤ 1 + supF n := by gcongr
      have := tri_pointwise (a := a (k - n)) (b := b k) (c := b n) hε (by positivity) h'
      have e : g n k = ε * ((1 + (supF n : ℝ)) * b n ^ 2) * (1 + (supF k : ℝ))⁻¹ := if_pos h
      linarith [hg0 k n]
  have hrow : ∑ k ∈ B, ∑ n ∈ B, g k n ≤ 8 * ε * ∑ k ∈ B, (1 + (supF k : ℝ)) ^ 2 * b k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hc : ∑ n ∈ B with supF n ≤ supF k, (1 + (supF n : ℝ))⁻¹ ≤ 8 * (1 + supF k) :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun n hn => mem_freqBox_iff.2 (Finset.mem_filter.1 hn).2) fun n _ _ => by positivity).trans
        (sum_inv_supF_le (supF k))
    simp only [hg]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    calc _ ≤ ε * ((1 + (supF k : ℝ)) * b k ^ 2) * (8 * (1 + supF k)) := by gcongr
      _ = _ := by ring
  have hrow' : ∑ k ∈ B, ∑ n ∈ B, g n k ≤ 8 * ε * ∑ k ∈ B, (1 + (supF k : ℝ)) ^ 2 * b k ^ 2 := by
    rw [Finset.sum_comm]; exact hrow
  have ha1 : ∑ k ∈ B, ∑ n ∈ B, a (k - n) ^ 2 * b n ^ 2 / (4 * ε) ≤ A / (4 * ε) * ∑ k ∈ B, b k ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul, div_mul_eq_mul_div]
    gcongr
    exact h1 n
  have ha2 : ∑ k ∈ B, ∑ n ∈ B, a (k - n) ^ 2 * b k ^ 2 / (4 * ε) ≤ A / (4 * ε) * ∑ k ∈ B, b k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul, div_mul_eq_mul_div]
    gcongr
    exact h2 k
  have hall : ∑ k ∈ B, ∑ n ∈ B, a (k - n) * b n * b k ≤ ∑ k ∈ B, ∑ n ∈ B,
      (g k n + g n k + (a (k - n) ^ 2 * b n ^ 2 / (4 * ε) + a (k - n) ^ 2 * b k ^ 2 / (4 * ε))) :=
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun n _ => hpt k n
  simp only [Finset.sum_add_distrib] at hall
  have e : A / (2 * ε) = A / (4 * ε) + A / (4 * ε) := by field_simp; ring
  rw [e, add_mul]
  linarith

private lemma sum_inj_le {N : ℕ} {g : Freq → ℝ} (hg0 : ∀ k, 0 ≤ g k) (hg : ∀ k, k ∉ freqBox N → g k = 0)
    {φ : Freq → Freq} (hφ : Function.Injective φ) :
    ∑ k ∈ freqBox N, g (φ k) ≤ ∑ k ∈ freqBox N, g k := by
  classical
  rw [← Finset.sum_image (f := g) (g := φ) fun x _ y _ h => hφ h]
  rw [← Finset.sum_filter_of_ne (p := (· ∈ freqBox N)) fun k _ hk => by_contra fun h => hk (hg k h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (Finset.mem_filter.1 hk).2) fun k _ _ => hg0 k

private lemma conv_swap {N : ℕ} {a b : Freq → ℝ} (ha : ∀ k, k ∉ freqBox N → a k = 0)
    (hb : ∀ k, k ∉ freqBox N → b k = 0) (k : Freq) :
    ∑ n ∈ freqBox N, a n * b (k - n) = ∑ n ∈ freqBox N, a (k - n) * b n := by
  have h1 : ∑' n, a n * b (k - n) = ∑ n ∈ freqBox N, a n * b (k - n) :=
    tsum_eq_sum fun n hn => by simp [ha n hn]
  have h2 : ∑' n, a (k - n) * b n = ∑ n ∈ freqBox N, a (k - n) * b n :=
    tsum_eq_sum fun n hn => by simp [hb n hn]
  rw [← h1, ← h2, ← (Equiv.subLeft k).tsum_eq]
  exact tsum_congr fun n => by simp

/-! ### Norms of single modes -/

/-- `|k|`. -/
private noncomputable def nrm (k : Freq) : ℝ := √(freqNormSq k)

/-- `|u(k)|`. -/
private noncomputable def amp (u : Mode2) (k : Freq) : ℝ := √(vecNormSq (u k))

private lemma nrm_nonneg (k : Freq) : 0 ≤ nrm k := Real.sqrt_nonneg _
private lemma amp_nonneg (u : Mode2) (k : Freq) : 0 ≤ amp u k := Real.sqrt_nonneg _
private lemma nrm_sq (k : Freq) : nrm k ^ 2 = freqNormSq k := Real.sq_sqrt (freqNormSq_nonneg k)
private lemma amp_sq (u : Mode2) (k : Freq) : amp u k ^ 2 = vecNormSq (u k) := Real.sq_sqrt (vecNormSq_nonneg _)

private lemma amp_neg {u : Mode2} (huR : IsRealMode u) (k : Freq) : amp u (-k) = amp u k := by
  simp [amp, vecNormSq, huR k]

private lemma nrm_neg (k : Freq) : nrm (-k) = nrm k := by simp [nrm, freqNormSq]

private lemma nrm_le_add (k n : Freq) : nrm k ≤ nrm n + nrm (k - n) := by
  have hn := nrm_nonneg n
  have hm := nrm_nonneg (k - n)
  have h1 : (n 0 : ℝ) * (k - n) 0 + (n 1 : ℝ) * (k - n) 1 ≤ nrm n * nrm (k - n) := by
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, nrm_sq, nrm_sq]
    unfold freqNormSq
    nlinarith [sq_nonneg ((n 0 : ℝ) * ((k - n) 1 : ℤ) - (n 1 : ℝ) * ((k - n) 0 : ℤ))]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [add_sq, nrm_sq, nrm_sq]
  simp only [freqNormSq, Pi.sub_apply, Int.cast_sub] at h1 ⊢
  nlinarith

private lemma nrm_abs_sub_le (k n : Freq) : |nrm k - nrm n| ≤ nrm (k - n) := by
  have h1 := nrm_le_add k n
  have h2 := nrm_le_add n k
  rw [← neg_sub k n, nrm_neg] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma norm_dot_le (p q r s : ℂ) :
    ‖p * q + r * s‖ ≤ √(‖p‖ ^ 2 + ‖r‖ ^ 2) * √(‖q‖ ^ 2 + ‖s‖ ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine (norm_add_le _ _).trans (Real.le_sqrt_of_sq_le ?_)
  rw [norm_mul, norm_mul]
  nlinarith [sq_nonneg (‖p‖ * ‖s‖ - ‖r‖ * ‖q‖)]

/-! ### The nonlinear term -/

/-- The symbol `u(k - n) · n` of the advection by `u`. -/
private noncomputable def symA (u : Mode2) (k n : Freq) : ℂ :=
  u (k - n) 0 * (n 0 : ℂ) + u (k - n) 1 * (n 1 : ℂ)

private lemma advect_sum {N : ℕ} {u : Mode2} (hu : SupportedIn N u) (k : Freq) (j : Fin 2) :
    advectMode u u k j = (2 * Real.pi * Complex.I) * ∑ n ∈ freqBox N, symA u k n * u n j := by
  unfold advectMode
  congr 1
  rw [← (Equiv.subLeft k).tsum_eq, tsum_eq_sum (s := freqBox N)]
  · refine Finset.sum_congr rfl fun n _ => ?_
    simp [symA]
  · intro n hn
    simp [hu n hn]

private lemma symA_star {u : Mode2} (huR : IsRealMode u) (huD : IsDivFreeMode u) (k n : Freq) :
    star (symA u k n) = symA u n k := by
  have hd := huD (n - k)
  have h0 := huR (k - n) 0
  have h1 := huR (k - n) 1
  rw [neg_sub] at h0 h1
  simp only [Pi.sub_apply, Int.cast_sub] at hd
  have e : star (symA u k n) = u (n - k) 0 * (n 0 : ℂ) + u (n - k) 1 * (n 1 : ℂ) := by
    simp [symA, h0, h1]
  rw [e, symA]
  linear_combination hd

private lemma leray_drop {N : ℕ} {u : Mode2} (huD : IsDivFreeMode u) {k : Freq} (hk : k ∈ freqBox N) :
    vecInner (galerkinNonlin N u u k) (u k) = vecInner (advectMode u u k) (u k) := by
  simp only [galerkinNonlin, truncBox, if_pos hk, lerayMode]
  by_cases h0 : k = 0
  · simp [h0, lerayAt]
  · have hs : (k 0 : ℂ) * star (u k 0) + (k 1 : ℂ) * star (u k 1) = 0 := by
      simpa using congrArg star (huD k)
    simp only [lerayAt, if_neg h0, vecInner]
    linear_combination (-(((k 0 : ℂ) * advectMode u u k 0 + (k 1 : ℂ) * advectMode u u k 1) /
      (freqNormSq k : ℂ))) * hs

private lemma norm_symA_le (u : Mode2) (k n : Freq) : ‖symA u k n‖ ≤ amp u (k - n) * nrm n := by
  refine (norm_dot_le _ _ _ _).trans (le_of_eq ?_)
  simp [amp, nrm, vecNormSq, freqNormSq]

/-- The weight inequality behind the `H²` commutator. -/
private lemma weight_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : |x - y| ≤ z) :
    |x ^ 4 - y ^ 4| * min x y ≤ 4 * (z * y ^ 2 * x ^ 2 + z ^ 2 * y * x ^ 2 + z ^ 2 * x * y ^ 2) := by
  have key : ∀ x y : ℝ, 0 ≤ y → y ≤ x → |x - y| ≤ z →
      |x ^ 4 - y ^ 4| * y ≤ 4 * (z * y ^ 2 * x ^ 2 + z ^ 2 * y * x ^ 2) := by
    intro x y hy hyx h
    have hx := hy.trans hyx
    have hz : 0 ≤ z := (abs_nonneg _).trans h
    have h1 : x - y ≤ z := (le_abs_self _).trans h
    have e : x ^ 4 - y ^ 4 = (x - y) * ((x + y) * (x ^ 2 + y ^ 2)) := by ring
    rw [abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hy hyx 4)), e]
    calc (x - y) * ((x + y) * (x ^ 2 + y ^ 2)) * y ≤ z * ((x + x) * (x ^ 2 + x ^ 2)) * y := by gcongr
      _ = 4 * (z * x ^ 2 * y) * x := by ring
      _ ≤ 4 * (z * x ^ 2 * y) * (y + z) := by gcongr; linarith
      _ = _ := by ring
  have hz : 0 ≤ z := (abs_nonneg _).trans h
  rcases le_total y x with hyx | hxy
  · rw [min_eq_right hyx]
    have := key x y hy hyx h
    have : 0 ≤ z ^ 2 * x * y ^ 2 := by positivity
    linarith
  · rw [min_eq_left hxy, abs_sub_comm]
    have := key y x hx hxy (by rwa [abs_sub_comm])
    have : 0 ≤ z ^ 2 * y * x ^ 2 := by positivity
    linarith

/-- The nonlinear term, symmetrised: `2 Re ⟨|k|⁴ B(u,u), u⟩` is a commutator. -/
private lemma nonlin_le_sum {N : ℕ} {u : Mode2} (huS : SupportedIn N u) (huR : IsRealMode u)
    (huD : IsDivFreeMode u) :
    |2 * (∑ k ∈ freqBox N, ((freqNormSq k ^ 2 : ℝ) : ℂ) * vecInner (galerkinNonlin N u u k) (u k)).re| ≤
      2 * Real.pi * ∑ k ∈ freqBox N, ∑ n ∈ freqBox N,
        |nrm k ^ 4 - nrm n ^ 4| * min (nrm k) (nrm n) * (amp u (k - n) * amp u n * amp u k) := by
  set G : Freq → Freq → ℂ := fun k n => symA u k n * (u n 0 * star (u k 0) + u n 1 * star (u k 1)) with hG
  have hGs : ∀ k n, star (G k n) = G n k := fun k n => by
    simp only [hG, star_mul', star_add, star_star, symA_star huR huD]
    ring
  set Z : ℂ := ∑ k ∈ freqBox N, ∑ n ∈ freqBox N, ((nrm k ^ 4 : ℝ) : ℂ) * G k n with hZ
  have e1 : ∑ k ∈ freqBox N, ((freqNormSq k ^ 2 : ℝ) : ℂ) * vecInner (galerkinNonlin N u u k) (u k) =
      (2 * Real.pi * Complex.I) * Z := by
    rw [hZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have e : nrm k ^ 4 = freqNormSq k ^ 2 := by rw [← nrm_sq]; ring
    rw [leray_drop huD hk, vecInner, advect_sum huS, advect_sum huS, e, ← Finset.mul_sum]
    simp only [hG, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
    ring
  have e2 : star Z = ∑ k ∈ freqBox N, ∑ n ∈ freqBox N, ((nrm n ^ 4 : ℝ) : ℂ) * G k n := by
    rw [hZ, Finset.sum_comm]
    simp only [star_sum, star_mul', hGs]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.star_def, Complex.conj_ofReal]
  have e3 : Z - star Z = ∑ k ∈ freqBox N, ∑ n ∈ freqBox N, ((nrm k ^ 4 - nrm n ^ 4 : ℝ) : ℂ) * G k n := by
    rw [e2, hZ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast
    ring
  have e4 : |2 * ((2 * Real.pi * Complex.I) * Z).re| = 2 * Real.pi * ‖Z - star Z‖ := by
    have h1 : ((2 * Real.pi * Complex.I) * Z).re = -(2 * Real.pi) * Z.im := by simp [Complex.mul_re]
    have h2 : Z - star Z = ((2 * Z.im : ℝ) : ℂ) * Complex.I := by
      rw [Complex.star_def, Complex.sub_conj]
    rw [h1, h2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      show 2 * (-(2 * Real.pi) * Z.im) = -((2 * Real.pi) * (2 * Z.im)) by ring, abs_neg, abs_mul,
      abs_of_pos Real.two_pi_pos]
  rw [e1, e4, e3]
  refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun n _ => ?_))
  have hS : ‖symA u k n‖ ≤ amp u (k - n) * min (nrm k) (nrm n) := by
    rcases min_choice (nrm k) (nrm n) with h | h <;> rw [h]
    · rw [← norm_star, symA_star huR huD]
      refine (norm_symA_le u n k).trans (le_of_eq ?_)
      rw [← neg_sub k n, amp_neg huR]
    · exact norm_symA_le u k n
  have hW : ‖u n 0 * star (u k 0) + u n 1 * star (u k 1)‖ ≤ amp u n * amp u k := by
    refine (norm_dot_le _ _ _ _).trans (le_of_eq ?_)
    simp [amp, vecNormSq]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ‖G k n‖ = ‖symA u k n‖ * ‖u n 0 * star (u k 0) + u n 1 * star (u k 1)‖ := norm_mul _ _
    _ ≤ (amp u (k - n) * min (nrm k) (nrm n)) * (amp u n * amp u k) :=
        mul_le_mul hS hW (norm_nonneg _)
          (mul_nonneg (amp_nonneg _ _) (le_min (nrm_nonneg _) (nrm_nonneg _)))
    _ = _ := by ring

/-- The `H²` nonlinear term is controlled by a small part of the dissipation. -/
private lemma nonlin_le {N : ℕ} {u : Mode2} (huS : SupportedIn N u) (huR : IsRealMode u)
    (huD : IsDivFreeMode u) {ε : ℝ} (hε : 0 < ε) :
    |2 * (∑ k ∈ freqBox N, ((freqNormSq k ^ 2 : ℝ) : ℂ) * vecInner (galerkinNonlin N u u k) (u k)).re| ≤
      24 * Real.pi * (32 * ε * (∑ k ∈ freqBox N, freqNormSq k ^ 2 * vecNormSq (u k) +
          ∑ k ∈ freqBox N, freqNormSq k ^ 2 * freqNormSq k * vecNormSq (u k)) +
        (∑ k ∈ freqBox N, freqNormSq k * vecNormSq (u k)) / (2 * ε) *
          ∑ k ∈ freqBox N, freqNormSq k ^ 2 * vecNormSq (u k)) := by
  set a : Freq → ℝ := fun k => nrm k * amp u k with ha
  set b : Freq → ℝ := fun k => nrm k ^ 2 * amp u k with hb
  set X := ∑ k ∈ freqBox N, freqNormSq k * vecNormSq (u k) with hX
  set Y := ∑ k ∈ freqBox N, freqNormSq k ^ 2 * vecNormSq (u k) with hY
  set D := ∑ k ∈ freqBox N, freqNormSq k ^ 2 * freqNormSq k * vecNormSq (u k) with hD
  have hamp : ∀ k, k ∉ freqBox N → amp u k = 0 := fun k hk => by simp [amp, huS k hk, vecNormSq]
  have ha0 : ∀ k, k ∉ freqBox N → a k = 0 := fun k hk => by simp [ha, hamp k hk]
  have hb0 : ∀ k, k ∉ freqBox N → b k = 0 := fun k hk => by simp [hb, hamp k hk]
  have hbn : ∀ k, b (-k) = b k := fun k => by simp only [hb, nrm_neg, amp_neg huR]
  have hasq : ∑ k ∈ freqBox N, a k ^ 2 = X :=
    Finset.sum_congr rfl fun k _ => by simp only [ha, mul_pow, nrm_sq, amp_sq]
  have hbsq : ∑ k ∈ freqBox N, b k ^ 2 = Y :=
    Finset.sum_congr rfl fun k _ => by simp only [hb, mul_pow, nrm_sq, amp_sq]
  have hs0 : ∀ k, k ∉ freqBox N → a k ^ 2 = 0 := fun k hk => by simp [ha0 k hk]
  have htri := trilinear_le N a b (A := X) hε
    (fun n => hasq ▸ sum_inj_le (g := fun k => a k ^ 2) (fun k => sq_nonneg _) hs0 (φ := fun k => k - n)
      sub_left_injective)
    (fun k => hasq ▸ sum_inj_le (g := fun k => a k ^ 2) (fun k => sq_nonneg _) hs0 (φ := fun n => k - n)
      sub_right_injective)
  have hJ : ∑ k ∈ freqBox N, (1 + (supF k : ℝ)) ^ 2 * b k ^ 2 ≤ 2 * (Y + D) := by
    rw [hY, hD, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : (supF k : ℝ) ^ 2 ≤ freqNormSq k := by
      unfold supF freqNormSq
      rcases max_choice (k 0).natAbs (k 1).natAbs with h | h <;> rw [h, Nat.cast_natAbs, Int.cast_abs, sq_abs]
      · linarith [sq_nonneg (k 1 : ℝ)]
      · linarith [sq_nonneg (k 0 : ℝ)]
    have h2 : (1 + (supF k : ℝ)) ^ 2 ≤ 2 * (1 + freqNormSq k) := by nlinarith [sq_nonneg (1 - (supF k : ℝ))]
    calc (1 + (supF k : ℝ)) ^ 2 * b k ^ 2 ≤ 2 * (1 + freqNormSq k) * b k ^ 2 := by gcongr
      _ = _ := by simp only [hb, mul_pow, nrm_sq, amp_sq]; ring
  set F := ∑ k ∈ freqBox N, ∑ n ∈ freqBox N, a (k - n) * b n * b k with hF
  have hF2 : ∑ k ∈ freqBox N, ∑ n ∈ freqBox N, a n * b (k - n) * b k = F := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, conv_swap ha0 hb0]
  have hF3 : ∑ k ∈ freqBox N, ∑ n ∈ freqBox N, a k * b (k - n) * b n = F := by
    rw [Finset.sum_comm, ← hF2]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
    rw [← neg_sub k n, hbn]
  have hsum : ∑ k ∈ freqBox N, ∑ n ∈ freqBox N,
      |nrm k ^ 4 - nrm n ^ 4| * min (nrm k) (nrm n) * (amp u (k - n) * amp u n * amp u k) ≤ 4 * (F + F + F) := by
    nth_rw 2 [← hF2]
    nth_rw 2 [← hF3]
    rw [hF, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have hp : 0 ≤ amp u (k - n) * amp u n * amp u k :=
      mul_nonneg (mul_nonneg (amp_nonneg _ _) (amp_nonneg _ _)) (amp_nonneg _ _)
    refine (mul_le_mul_of_nonneg_right
      (weight_le (nrm_nonneg k) (nrm_nonneg n) (nrm_abs_sub_le k n)) hp).trans (le_of_eq ?_)
    simp only [ha, hb]
    ring
  have hFle : F ≤ 32 * ε * (Y + D) + X / (2 * ε) * Y := by
    rw [hbsq] at htri
    have := mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ 16 * ε)
    linarith
  refine (nonlin_le_sum huS huR huD).trans ?_
  calc _ ≤ 2 * Real.pi * (4 * (F + F + F)) := by gcongr
    _ = 24 * Real.pi * F := by ring
    _ ≤ _ := by gcongr

/-- **The `H²` differential inequality**, `Y' ≤ -ν(2π)² D + K Y`, with `K` depending only on `ν` and the
bound `E` of the `H¹` norm. -/
private lemma galerkin_H2_deriv {N : ℕ} {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode2} {u : ℝ → Mode2}
    (hsol : IsGalerkinSol N nu u₀ u) {E t : ℝ} (ht : 0 ≤ t)
    (hE : ∑ k ∈ freqBox N, freqNormSq k * vecNormSq (u t k) ≤ E) :
    ∃ y' : ℝ, HasDerivWithinAt (fun τ => ∑ k ∈ freqBox N, freqNormSq k ^ 2 * vecNormSq (u τ k)) y' (Ici 0) t ∧
      y' ≤ (nu * (2 * Real.pi) ^ 2 + 2304 * E / nu) * ∑ k ∈ freqBox N, freqNormSq k ^ 2 * vecNormSq (u t k) -
        nu * (2 * Real.pi) ^ 2 * ∑ k ∈ freqBox N, freqNormSq k ^ 2 * freqNormSq k * vecNormSq (u t k) := by
  refine ⟨_, galerkin_weighted_hasDerivWithinAt hsol (fun k => freqNormSq k ^ 2) ht, ?_⟩
  obtain ⟨hS, hR, hD⟩ := hsol.1 t ht
  have hpi := Real.pi_pos
  have h := (abs_le.1 (nonlin_le hS hR hD (ε := nu * Real.pi / 192) (by positivity))).1
  have hY : 0 ≤ ∑ k ∈ freqBox N, freqNormSq k ^ 2 * vecNormSq (u t k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)
  set X := ∑ k ∈ freqBox N, freqNormSq k * vecNormSq (u t k)
  set Y := ∑ k ∈ freqBox N, freqNormSq k ^ 2 * vecNormSq (u t k)
  set D := ∑ k ∈ freqBox N, freqNormSq k ^ 2 * freqNormSq k * vecNormSq (u t k)
  have e : 24 * Real.pi * (32 * (nu * Real.pi / 192) * (Y + D) + X / (2 * (nu * Real.pi / 192)) * Y) =
      nu * (2 * Real.pi) ^ 2 * (Y + D) + 2304 * X / nu * Y := by
    field_simp
    ring
  rw [e] at h
  have h2 : 2304 * X / nu * Y ≤ 2304 * E / nu * Y := by gcongr
  linarith


/-- **L8:** Uniform-in-`N` `L^∞_t H²_x ∩ L²_t H³_x` bound via L4 (periodic Ladyzhenskaya), L5d, and L7. -/
theorem galerkin_H2_bound {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode2} (hu₀ : MemH 2 u₀) (T : ℝ) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (u : ℝ → Mode2), IsGalerkinSol N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq 2 (u t) ≤ M) ∧
      (∫ t in Icc 0 T, sobolevNormSq 3 (u t)) ≤ M := by
  have hu1 : MemH 1 u₀ := hu₀.mono (by norm_num)
  set E := sobolevNormSq 1 u₀ with hEdef
  set S := sobolevNormSq 2 u₀ with hSdef
  have hE0 : 0 ≤ E := sobolevNormSq_nonneg _ _
  have hS0 : 0 ≤ S := sobolevNormSq_nonneg _ _
  set c := nu * (2 * Real.pi) ^ 2 with hc
  have hc0 : 0 < c := by have := Real.pi_pos; positivity
  set K := c + 2304 * E / nu with hK
  have hK0 : 0 ≤ K := by positivity
  set L := Real.exp (K * T) * S with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨2 * E + L + T * (3 * E + 3 * L) + (S + T * (K * L)) / c, by positivity, fun N u hsol => ?_⟩
  set Y : ℝ → ℝ := fun t => ∑ k ∈ freqBox N, freqNormSq k ^ 2 * vecNormSq (u t k) with hY
  set D : ℝ → ℝ := fun t => ∑ k ∈ freqBox N, freqNormSq k ^ 2 * freqNormSq k * vecNormSq (u t k) with hD
  have hY0 : ∀ t, 0 ≤ Y t := fun t => Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)
  have hD0 : ∀ t, 0 ≤ D t := fun t => Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (freqNormSq_nonneg k)) (vecNormSq_nonneg _)
  have hYc : ContinuousOn Y (Ici 0) := galerkin_weighted_continuousOn hsol _
  have hDc : ContinuousOn D (Ici 0) := galerkin_weighted_continuousOn hsol _
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  have h1 := (galerkin_energy_enstrophy hnu hu1 hsol T hT).1
  have e1 : ∀ t, 0 ≤ t → sobolevNormSq 1 (u t) = ∑ k ∈ freqBox N, sobolevWeight k * vecNormSq (u t k) :=
    fun t ht => by simp only [sobolevNormSq_eq_sum (hsol.1 t ht).1, Real.rpow_one]
  have hd : ∀ t ∈ Icc 0 T, ∃ y', HasDerivWithinAt Y y' (Ici 0) t ∧ y' ≤ K * Y t - c * D t := fun t ht => by
    refine galerkin_H2_deriv hnu hsol ht.1 (le_trans ?_ (h1 t ht))
    rw [e1 t ht.1]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg _)
    unfold sobolevWeight; linarith
  choose! Y' hY' hY'le using hd
  have hYS : Y 0 ≤ S := by
    refine le_trans ?_ (galerkin_sobolevNormSq_zero_le hsol hu₀)
    rw [sobolevNormSq_eq_sum (hsol.1 0 le_rfl).1]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg _)
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ (freqNormSq_nonneg k) (by unfold sobolevWeight; linarith) 2
  have hanti : AntitoneOn (fun t => Real.exp (-K * t) * Y t) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      ((by fun_prop : Continuous fun t => Real.exp (-K * t)).continuousOn.mul (hYc.mono hsub))
      (f' := fun t => Real.exp (-K * t) * (-K) * Y t + Real.exp (-K * t) * Y' t) (fun t ht => ?_) fun t ht => ?_
    · have hx : HasDerivAt (fun t => Real.exp (-K * t)) (Real.exp (-K * t) * (-K)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-K)).exp
      exact hx.hasDerivWithinAt.mul ((hY' t (interior_subset ht)).mono (interior_subset.trans hsub))
    · have h2 := hY'le t (interior_subset ht)
      have h3 := mul_nonneg hc0.le (hD0 t)
      have : Real.exp (-K * t) * (-K) * Y t + Real.exp (-K * t) * Y' t = Real.exp (-K * t) * (Y' t - K * Y t) := by
        ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hYL : ∀ t ∈ Icc 0 T, Y t ≤ L := fun t ht => by
    have h2 : Real.exp (-K * t) * Y t ≤ Real.exp (-K * 0) * Y 0 := hanti (left_mem_Icc.2 hT) ht ht.1
    rw [mul_zero, Real.exp_zero, one_mul] at h2
    have h3 : Y t = Real.exp (K * t) * (Real.exp (-K * t) * Y t) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [h3, hL]
    exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK0)) (h2.trans hYS)
      (mul_nonneg (Real.exp_pos _).le (hY0 t)) (Real.exp_pos _).le
  have hYi : IntervalIntegrable Y volume 0 T := (hYc.mono hsub).intervalIntegrable_of_Icc hT
  have hDi : IntervalIntegrable D volume 0 T := (hDc.mono hsub).intervalIntegrable_of_Icc hT
  have hDint : ∫ t in (0 : ℝ)..T, D t ≤ (S + T * (K * L)) / c := by
    have h2 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT (hYc.mono hsub)
      (fun t ht => (hY' t (Ioo_subset_Icc_self ht)).mono (Ioi_subset_Ici ht.1.le))
      ((((hYc.mono hsub).const_mul K).sub ((hDc.mono hsub).const_mul c)).integrableOn_compact isCompact_Icc)
      (fun t ht => hY'le t (Ioo_subset_Icc_self ht))
    simp only [Pi.sub_apply] at h2
    rw [intervalIntegral.integral_sub (hYi.const_mul K) (hDi.const_mul c), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h2
    have h3 : ∫ t in (0 : ℝ)..T, Y t ≤ T * L := by
      simpa using intervalIntegral.integral_mono_on hT hYi intervalIntegrable_const hYL
    have h4 := mul_le_mul_of_nonneg_left h3 hK0
    rw [le_div_iff₀ hc0]
    linarith [hY0 T]
  have hrest : 0 ≤ T * (3 * E + 3 * L) + (S + T * (K * L)) / c := by positivity
  constructor
  · intro t ht
    have h2 : sobolevNormSq 2 (u t) ≤ 2 * sobolevNormSq 1 (u t) + Y t := by
      rw [e1 t ht.1, sobolevNormSq_eq_sum (hsol.1 t ht.1).1, hY, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Real.rpow_two, ← mul_assoc, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg _)
      unfold sobolevWeight
      nlinarith
    linarith [h1 t ht, hYL t ht]
  · have h3 : ∀ t ∈ Icc 0 T, sobolevNormSq 3 (u t) ≤ (3 * E + 3 * L) + D t := fun t ht => by
      have h2 : sobolevNormSq 3 (u t) ≤ 3 * sobolevNormSq 1 (u t) + 3 * Y t + D t := by
        have e3 := sobolevNormSq_natCast_eq_sum (hsol.1 t ht.1).1 3
        rw [Nat.cast_ofNat] at e3
        rw [e1 t ht.1, e3, hY, hD, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg _)
        unfold sobolevWeight
        nlinarith
      linarith [h1 t ht, hYL t ht]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
    have h4 := intervalIntegral.integral_mono_on hT
      (((galerkin_sobolevNormSq_continuousOn hsol 3).mono hsub).intervalIntegrable_of_Icc hT)
      (intervalIntegrable_const.add hDi) h3
    rw [intervalIntegral.integral_add intervalIntegrable_const hDi, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at h4
    linarith

end LeanBoard.NS2D
