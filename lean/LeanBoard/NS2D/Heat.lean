import Mathlib

/-!
# Heat flow on the 2-torus `𝕋² = (ℝ/ℤ)²` (A3 / L1 of `plan/ns-2d.md`)

Defined on 2D Fourier coefficient sequences `Mode2 = (Fin 2 → ℤ) → Fin 2 → ℂ` via the
multiplier `k ↦ exp (-ν · max t 0 · (2π)² · |k|²)`, matching `plan/ns-2d.md` and
`lean/LeanBoard/Drafts/NS2D.lean` (L1).

Proved here with zero `sorry` and standard axioms only:
- `heatFlow_zero`: identity at `t = 0`
- `heatFlow_add`: semigroup law `S(t₁ + t₂) = S(t₁) ∘ S(t₂)` for `t₁, t₂ ≥ 0`
- `heatFlow_preserves`: preserves reality (`u(-k) = conj(u k)`) and divergence-free (`k · u(k) = 0`)
- `heatFlow_add_fun`, `heatFlow_smul`, `heatFlow_selfAdjoint_mode`: linearity and self-adjointness
- `heatFlow_contraction`: contraction in `L²` (`s = 0`) and in every periodic Sobolev space `H^s`
- `heatFlow_tendsto_zero` & `heatFlow_tendsto`: strong continuity in `H^s` on `[0, ∞)`
- `heatFlow_smoothing_bound` & `heatFlow_smoothing`: infinite Sobolev smoothing `L² → H^s` for `ν > 0, t > 0`
- `heatFlow_hasDerivAt`: exact modewise heat equation `∂ₜ u = ν Δ u` for `t > 0`
-/

open Filter Topology Real Complex
open scoped BigOperators

namespace LeanBoard.NS2D

/-! ## Shared Fourier-mode definitions on `𝕋² = (ℝ/ℤ)²` (matching `Drafts/NS2D.lean`) -/

/-- A 2D lattice frequency `k ∈ ℤ²`. -/
abbrev Freq := Fin 2 → ℤ

/-- Squared Euclidean norm `|k|² = k₀² + k₁²` as a real number. -/
def freqNormSq (k : Freq) : ℝ :=
  (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2

/-- Sobolev weight `(1 + |k|²)` for a 2D frequency `k`. -/
def sobolevWeight (k : Freq) : ℝ :=
  1 + freqNormSq k

/-- Complex Fourier coefficient sequence of a 2D vector field on `𝕋²`. -/
abbrev Mode2 := Freq → Fin 2 → ℂ

/-- Reality condition: `u(-k) = conj (u k)` (corresponds to real-valued fields on `𝕋²`). -/
def IsRealMode (u : Mode2) : Prop :=
  ∀ k i, u (-k) i = star (u k i)

/-- Divergence-free condition on Fourier modes: `k₀ u₀(k) + k₁ u₁(k) = 0`. -/
def IsDivFreeMode (u : Mode2) : Prop :=
  ∀ k, (k 0 : ℂ) * u k 0 + (k 1 : ℂ) * u k 1 = 0

/-- Squared norm `|w|² = |w₀|² + |w₁|²` of a vector in `ℂ²`. -/
noncomputable def vecNormSq (w : Fin 2 → ℂ) : ℝ :=
  ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2

/-- Hermitian inner product `⟨w, z⟩ = w₀ conj(z₀) + w₁ conj(z₁)` on `ℂ²`. -/
def vecInner (w z : Fin 2 → ℂ) : ℂ :=
  w 0 * star (z 0) + w 1 * star (z 1)

/-- Discrete `H^s` squared seminorm `∑_k (1 + |k|²)^s |u(k)|²`. -/
noncomputable def sobolevNormSq (s : ℝ) (u : Mode2) : ℝ :=
  ∑' k : Freq, sobolevWeight k ^ s * vecNormSq (u k)

/-- Membership in the periodic Sobolev space `H^s(𝕋², ℂ²)`. -/
def MemH (s : ℝ) (u : Mode2) : Prop :=
  Summable fun k : Freq => sobolevWeight k ^ s * vecNormSq (u k)

/-- Fourier multiplier of the Laplacian: `Δ u ↔ -(2π)² |k|² u(k)`. -/
noncomputable def laplacianMode (u : Mode2) : Mode2 :=
  fun k i => (-(2 * Real.pi) ^ 2 * freqNormSq k : ℂ) * u k i

/-! ## Elementary helper bounds -/

lemma freqNormSq_nonneg (k : Freq) : 0 ≤ freqNormSq k := by
  unfold freqNormSq; positivity

lemma freqNormSq_neg (k : Freq) : freqNormSq (-k) = freqNormSq k := by
  simp [freqNormSq]

lemma one_le_sobolevWeight (k : Freq) : 1 ≤ sobolevWeight k := by
  unfold sobolevWeight; linarith [freqNormSq_nonneg k]

lemma sobolevWeight_pos (k : Freq) : 0 < sobolevWeight k := by
  linarith [one_le_sobolevWeight k]

lemma sobolevWeight_rpow_pos (s : ℝ) (k : Freq) : 0 < sobolevWeight k ^ s :=
  Real.rpow_pos_of_pos (sobolevWeight_pos k) s

lemma vecNormSq_nonneg (w : Fin 2 → ℂ) : 0 ≤ vecNormSq w := by
  unfold vecNormSq; positivity

lemma vecNormSq_smul_real (a : ℝ) (w : Fin 2 → ℂ) :
    vecNormSq (fun i => (a : ℂ) * w i) = a ^ 2 * vecNormSq w := by
  simp only [vecNormSq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-! ## Heat multiplier and heat flow on `𝕋²` -/

/-- Heat multiplier on 2D torus modes: `exp (-ν · max t 0 · (2π)² · |k|²)`. -/
noncomputable def heatFactor (nu t : ℝ) (k : Freq) : ℝ :=
  Real.exp (-nu * max t 0 * (2 * Real.pi) ^ 2 * freqNormSq k)

/-- Heat flow on 2D torus Fourier modes. -/
noncomputable def heatFlow (nu t : ℝ) (u : Mode2) : Mode2 :=
  fun k i => (heatFactor nu t k : ℂ) * u k i

lemma heatFactor_pos (nu t : ℝ) (k : Freq) : 0 < heatFactor nu t k :=
  Real.exp_pos _

lemma heatFactor_nonneg (nu t : ℝ) (k : Freq) : 0 ≤ heatFactor nu t k :=
  (heatFactor_pos nu t k).le

lemma heatFactor_le_one {nu : ℝ} (hnu : 0 ≤ nu) (t : ℝ) (k : Freq) :
    heatFactor nu t k ≤ 1 := by
  unfold heatFactor
  refine Real.exp_le_one_iff.mpr ?_
  have h1 : 0 ≤ max t 0 := le_max_right t 0
  have h2 : 0 ≤ (2 * Real.pi) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ freqNormSq k := freqNormSq_nonneg k
  have hprod : 0 ≤ nu * max t 0 * (2 * Real.pi) ^ 2 * freqNormSq k := by positivity
  linarith

lemma heatFactor_zero (nu : ℝ) (k : Freq) : heatFactor nu 0 k = 1 := by
  simp [heatFactor]

lemma heatFactor_neg_freq (nu t : ℝ) (k : Freq) : heatFactor nu t (-k) = heatFactor nu t k := by
  simp [heatFactor, freqNormSq_neg]

lemma heatFactor_add (nu : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (k : Freq) :
    heatFactor nu (t₁ + t₂) k = heatFactor nu t₁ k * heatFactor nu t₂ k := by
  unfold heatFactor
  rw [max_eq_left (add_nonneg ht₁ ht₂), max_eq_left ht₁, max_eq_left ht₂, ← Real.exp_add]
  congr 1
  ring

/-! ## L1a–L1c: Semigroup law, linearity, self-adjointness, symmetry preservation -/

/-- **L1a:** Identity at `t = 0`. -/
@[simp]
theorem heatFlow_zero (nu : ℝ) (u : Mode2) : heatFlow nu 0 u = u := by
  funext k i
  simp [heatFlow, heatFactor_zero]

/-- **L1b:** Semigroup law for `t₁, t₂ ≥ 0`. -/
theorem heatFlow_add (nu : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (u : Mode2) :
    heatFlow nu (t₁ + t₂) u = heatFlow nu t₁ (heatFlow nu t₂ u) := by
  funext k i
  simp only [heatFlow, heatFactor_add nu ht₁ ht₂, Complex.ofReal_mul, mul_assoc]

/-- Linearity in `u`. -/
theorem heatFlow_add_fun (nu t : ℝ) (u w : Mode2) :
    heatFlow nu t (fun k i => u k i + w k i) = fun k i => heatFlow nu t u k i + heatFlow nu t w k i := by
  funext k i
  simp [heatFlow, mul_add]

theorem heatFlow_smul (nu t : ℝ) (c : ℂ) (u : Mode2) :
    heatFlow nu t (fun k i => c * u k i) = fun k i => c * heatFlow nu t u k i := by
  funext k i
  simp [heatFlow]
  ring

/-- Modewise self-adjointness: `⟨S(t) u(k), w(k)⟩ = ⟨u(k), S(t) w(k)⟩`. -/
theorem heatFlow_selfAdjoint_mode (nu t : ℝ) (u w : Mode2) (k : Freq) :
    vecInner (heatFlow nu t u k) (w k) = vecInner (u k) (heatFlow nu t w k) := by
  simp only [vecInner, heatFlow, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- **L1c:** Preserves reality (`IsRealMode`) and divergence-free (`IsDivFreeMode`). -/
theorem heatFlow_preserves_real (nu t : ℝ) {u : Mode2} (hr : IsRealMode u) :
    IsRealMode (heatFlow nu t u) := by
  intro k i
  simp only [heatFlow, heatFactor_neg_freq, hr k i, star_mul', Complex.star_def, Complex.conj_ofReal]

theorem heatFlow_preserves_divFree (nu t : ℝ) {u : Mode2} (hd : IsDivFreeMode u) :
    IsDivFreeMode (heatFlow nu t u) := by
  intro k
  simp only [heatFlow]
  have hk := hd k
  calc (k 0 : ℂ) * ((heatFactor nu t k : ℂ) * u k 0) + (k 1 : ℂ) * ((heatFactor nu t k : ℂ) * u k 1)
      = (heatFactor nu t k : ℂ) * ((k 0 : ℂ) * u k 0 + (k 1 : ℂ) * u k 1) := by ring
    _ = 0 := by rw [hk, mul_zero]

theorem heatFlow_preserves (nu t : ℝ) {u : Mode2} (hr : IsRealMode u) (hd : IsDivFreeMode u) :
    IsRealMode (heatFlow nu t u) ∧ IsDivFreeMode (heatFlow nu t u) :=
  ⟨heatFlow_preserves_real nu t hr, heatFlow_preserves_divFree nu t hd⟩

/-! ## L1d: Contraction in `L²` and in every `H^s` -/

/-- **L1d:** `L²` (at `s = 0`) and `H^s` contraction for `ν ≥ 0`, `t ≥ 0`. -/
theorem heatFlow_contraction {nu t s : ℝ} (hnu : 0 ≤ nu) (_ht : 0 ≤ t) {u : Mode2} (hu : MemH s u) :
    MemH s (heatFlow nu t u) ∧ sobolevNormSq s (heatFlow nu t u) ≤ sobolevNormSq s u := by
  have hle : ∀ k : Freq,
      sobolevWeight k ^ s * vecNormSq (heatFlow nu t u k) ≤
      sobolevWeight k ^ s * vecNormSq (u k) := by
    intro k
    rw [show heatFlow nu t u k = fun i => (heatFactor nu t k : ℂ) * u k i from rfl,
      vecNormSq_smul_real]
    have hsq : heatFactor nu t k ^ 2 ≤ 1 := by
      have h0 := heatFactor_nonneg nu t k
      have h1 := heatFactor_le_one hnu t k
      nlinarith
    have hw : 0 ≤ sobolevWeight k ^ s := (sobolevWeight_rpow_pos s k).le
    have hv : 0 ≤ vecNormSq (u k) := vecNormSq_nonneg (u k)
    nlinarith [mul_nonneg hw hv]
  have hnonneg : ∀ k : Freq, 0 ≤ sobolevWeight k ^ s * vecNormSq (heatFlow nu t u k) := fun k =>
    mul_nonneg (sobolevWeight_rpow_pos s k).le (vecNormSq_nonneg _)
  have hmem : MemH s (heatFlow nu t u) := Summable.of_nonneg_of_le hnonneg hle hu
  exact ⟨hmem, hmem.tsum_le_tsum hle hu⟩

/-- Explicit `L²` (`s = 0`) specialization of `heatFlow_contraction`. -/
theorem heatFlow_L2_contraction {nu t : ℝ} (hnu : 0 ≤ nu) (ht : 0 ≤ t) {u : Mode2} (hu : MemH 0 u) :
    MemH 0 (heatFlow nu t u) ∧ sobolevNormSq 0 (heatFlow nu t u) ≤ sobolevNormSq 0 u :=
  heatFlow_contraction hnu ht hu

/-! ## L1e: Strong continuity in `H^s` on `[0, ∞)` -/

/-- **L1e (general):** Strong continuity in `H^s` at any `t₀ ≥ 0`:
`‖S(t) u - S(t₀) u‖_{H^s}² → 0` as `t → t₀` (within `[0, ∞)` or on all of `ℝ`). -/
theorem heatFlow_tendsto {nu s : ℝ} (hnu : 0 ≤ nu) (t₀ : ℝ) {u : Mode2} (hu : MemH s u) :
    Tendsto (fun t => sobolevNormSq s (fun k i => heatFlow nu t u k i - heatFlow nu t₀ u k i))
      (𝓝 t₀) (𝓝 0) := by
  have h0 : (0 : ℝ) = ∑' _ : Freq, (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_tsum_of_dominated_convergence hu ?_ ?_
  · intro k
    have hcont : Continuous (fun t : ℝ =>
        sobolevWeight k ^ s * vecNormSq (fun i => heatFlow nu t u k i - heatFlow nu t₀ u k i)) := by
      unfold vecNormSq heatFlow heatFactor
      fun_prop
    simpa [sub_self, vecNormSq] using (hcont.continuousAt (x := t₀)).tendsto
  · refine Eventually.of_forall fun t k => ?_
    dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg (sobolevWeight_rpow_pos s k).le (vecNormSq_nonneg _))]
    have hfac : (fun i => heatFlow nu t u k i - heatFlow nu t₀ u k i) =
        fun i => ((heatFactor nu t k - heatFactor nu t₀ k : ℝ) : ℂ) * u k i := by
      funext i
      simp [heatFlow, sub_mul]
    rw [hfac, vecNormSq_smul_real]
    have hdiff : (heatFactor nu t k - heatFactor nu t₀ k) ^ 2 ≤ 1 := by
      have h1 := heatFactor_nonneg nu t k
      have h2 := heatFactor_le_one hnu t k
      have h3 := heatFactor_nonneg nu t₀ k
      have h4 := heatFactor_le_one hnu t₀ k
      nlinarith
    have hw : 0 ≤ sobolevWeight k ^ s := (sobolevWeight_rpow_pos s k).le
    have hv : 0 ≤ vecNormSq (u k) := vecNormSq_nonneg (u k)
    nlinarith [mul_nonneg hw hv]

/-- **L1e:** Strong continuity at `t = 0`: `‖S(t) u - u‖_{H^s}² → 0` as `t → 0⁺`. -/
theorem heatFlow_tendsto_zero {nu s : ℝ} (hnu : 0 ≤ nu) {u : Mode2} (hu : MemH s u) :
    Tendsto (fun t => sobolevNormSq s (fun k i => heatFlow nu t u k i - u k i)) (𝓝[≥] 0) (𝓝 0) := by
  have h := (heatFlow_tendsto hnu 0 hu).mono_left (nhdsWithin_le_nhds (s := Set.Ici 0))
  simpa only [heatFlow_zero] using h

/-! ## L1f: Infinite Sobolev smoothing `L² → H^s` for `ν > 0, t > 0` -/

/-- Elementary Gaussian–polynomial decay bound: for any `α > 0` and any real exponent `s`,
there is `C > 0` such that `(1 + r)^s · exp (-α r) ≤ C` for all `r ≥ 0`. -/
lemma rpow_mul_exp_neg_bounded {α : ℝ} (hα : 0 < α) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → (1 + r) ^ s * Real.exp (-α * r) ≤ C := by
  by_cases hs : s ≤ 0
  · refine ⟨1, one_pos, fun r hr => ?_⟩
    have h1 : (1 + r) ^ s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hs
    have h2 : Real.exp (-α * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h3 : 0 ≤ (1 + r) ^ s := Real.rpow_nonneg (by linarith) s
    nlinarith
  · have hs : 0 < s := lt_of_not_ge hs
    let m : ℕ := ⌈s⌉₊
    have hsm : s ≤ (m : ℝ) := Nat.le_ceil s
    refine ⟨(m.factorial : ℝ) * Real.exp α / α ^ m, by positivity, fun r hr => ?_⟩
    have h1r : 1 ≤ 1 + r := by linarith
    have hrpow : (1 + r) ^ s ≤ (1 + r) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1r hsm
    have hpow := Real.pow_div_factorial_le_exp (α * (1 + r)) (by positivity) m
    have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hpow' : α ^ m * (1 + r) ^ m ≤ (m.factorial : ℝ) * Real.exp (α * (1 + r)) := by
      rw [div_le_iff₀ hfac_pos, mul_pow] at hpow
      linarith
    have hexp_split : Real.exp (α * (1 + r)) = Real.exp α * Real.exp (α * r) := by
      rw [mul_add, mul_one, Real.exp_add]
    rw [hexp_split] at hpow'
    have hmul : (1 + r) ^ m * Real.exp (-α * r) ≤ (m.factorial : ℝ) * Real.exp α / α ^ m := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < α ^ m)]
      have hcancel : Real.exp (α * r) * Real.exp (-α * r) = 1 := by
        rw [← Real.exp_add]
        simp
      have hpos : 0 < Real.exp (-α * r) := Real.exp_pos _
      calc (1 + r) ^ m * Real.exp (-α * r) * α ^ m
          = (α ^ m * (1 + r) ^ m) * Real.exp (-α * r) := by ring
        _ ≤ ((m.factorial : ℝ) * (Real.exp α * Real.exp (α * r))) * Real.exp (-α * r) :=
            mul_le_mul_of_nonneg_right hpow' hpos.le
        _ = (m.factorial : ℝ) * Real.exp α * (Real.exp (α * r) * Real.exp (-α * r)) := by ring
        _ = (m.factorial : ℝ) * Real.exp α := by rw [hcancel, mul_one]
    exact (mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le).trans hmul

/-- **L1f (quantitative):** For `ν > 0, t > 0` and any `s : ℝ`, there is a constant `C > 0`
(depending only on `ν, t, s`) such that `‖S(t) u‖_{H^s}² ≤ C ‖u‖_{L²}²` for every `u ∈ L²`. -/
theorem heatFlow_smoothing_bound {nu t : ℝ} (hnu : 0 < nu) (ht : 0 < t) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Mode2, MemH 0 u →
      MemH s (heatFlow nu t u) ∧ sobolevNormSq s (heatFlow nu t u) ≤ C * sobolevNormSq 0 u := by
  have hα : 0 < 2 * nu * t * (2 * Real.pi) ^ 2 := by positivity
  obtain ⟨C, hCpos, hCbnd⟩ := rpow_mul_exp_neg_bounded hα s
  refine ⟨C, hCpos, fun u hu => ?_⟩
  have hle : ∀ k : Freq,
      sobolevWeight k ^ s * vecNormSq (heatFlow nu t u k) ≤
      C * (sobolevWeight k ^ (0 : ℝ) * vecNormSq (u k)) := by
    intro k
    rw [show heatFlow nu t u k = fun i => (heatFactor nu t k : ℂ) * u k i from rfl,
      vecNormSq_smul_real, Real.rpow_zero, one_mul]
    have hsq : heatFactor nu t k ^ 2 = Real.exp (-(2 * nu * t * (2 * Real.pi) ^ 2) * freqNormSq k) := by
      unfold heatFactor
      rw [max_eq_left ht.le, sq, ← Real.exp_add]
      congr 1
      ring
    rw [hsq]
    have hb := hCbnd (freqNormSq k) (freqNormSq_nonneg k)
    change sobolevWeight k ^ s * Real.exp (-(2 * nu * t * (2 * Real.pi) ^ 2) * freqNormSq k) ≤ C at hb
    calc sobolevWeight k ^ s * (Real.exp (-(2 * nu * t * (2 * Real.pi) ^ 2) * freqNormSq k) * vecNormSq (u k))
        = (sobolevWeight k ^ s * Real.exp (-(2 * nu * t * (2 * Real.pi) ^ 2) * freqNormSq k)) * vecNormSq (u k) := by ring
      _ ≤ C * vecNormSq (u k) := mul_le_mul_of_nonneg_right hb (vecNormSq_nonneg _)
  have hnonneg : ∀ k : Freq, 0 ≤ sobolevWeight k ^ s * vecNormSq (heatFlow nu t u k) := fun k =>
    mul_nonneg (sobolevWeight_rpow_pos s k).le (vecNormSq_nonneg _)
  have hmem : MemH s (heatFlow nu t u) := Summable.of_nonneg_of_le hnonneg hle (hu.mul_left C)
  refine ⟨hmem, ?_⟩
  calc sobolevNormSq s (heatFlow nu t u)
      ≤ ∑' k : Freq, C * (sobolevWeight k ^ (0 : ℝ) * vecNormSq (u k)) :=
        hmem.tsum_le_tsum hle (hu.mul_left C)
    _ = C * sobolevNormSq 0 u := tsum_mul_left

/-- **L1f:** Infinite Sobolev smoothing for `ν > 0, t > 0`: `L²` data jump into `H^s` for every `s`. -/
theorem heatFlow_smoothing {nu t s : ℝ} (hnu : 0 < nu) (ht : 0 < t) {u : Mode2} (hu : MemH 0 u) :
    MemH s (heatFlow nu t u) := by
  obtain ⟨_, _, h⟩ := heatFlow_smoothing_bound hnu ht s
  exact (h u hu).1

/-! ## L1g: Modewise heat equation `∂ₜ (S(t) u) = ν Δ (S(t) u)` for `t > 0` -/

/-- **L1g:** For `t > 0`, every Fourier mode satisfies the heat ODE `∂ₜ u(k) = -ν (2π)² |k|² u(k)`. -/
theorem heatFlow_hasDerivAt {nu t : ℝ} (ht : 0 < t) (u : Mode2) (k : Freq) (i : Fin 2) :
    HasDerivAt (fun τ => heatFlow nu τ u k i) ((nu : ℂ) * laplacianMode (heatFlow nu t u) k i) t := by
  let a : ℝ := -nu * (2 * Real.pi) ^ 2 * freqNormSq k
  have hreal : HasDerivAt (fun τ : ℝ => Real.exp (a * τ)) (Real.exp (a * t) * a) t := by
    have hlin : HasDerivAt (fun τ : ℝ => a * τ) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    exact hlin.exp
  have hcompl : HasDerivAt (fun τ : ℝ => ((Real.exp (a * τ) : ℝ) : ℂ) * u k i)
      (((Real.exp (a * t) * a : ℝ) : ℂ) * u k i) t :=
    (hreal.ofReal_comp).mul_const (u k i)
  have hev : (fun τ : ℝ => heatFlow nu τ u k i) =ᶠ[𝓝 t]
      (fun τ : ℝ => ((Real.exp (a * τ) : ℝ) : ℂ) * u k i) := by
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    unfold heatFlow heatFactor
    rw [max_eq_left hτ.le]
    have harg : -nu * τ * (2 * Real.pi) ^ 2 * freqNormSq k = a * τ := by dsimp only [a]; ring
    rw [harg]
  refine (hcompl.congr_of_eventuallyEq hev).congr_deriv ?_
  unfold laplacianMode heatFlow heatFactor
  rw [max_eq_left ht.le]
  have hexp : a * t = -nu * t * (2 * Real.pi) ^ 2 * freqNormSq k := by dsimp only [a]; ring
  rw [hexp]
  dsimp only [a]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

end LeanBoard.NS2D
