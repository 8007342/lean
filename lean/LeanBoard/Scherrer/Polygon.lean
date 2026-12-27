import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Scherrer's theorem (1946): only squares live on graph paper

If a regular `n`-gon (`n ≥ 3`, positive radius `R > 0`) has all its vertices on the integer lattice `ℤ²`, then `n = 4`.

The proof avoids cyclotomic polynomials and Niven's theorem:
1. `edges_of_polygon`: pass from the circle vertices to consecutive integer edge vectors `e : ZMod n → ℤ × ℤ`
   satisfying `e (k + 1) = ζ * e k` where `ζ = exp(i σ · 2π/n)` (`σ = ±1`) and `e 0 ≠ (0, 0)`.
2. `sin_rat_of_edges`: taking the imaginary part of `e 1 * conj (e 0) = ζ * ‖e 0‖²` shows `sin (2π/n) ∈ ℚ`.
3. `no_edges_three`, `no_edges_six`: `sin (2π/3) = sin (2π/6) = √3 / 2`, contradicting irrationality of `√3`.
4. `no_edges_five`: infinite descent on `‖e 0‖² ∈ ℕ_{>0}` via `w k = e (k + 1) + e (k + 4) = (2 cos (2π/5)) e k`,
   using `π / 3 < 2π / 5 < π / 2` so `0 < 2 cos (2π/5) < 1`.
5. `no_edges_ge_seven`: infinite descent on `‖e 0‖² ∈ ℕ_{>0}` via `w k = e (k + 1) - e k = (ζ - 1) e k`,
   using `0 < π / n < π / 6` so `‖ζ - 1‖² = 4 sin²(π/n) ∈ (0, 1)`.

Prior art note (27 December 2026): see `research/lean/flow-candidates.md` (`work/4180-idea` `e9287bcb`). No earlier Lean
proof was found in Mathlib v4.37.1, `TauCetiProject/TauCeti` (`0866f4c`), `google-deepmind/formal-conjectures`
(`43e3765`), `ChironTheCentaur/formal-conjectures-proofs` (`3ebbe22`), or the file-name list of
`lefttosolve2/open-math-agents` (`2fbc949`). A wider search runs on `work/4182-ssrc`.
-/

namespace LeanBoard.Scherrer

/-- A regular `n`-gon (`n ≥ 3`, radius `R > 0`) whose vertices all lie on the integer lattice `ℤ²`, traversed
counterclockwise (`σ = 1`) or clockwise (`σ = -1`). -/
def IsRegularLatticePolygon (n : ℕ) (v : Fin n → ℤ × ℤ) : Prop :=
  3 ≤ n ∧ ∃ c : ℝ × ℝ, ∃ R : ℝ, 0 < R ∧ ∃ θ₀ : ℝ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ k : Fin n,
      ((v k).1 : ℝ) = c.1 + R * Real.cos (θ₀ + σ * (2 * Real.pi * (k : ℝ) / n)) ∧
      ((v k).2 : ℝ) = c.2 + R * Real.sin (θ₀ + σ * (2 * Real.pi * (k : ℝ) / n))

/-- Embed a lattice point `ℤ × ℤ` into `ℂ`. -/
def toComplex (p : ℤ × ℤ) : ℂ := ⟨p.1, p.2⟩

/-- Integer squared Euclidean norm of a lattice vector. -/
def normSqInt (p : ℤ × ℤ) : ℕ := p.1.natAbs ^ 2 + p.2.natAbs ^ 2

@[simp] theorem toComplex_re (p : ℤ × ℤ) : (toComplex p).re = p.1 := rfl
@[simp] theorem toComplex_im (p : ℤ × ℤ) : (toComplex p).im = p.2 := rfl

theorem normSq_toComplex (p : ℤ × ℤ) : Complex.normSq (toComplex p) = (normSqInt p : ℝ) := by
  simp only [Complex.normSq_apply, toComplex_re, toComplex_im, normSqInt, Nat.cast_add, Nat.cast_pow,
    Nat.cast_natAbs]
  push_cast
  rw [sq_abs, sq_abs]
  ring

theorem normSqInt_pos_iff (p : ℤ × ℤ) : 0 < normSqInt p ↔ p ≠ (0, 0) := by
  rcases p with ⟨x, y⟩
  simp only [normSqInt, ne_eq, Prod.mk.injEq, not_and_or]
  constructor
  · intro h
    by_contra h0
    push Not at h0
    simp [h0.1, h0.2] at h
  · rintro (hx | hy)
    · have : 0 < x.natAbs := Int.natAbs_pos.mpr hx
      positivity
    · have : 0 < y.natAbs := Int.natAbs_pos.mpr hy
      positivity

/-- Rotation by `σ · 2π / n` in `ℂ`. -/
noncomputable def rot (n : ℕ) (σ : ℝ) : ℂ :=
  Complex.exp (((σ * (2 * Real.pi / n) : ℝ) : ℂ) * Complex.I)

theorem rot_eq_cos_sin (n : ℕ) (σ : ℝ) :
    rot n σ = ⟨Real.cos (σ * (2 * Real.pi / n)), Real.sin (σ * (2 * Real.pi / n))⟩ := by
  apply Complex.ext
  · exact Complex.exp_ofReal_mul_I_re _
  · exact Complex.exp_ofReal_mul_I_im _

theorem normSq_rot (n : ℕ) (σ : ℝ) : Complex.normSq (rot n σ) = 1 := by
  rw [rot_eq_cos_sin, Complex.normSq_apply]
  simpa [sq] using Real.cos_sq_add_sin_sq (σ * (2 * Real.pi / n))

theorem rot_pow_n {n : ℕ} (hn : n ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : rot n σ ^ n = 1 := by
  unfold rot
  rw [← Complex.exp_natCast_mul]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rcases hσ with rfl | rfl
  · have : (n : ℂ) * (((1 * (2 * Real.pi / n) : ℝ) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
      push_cast; field_simp
    rw [this, Complex.exp_two_pi_mul_I]
  · have : (n : ℂ) * ((((-1) * (2 * Real.pi / n) : ℝ) : ℂ) * Complex.I) = -(2 * Real.pi * Complex.I) := by
      push_cast; field_simp
    rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

theorem rot_ne_one {n : ℕ} (hn : 3 ≤ n) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : rot n σ ≠ 1 := by
  intro h
  have hre : Real.cos (σ * (2 * Real.pi / n)) = 1 := by
    have := congrArg Complex.re h
    rwa [rot_eq_cos_sin] at this
  have hcos : Real.cos (2 * Real.pi / n) = 1 := by
    rcases hσ with rfl | rfl <;> simpa [Real.cos_neg] using hre
  have hpos : 0 < 2 * Real.pi / n := by positivity
  have hlt : 2 * Real.pi / n < Real.pi := by
    have hnR : (2 : ℝ) < n := by exact_mod_cast (by omega : 2 < n)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hlt.le hpos
  rw [Real.cos_zero] at this
  linarith

/-- Consecutive nonzero edge vectors of a regular lattice `n`-gon. -/
def IsRegularLatticeEdges (n : ℕ) (σ : ℝ) (e : ZMod n → ℤ × ℤ) : Prop :=
  e 0 ≠ (0, 0) ∧ ∀ k : ZMod n, toComplex (e (k + 1)) = rot n σ * toComplex (e k)

/-- Convert a regular lattice polygon into its cyclic sequence of consecutive edge vectors. -/
theorem edges_of_polygon {n : ℕ} {v : Fin n → ℤ × ℤ} (h : IsRegularLatticePolygon n v) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ e : ZMod n → ℤ × ℤ, IsRegularLatticeEdges n σ e := by
  obtain ⟨hn, c, R, hR, θ₀, σ, hσ, hv⟩ := h
  have hn0 : n ≠ 0 := by omega
  haveI : NeZero n := ⟨hn0⟩
  have hone : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
  let f : Fin n → ℤ × ℤ := fun k =>
    ((v ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1 - (v k).1,
     (v ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2 - (v k).2)
  let e : ZMod n → ℤ × ℤ := fun k => f ⟨k.val, k.val_lt⟩
  let w : ZMod n → ℂ := fun k =>
    (R : ℂ) * Complex.exp (((θ₀ + σ * (2 * Real.pi * (k.val : ℝ) / n) : ℝ) : ℂ) * Complex.I)
  have hw_eq : ∀ k : ZMod n, toComplex (v ⟨k.val, k.val_lt⟩) = (⟨c.1, c.2⟩ : ℂ) + w k := by
    intro k
    have ⟨h1, h2⟩ := hv ⟨k.val, k.val_lt⟩
    dsimp only [Fin.val_mk] at h1 h2
    apply Complex.ext
    · simp only [toComplex_re, Complex.add_re, w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
      exact h1
    · simp only [toComplex_im, Complex.add_im, w, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
      exact h2
  have hw_step : ∀ k : ZMod n, w (k + 1) = rot n σ * w k := by
    intro k
    have hval : (k + 1).val = (k.val + 1) % n := by
      rw [ZMod.val_add, hone]
    have hexp : Complex.exp (((θ₀ + σ * (2 * Real.pi * ((k + 1).val : ℝ) / n) : ℝ) : ℂ) * Complex.I) =
        rot n σ * Complex.exp (((θ₀ + σ * (2 * Real.pi * (k.val : ℝ) / n) : ℝ) : ℂ) * Complex.I) := by
      unfold rot
      rw [← Complex.exp_add, hval]
      by_cases hlt : k.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt]
        congr 1; push_cast; ring
      · have heq : k.val + 1 = n := by have := k.val_lt; omega
        rw [heq, Nat.mod_self]
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        have hkC : (k.val : ℂ) = n - 1 := by exact_mod_cast (by omega : (k.val : ℤ) = n - 1)
        have hdiff : ((θ₀ + σ * (2 * Real.pi * ((0 : ℕ) : ℝ) / n) : ℝ) : ℂ) * Complex.I =
            ((σ * (2 * Real.pi / n) : ℝ) : ℂ) * Complex.I +
              ((θ₀ + σ * (2 * Real.pi * (k.val : ℝ) / n) : ℝ) : ℂ) * Complex.I -
              (σ : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; rw [hkC]; field_simp; ring
        rw [hdiff, Complex.exp_sub]
        rcases hσ with rfl | rfl <;> simp [Complex.exp_neg, Complex.exp_two_pi_mul_I]
    dsimp only [w]
    rw [hexp]; ring
  have he_eq : ∀ k : ZMod n, toComplex (e k) = (rot n σ - 1) * w k := by
    intro k
    have hidx : (⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨(k + 1).val, (k + 1).val_lt⟩ := by
      ext; simp [ZMod.val_add, hone]
    have hsub : toComplex (e k) = toComplex (v ⟨(k + 1).val, (k + 1).val_lt⟩) - toComplex (v ⟨k.val, k.val_lt⟩) := by
      apply Complex.ext <;> simp [e, f, hidx]
    rw [hsub, hw_eq (k + 1), hw_eq k, hw_step k]
    ring
  refine ⟨σ, hσ, e, ?_, ?_⟩
  · intro he0
    have h0 : toComplex (e 0) = 0 := by apply Complex.ext <;> simp [he0]
    rw [he_eq 0] at h0
    have hrot : rot n σ - 1 ≠ 0 := sub_ne_zero.mpr (rot_ne_one hn hσ)
    have hw0 : w 0 ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
    exact mul_ne_zero hrot hw0 h0
  · intro k
    rw [he_eq (k + 1), he_eq k, hw_step k]
    ring

/-- If a regular lattice `n`-gon exists, then `sin (2π / n)` is rational. -/
theorem sin_rat_of_edges {n : ℕ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e : ZMod n → ℤ × ℤ}
    (he : IsRegularLatticeEdges n σ e) : ∃ q : ℚ, Real.sin (2 * Real.pi / n) = q := by
  have hnorm_pos : (0 : ℝ) < normSqInt (e 0) :=
    Nat.cast_pos.mpr ((normSqInt_pos_iff (e 0)).mpr he.1)
  have hmul : toComplex (e 1) * starRingEnd ℂ (toComplex (e 0)) = rot n σ * (normSqInt (e 0) : ℝ) := by
    have h1 := he.2 0
    simp only [zero_add] at h1
    rw [h1, mul_assoc, Complex.mul_conj, normSq_toComplex]
  have him : ((e 1).2 * (e 0).1 - (e 1).1 * (e 0).2 : ℝ) =
      Real.sin (σ * (2 * Real.pi / n)) * (normSqInt (e 0) : ℝ) := by
    have := congrArg Complex.im hmul
    simp only [Complex.mul_im, toComplex_re, toComplex_im, Complex.conj_re, Complex.conj_im,
      rot_eq_cos_sin, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero] at this
    linarith
  let q : ℚ := (((e 1).2 * (e 0).1 - (e 1).1 * (e 0).2 : ℤ) : ℚ) / (normSqInt (e 0) : ℚ)
  have hrat : Real.sin (σ * (2 * Real.pi / n)) = (q : ℝ) := by
    have hne : (normSqInt (e 0) : ℝ) ≠ 0 := hnorm_pos.ne'
    dsimp only [q]
    push_cast
    rw [eq_div_iff hne]
    exact him.symm
  rcases hσ with rfl | rfl
  · exact ⟨q, by simpa using hrat⟩
  · refine ⟨-q, ?_⟩
    rw [show (-1 : ℝ) * (2 * Real.pi / n) = -(2 * Real.pi / n) by ring, Real.sin_neg] at hrat
    push_cast
    linarith

private theorem not_rat_sqrt_three_div_two : ¬ ∃ q : ℚ, Real.sqrt 3 / 2 = q := by
  rintro ⟨q, hq⟩
  have h : Real.sqrt 3 = ((2 * q : ℚ) : ℝ) := by push_cast; linarith
  exact (Nat.prime_three.irrational_sqrt) ⟨2 * q, h.symm⟩

/-- No equilateral triangle lies on `ℤ²`. -/
theorem no_edges_three {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e : ZMod 3 → ℤ × ℤ}
    (he : IsRegularLatticeEdges 3 σ e) : False := by
  obtain ⟨q, hq⟩ := sin_rat_of_edges hσ he
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  exact not_rat_sqrt_three_div_two ⟨q, hsin ▸ hq⟩

/-- No regular hexagon lies on `ℤ²`. -/
theorem no_edges_six {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e : ZMod 6 → ℤ × ℤ}
    (he : IsRegularLatticeEdges 6 σ e) : False := by
  obtain ⟨q, hq⟩ := sin_rat_of_edges hσ he
  have hsin : Real.sin (2 * Real.pi / 6) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 6 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three]
  exact not_rat_sqrt_three_div_two ⟨q, hsin ▸ hq⟩

/-- No regular pentagon lies on `ℤ²`: `w k = e (k + 1) + e (k + 4)` shrinks the edge length by `2 cos (2π/5) ∈ (0, 1)`. -/
theorem no_edges_five {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ e : ZMod 5 → ℤ × ℤ, IsRegularLatticeEdges 5 σ e → False := by
  have hc_pos : 0 < 2 * Real.cos (2 * Real.pi / 5) := by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi / 5)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    linarith
  have hc_lt : 2 * Real.cos (2 * Real.pi / 5) < 1 := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity : (0 : ℝ) ≤ Real.pi / 3)
      (by linarith [Real.pi_pos] : 2 * Real.pi / 5 ≤ Real.pi) (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_three] at hlt
    linarith
  have hsq_pos : 0 < (2 * Real.cos (2 * Real.pi / 5)) ^ 2 := by positivity
  have hsq_lt : (2 * Real.cos (2 * Real.pi / 5)) ^ 2 < 1 := by nlinarith
  suffices h : ∀ m : ℕ, ∀ e : ZMod 5 → ℤ × ℤ, normSqInt (e 0) = m → IsRegularLatticeEdges 5 σ e → False from
    fun e he => h _ e rfl he
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro e hm he
    let w : ZMod 5 → ℤ × ℤ := fun k => ((e (k + 1)).1 + (e (k + 4)).1, (e (k + 1)).2 + (e (k + 4)).2)
    have hrot_conj : rot 5 σ ^ 4 = starRingEnd ℂ (rot 5 σ) := by
      have h5 : rot 5 σ ^ 5 = 1 := rot_pow_n (by omega) hσ
      have hunit : rot 5 σ * starRingEnd ℂ (rot 5 σ) = 1 := by
        rw [Complex.mul_conj, normSq_rot, Complex.ofReal_one]
      have hne : rot 5 σ ≠ 0 := fun hz => by simp [hz] at hunit
      apply mul_left_cancel₀ hne
      calc
        rot 5 σ * rot 5 σ ^ 4 = rot 5 σ ^ 5 := by ring
        _ = 1 := h5
        _ = rot 5 σ * starRingEnd ℂ (rot 5 σ) := hunit.symm
    have hstep4 : ∀ k : ZMod 5, toComplex (e (k + 4)) = starRingEnd ℂ (rot 5 σ) * toComplex (e k) := by
      intro k
      have h1 := he.2 k
      have h2 := he.2 (k + 1)
      have h3 := he.2 (k + 2)
      have h4 := he.2 (k + 3)
      have e2 : k + 1 + 1 = k + 2 := by ring
      have e3 : k + 2 + 1 = k + 3 := by ring
      have e4 : k + 3 + 1 = k + 4 := by ring
      rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
      rw [h4, h3, h2, h1, ← hrot_conj]; ring
    have hw_eq : ∀ k : ZMod 5, toComplex (w k) = ((2 * Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) * toComplex (e k) := by
      intro k
      have hadd : toComplex (w k) = toComplex (e (k + 1)) + toComplex (e (k + 4)) := by
        apply Complex.ext <;> simp [w]
      rw [hadd, he.2 k, hstep4 k, ← add_mul]
      congr 1
      apply Complex.ext
      · simp only [Complex.add_re, rot_eq_cos_sin, Complex.conj_re, Complex.ofReal_re]
        rcases hσ with rfl | rfl
        · simp; ring
        · simp [Real.cos_neg]; ring
      · simp only [Complex.add_im, rot_eq_cos_sin, Complex.conj_im, Complex.ofReal_im]
        ring
    have hnorm : (normSqInt (w 0) : ℝ) = (2 * Real.cos (2 * Real.pi / 5)) ^ 2 * (normSqInt (e 0) : ℝ) := by
      rw [← normSq_toComplex, hw_eq 0, Complex.normSq_mul, Complex.normSq_ofReal, normSq_toComplex]; ring
    have hm_pos : (0 : ℝ) < normSqInt (e 0) :=
      Nat.cast_pos.mpr ((normSqInt_pos_iff (e 0)).mpr he.1)
    have hw_pos : 0 < normSqInt (w 0) := by
      exact_mod_cast (by nlinarith : (0 : ℝ) < normSqInt (w 0))
    have hw_lt : normSqInt (w 0) < m := by
      rw [← hm]
      exact_mod_cast (by nlinarith : (normSqInt (w 0) : ℝ) < normSqInt (e 0))
    have hw_edges : IsRegularLatticeEdges 5 σ w := by
      refine ⟨(normSqInt_pos_iff (w 0)).mp hw_pos, fun k => ?_⟩
      rw [hw_eq (k + 1), he.2 k, hw_eq k]; ring
    exact ih (normSqInt (w 0)) hw_lt w rfl hw_edges

/-- No regular `n`-gon with `n ≥ 7` lies on `ℤ²`: `w k = e (k + 1) - e k` shrinks the edge length by
`‖ζ - 1‖ = 2 sin (π / n) ∈ (0, 1)`. -/
theorem no_edges_ge_seven {n : ℕ} (hn : 7 ≤ n) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ e : ZMod n → ℤ × ℤ, IsRegularLatticeEdges n σ e → False := by
  have hpi_pos : 0 < Real.pi / n := by positivity
  have hpi_lt : Real.pi / n < Real.pi / 6 := by
    have hnR : (6 : ℝ) < n := by exact_mod_cast (by omega : 6 < n)
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) hnR
  have hs_pos : 0 < Real.sin (Real.pi / n) := Real.sin_pos_of_pos_of_lt_pi hpi_pos (by linarith [Real.pi_pos])
  have hs_lt : Real.sin (Real.pi / n) < 1 / 2 := by
    have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / n)
      (by linarith [Real.pi_pos] : Real.pi / 6 ≤ Real.pi / 2) hpi_lt
    rwa [Real.sin_pi_div_six] at hlt
  have hnsq : Complex.normSq (rot n σ - 1) = 4 * Real.sin (Real.pi / n) ^ 2 := by
    rw [rot_eq_cos_sin]
    have hdef : Complex.normSq (⟨Real.cos (σ * (2 * Real.pi / n)), Real.sin (σ * (2 * Real.pi / n))⟩ - 1) =
        (Real.cos (σ * (2 * Real.pi / n)) - 1) ^ 2 + Real.sin (σ * (2 * Real.pi / n)) ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [hdef]
    have hcos_eq : Real.cos (σ * (2 * Real.pi / n)) = Real.cos (2 * Real.pi / n) := by
      rcases hσ with rfl | rfl <;> simp [Real.cos_neg]
    have hsin_sq : Real.sin (σ * (2 * Real.pi / n)) ^ 2 = Real.sin (2 * Real.pi / n) ^ 2 := by
      rcases hσ with rfl | rfl <;> simp [Real.sin_neg]
    rw [hcos_eq, hsin_sq]
    have hdouble : Real.cos (2 * Real.pi / n) = 1 - 2 * Real.sin (Real.pi / n) ^ 2 := by
      have := Real.cos_two_mul (Real.pi / n)
      rw [show 2 * (Real.pi / n) = 2 * Real.pi / n by ring] at this
      linarith [Real.cos_sq_add_sin_sq (Real.pi / n)]
    linarith [Real.cos_sq_add_sin_sq (2 * Real.pi / n)]
  have hfac_pos : 0 < Complex.normSq (rot n σ - 1) := by rw [hnsq]; positivity
  have hfac_lt : Complex.normSq (rot n σ - 1) < 1 := by rw [hnsq]; nlinarith
  suffices h : ∀ m : ℕ, ∀ e : ZMod n → ℤ × ℤ, normSqInt (e 0) = m → IsRegularLatticeEdges n σ e → False from
    fun e he => h _ e rfl he
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro e hm he
    let w : ZMod n → ℤ × ℤ := fun k => ((e (k + 1)).1 - (e k).1, (e (k + 1)).2 - (e k).2)
    have hw_eq : ∀ k : ZMod n, toComplex (w k) = (rot n σ - 1) * toComplex (e k) := by
      intro k
      have hsub : toComplex (w k) = toComplex (e (k + 1)) - toComplex (e k) := by
        apply Complex.ext <;> simp [w]
      rw [hsub, he.2 k]; ring
    have hnorm : (normSqInt (w 0) : ℝ) = Complex.normSq (rot n σ - 1) * (normSqInt (e 0) : ℝ) := by
      rw [← normSq_toComplex, hw_eq 0, Complex.normSq_mul, normSq_toComplex]
    have hm_pos : (0 : ℝ) < normSqInt (e 0) :=
      Nat.cast_pos.mpr ((normSqInt_pos_iff (e 0)).mpr he.1)
    have hw_pos : 0 < normSqInt (w 0) := by
      exact_mod_cast (by nlinarith : (0 : ℝ) < normSqInt (w 0))
    have hw_lt : normSqInt (w 0) < m := by
      rw [← hm]
      exact_mod_cast (by nlinarith : (normSqInt (w 0) : ℝ) < normSqInt (e 0))
    have hw_edges : IsRegularLatticeEdges n σ w := by
      refine ⟨(normSqInt_pos_iff (w 0)).mp hw_pos, fun k => ?_⟩
      rw [hw_eq (k + 1), he.2 k, hw_eq k]; ring
    exact ih (normSqInt (w 0)) hw_lt w rfl hw_edges

/-- **Scherrer's theorem (1946).** The only regular `n`-gon (`n ≥ 3`, positive radius) whose vertices all lie on the
integer lattice `ℤ²` is the square (`n = 4`). -/
theorem scherrer_regular_lattice_polygon {n : ℕ} {v : Fin n → ℤ × ℤ} (h : IsRegularLatticePolygon n v) :
    n = 4 := by
  have hn3 : 3 ≤ n := h.1
  obtain ⟨σ, hσ, e, he⟩ := edges_of_polygon h
  by_contra hne4
  by_cases h7 : 7 ≤ n
  · exact no_edges_ge_seven h7 hσ e he
  · interval_cases n
    · exact no_edges_three hσ he
    · exact hne4 rfl
    · exact no_edges_five hσ e he
    · exact no_edges_six hσ he

end LeanBoard.Scherrer
