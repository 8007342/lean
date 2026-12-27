import LeanBoard.Scherrer.Regular
import LeanBoard.Scherrer.Test

/-!
# Hostile tests for "only squares live on graph paper"

* `square_ok`, `tilted_ok`: two squares meet the definition of the trusted statement. So the theorem has something to
  say yes to.
* `four_is_square`: the theorem says `n = 4`, and four corners do mean a square.
* `back_and_forth`, `rectangle_out`: what the definition keeps out, and why "no two corners are the same" and "equal
  sides" are in it.
* `rhombus_out`: a rhombus has equal sides, but its corners are not on a circle.
* `star_ok`: the star with five points meets the definition. So the theorem says that no such star has its corners on
  the grid either.
* `space_hexagon`: the hexagon in space of `Test.lean` is a true regular hexagon: its corners have the same distances
  from each other as those of a regular hexagon in the plane. So in space the theorem is false.
* `irrational_ok`: for every `n` there is a regular polygon, if the corners may be anywhere. So "fractions" is needed.
-/

open LatticePolygons

namespace LeanBoard.Scherrer.Attack

lemma dist_eq_sqrt (p q : E) : dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- The square with the corners `(0, 0)`, `(1, 0)`, `(1, 1)`, `(0, 1)`. -/
theorem square_ok : IsRegularPolygon (![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]] : Fin 4 → E) := by
  refine ⟨by norm_num, fun j k h => ?_, ⟨!₂[1 / 2, 1 / 2], Real.sqrt (1 / 2), fun k => ?_⟩, 1, fun k => ?_⟩
  · have h0 := congrArg (fun p : E => p 0) h
    have h1 := congrArg (fun p : E => p 1) h
    fin_cases j <;> fin_cases k <;> simp at h0 h1 ⊢
  · fin_cases k <;> rw [dist_eq_sqrt] <;> congr 1 <;> simp <;> norm_num
  · fin_cases k <;> rw [dist_eq_sqrt, Real.sqrt_eq_one] <;> simp

/-- A tilted one: `(0, 0)`, `(3, 1)`, `(2, 4)`, `(-1, 3)`. -/
theorem tilted_ok : IsRegularPolygon (![!₂[0, 0], !₂[3, 1], !₂[2, 4], !₂[-1, 3]] : Fin 4 → E) := by
  refine ⟨by norm_num, fun j k h => ?_, ⟨!₂[1, 2], Real.sqrt 5, fun k => ?_⟩, Real.sqrt 10, fun k => ?_⟩
  · have h0 := congrArg (fun p : E => p 0) h
    have h1 := congrArg (fun p : E => p 1) h
    fin_cases j <;> fin_cases k <;> simp at h0 h1 ⊢
  · fin_cases k <;> rw [dist_eq_sqrt] <;> congr 1 <;> simp <;> norm_num
  · fin_cases k <;> rw [dist_eq_sqrt] <;> congr 1 <;> simp <;> norm_num

/-- **Why the corners must be different**: go to and fro between two points, three times. All corners are on a circle
and all six sides have the length 2. But this is no polygon. -/
theorem back_and_forth : let v : Fin 6 → E := ![!₂[1, 0], !₂[-1, 0], !₂[1, 0], !₂[-1, 0], !₂[1, 0], !₂[-1, 0]]
    (∀ k, dist (v k) !₂[0, 0] = 1) ∧ (∀ k, dist (v k) (v (k + 1)) = 2) ∧ ¬ IsRegularPolygon v := by
  refine ⟨fun k => ?_, fun k => ?_, fun h => absurd (h.2.1 0 2 rfl) (by decide)⟩
  · fin_cases k <;> rw [dist_eq_sqrt, Real.sqrt_eq_one] <;> simp
  · fin_cases k <;> rw [dist_eq_sqrt, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)] <;> simp <;> norm_num

/-- A rectangle that is not a square is kept out: its sides are not equal. -/
theorem rectangle_out : ¬ IsRegularPolygon (![!₂[0, 0], !₂[2, 0], !₂[2, 1], !₂[0, 1]] : Fin 4 → E) := by
  rintro ⟨-, -, -, s, hs⟩
  have h0 := hs 0
  have h1 := hs 1
  rw [← h1, dist_eq_sqrt, dist_eq_sqrt, Real.sqrt_inj (by positivity) (by positivity)] at h0
  simp at h0
  norm_num at h0

/-- A rhombus that is not a square is kept out: its sides are equal, but its corners are not on a circle. -/
theorem rhombus_out : let v : Fin 4 → E := ![!₂[2, 0], !₂[0, 1], !₂[-2, 0], !₂[0, -1]]
    (∀ k, dist (v k) (v (k + 1)) = Real.sqrt 5) ∧ ¬ IsRegularPolygon v := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k <;> rw [dist_eq_sqrt] <;> congr 1 <;> simp <;> norm_num
  · rintro ⟨-, -, ⟨c, r, hc⟩, -⟩
    have h : ∀ k, _ := fun k => (dist_eq_sqrt _ c).symm.trans (hc k)
    have h02 := (h 0).trans (h 2).symm
    have h13 := (h 1).trans (h 3).symm
    have h01 := (h 0).trans (h 1).symm
    rw [Real.sqrt_inj (by positivity) (by positivity)] at h02 h13 h01
    simp at h02 h13 h01
    nlinarith

/-- **Stars are meant too**: the star with five points, along its long lines. -/
theorem star_ok : IsRegularPolygon fun k : Fin 5 => (!₂[Real.cos (2 * (2 * Real.pi * k / 5)),
    Real.sin (2 * (2 * Real.pi * k / 5))] : E) := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) ^ 2) 5 :=
    (Complex.isPrimitiveRoot_exp 5 (by norm_num)).pow_of_coprime 2 (by norm_num)
  refine (isRegularPolygon_iff _).2 ⟨by norm_num, 0, 1, _, one_ne_zero, hζ, fun k => ?_⟩
  have e : (Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) ^ 2) ^ (k : ℕ) =
      Complex.exp (((2 * (2 * Real.pi * k / 5) : ℝ) : ℂ) * Complex.I) := by
    rw [← pow_mul, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [e, zero_add, mul_one]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]
    rfl
  · rw [Complex.exp_ofReal_mul_I_im]
    rfl

/-- For every `n ≥ 3` there is a regular polygon with `n` corners. So "fractions" is needed in the theorem. -/
theorem irrational_ok {n : ℕ} [NeZero n] (hn : 3 ≤ n) : ∃ v : Fin n → E, IsRegularPolygon v :=
  ⟨_, circle_isRegular hn 0 0 0 one_pos (Or.inl rfl)⟩

/-- **In space it is false**: the hexagon `(1, -1, 0)`, `(1, 0, -1)`, `(0, 1, -1)`, `(-1, 1, 0)`, `(-1, 0, 1)`,
`(0, -1, 1)` has whole-number corners, and it is congruent to a regular hexagon in the plane. -/
theorem space_hexagon : ∃ w : Fin 6 → E, IsRegularPolygon w ∧ ∀ j k, dist (w j) (w k) ^ 2 =
    (Test.distSq3 ((![(1, -1, 0), (1, 0, -1), (0, 1, -1), (-1, 1, 0), (-1, 0, 1), (0, -1, 1)] : Fin 6 → ℤ × ℤ × ℤ) j)
      ((![(1, -1, 0), (1, 0, -1), (0, 1, -1), (-1, 1, 0), (-1, 0, 1), (0, -1, 1)] : Fin 6 → ℤ × ℤ × ℤ) k) : ℝ) := by
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℝ, 0 < p ∧ p ^ 2 = 1 / 2 := ⟨_, Real.sqrt_pos.2 (by norm_num), Real.sq_sqrt (by norm_num)⟩
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 2 = 3 / 2 := ⟨_, Real.sqrt_pos.2 (by norm_num), Real.sq_sqrt (by norm_num)⟩
  let w : Fin 6 → E := ![!₂[2 * p, 0], !₂[p, q], !₂[-p, q], !₂[-(2 * p), 0], !₂[-p, -q], !₂[p, -q]]
  have hd : ∀ j k, dist (w j) (w k) ^ 2 = (Test.distSq3
      ((![(1, -1, 0), (1, 0, -1), (0, 1, -1), (-1, 1, 0), (-1, 0, 1), (0, -1, 1)] : Fin 6 → ℤ × ℤ × ℤ) j)
      ((![(1, -1, 0), (1, 0, -1), (0, 1, -1), (-1, 1, 0), (-1, 0, 1), (0, -1, 1)] : Fin 6 → ℤ × ℤ × ℤ) k) : ℝ) := by
    intro j k
    rw [dist_eq_sqrt, Real.sq_sqrt (by positivity)]
    fin_cases j <;> fin_cases k <;> simp [w, Test.distSq3] <;> ring_nf <;> norm_num [hp, hq]
  refine ⟨w, ⟨by norm_num, fun j k h => ?_, ⟨!₂[0, 0], Real.sqrt 2, fun k => ?_⟩, Real.sqrt 2, fun k => ?_⟩, hd⟩
  · have h1 := hd j k
    rw [h, dist_self, zero_pow two_ne_zero] at h1
    have h2 : Test.distSq3
      ((![(1, -1, 0), (1, 0, -1), (0, 1, -1), (-1, 1, 0), (-1, 0, 1), (0, -1, 1)] : Fin 6 → ℤ × ℤ × ℤ) j)
      ((![(1, -1, 0), (1, 0, -1), (0, 1, -1), (-1, 1, 0), (-1, 0, 1), (0, -1, 1)] : Fin 6 → ℤ × ℤ × ℤ) k) = 0 := by
      exact_mod_cast h1.symm
    clear * - h2
    revert j k
    decide
  · rw [dist_eq_sqrt]
    congr 1
    fin_cases k <;> simp [w] <;> ring_nf <;> norm_num [hp, hq]
  · rw [← Real.sqrt_sq (dist_nonneg (x := w k) (y := w (k + 1))), hd]
    congr 1
    fin_cases k <;> simp [Test.distSq3]

/-- **Four corners do mean a square**: the two diagonals are equal, and by Pythagoras there is a right angle at the
corner `v 1`. (The sides are equal by definition.) -/
theorem four_is_square {v : Fin 4 → E} (h : IsRegularPolygon v) : dist (v 0) (v 2) = dist (v 1) (v 3) ∧
    dist (v 0) (v 2) ^ 2 = dist (v 0) (v 1) ^ 2 + dist (v 1) (v 2) ^ 2 := by
  obtain ⟨-, c, z, ζ, -, hζ, hv⟩ := (isRegularPolygon_iff v).1 h
  have h2 : ζ ^ 2 = -1 := by
    have h4 : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination hζ.pow_eq_one
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd (hζ.dvd_of_pow_eq_one 2 (sub_eq_zero.1 h)) (by decide)
    · exact eq_neg_of_add_eq_zero_left h
  have h1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by norm_num)
  have e0 : toC (v 0) = c + z := by simpa using hv 0
  have e1 : toC (v 1) = c + ζ * z := by simpa using hv 1
  have e2 : toC (v 2) = c - z := (hv 2).trans (by change c + ζ ^ 2 * z = _; rw [h2]; ring)
  have e3 : toC (v 3) = c - ζ * z := (hv 3).trans (by change c + ζ ^ 3 * z = _; rw [pow_succ, h2]; ring)
  have hw : ‖ζ * z‖ = ‖z‖ := by rw [norm_mul, h1, one_mul]
  have p := parallelogram_law_with_norm ℝ z (ζ * z)
  simp only [dist_eq_norm_toC, e0, e1, e2, e3]
  rw [show c + z - (c - z) = 2 * z by ring, show c + ζ * z - (c - ζ * z) = 2 * (ζ * z) by ring,
    show c + z - (c + ζ * z) = z - ζ * z by ring, show c + ζ * z - (c - z) = z + ζ * z by ring,
    norm_mul, norm_mul 2, hw]
  refine ⟨rfl, ?_⟩
  rw [hw] at p
  rw [Complex.norm_ofNat]
  linarith

end LeanBoard.Scherrer.Attack
