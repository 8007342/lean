import LeanBoard.Defs.RegularPolygon
import LeanBoard.Scherrer.Polygon

/-!
# Regular polygons without cosine and sine, and corners that are fractions

`Defs/RegularPolygon.lean` describes a regular polygon by distances only: different corners on a circle, with equal
sides.

* `isRegularPolygon_iff`: this is the same as: turn one point again and again by the same angle round a centre; after
  `n` turns, and not before, it is back. So the ordinary regular polygons and the regular stars are meant, and nothing
  else.
* `circle_isRegular`: the corners given by cosine and sine meet the definition.
* `eq_four_of_rational`: if all corners have fractions as coordinates, then `n = 4`. This is Scherrer's theorem, a
  little stronger: for whole numbers it is in `Polygon.lean`, and stars are included here.

Why the turn is always the same: let `u`, `w`, `t` be three corners in a row, seen from the centre. Equal distances give
`(t - u) (w² - u t) = 0` in the complex numbers. The corners `t` and `u` are different, so `t / w = w / u`.
-/

open LatticePolygons
open scoped Fin.NatCast Fin.CommRing

namespace LeanBoard.Scherrer

/-- The plane. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- A point of the plane as a complex number. -/
def toC (p : E) : ℂ := ⟨p 0, p 1⟩

lemma dist_eq_norm_toC (p q : E) : dist p q = ‖toC p - toC q‖ := by
  refine (pow_left_inj₀ dist_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  simp [toC]
  ring

lemma toC_injective : Function.Injective toC := fun p q h => by
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

/-- Three points in a row on a circle, with equal steps, where the third is not the first: the second step is the same
turn as the first. -/
lemma same_turn {u w t : ℂ} {r : ℝ} (hr : r ≠ 0) (hu : ‖u‖ = r) (hw : ‖w‖ = r) (ht : ‖t‖ = r) (h : ‖u - w‖ = ‖w - t‖)
    (hne : t ≠ u) : t * u = w * w := by
  have conj : ∀ z : ℂ, ‖z‖ = r → z * starRingEnd ℂ z = (r : ℂ) ^ 2 := fun z hz => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    push_cast
    rfl
  have cu := conj u hu
  have cw := conj w hw
  have ct := conj t ht
  have hs : (u - w) * starRingEnd ℂ (u - w) = (w - t) * starRingEnd ℂ (w - t) := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h]
  rw [map_sub, map_sub] at hs
  have hr' : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hr)
  have key : (r : ℂ) ^ 2 * ((t - u) * (w * w - t * u)) = 0 := by
    generalize starRingEnd ℂ u = u' at *
    generalize starRingEnd ℂ w = w' at *
    generalize starRingEnd ℂ t = t' at *
    -- `u w' + w u' = w t' + t w'`, and multiply by `u w t`
    have h1 : u * w' + w * u' = w * t' + t * w' := by linear_combination cu - ct - hs
    linear_combination (u * w * t) * h1 - (u ^ 2 * t - t ^ 2 * u) * cw - (w ^ 2 * t) * cu + (w ^ 2 * u) * ct
  have h2 := (mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hr')).resolve_left (sub_ne_zero.2 hne)
  exact (sub_eq_zero.1 h2).symm

/-- **What the definition means**: the corners are `c + ζ^k z`, where `ζ` is a turn that is back after `n` times and not
before. -/
theorem isRegularPolygon_iff {n : ℕ} [NeZero n] (v : Fin n → E) : IsRegularPolygon v ↔
    3 ≤ n ∧ ∃ c z ζ : ℂ, z ≠ 0 ∧ IsPrimitiveRoot ζ n ∧ ∀ k, toC (v k) = c + ζ ^ (k : ℕ) * z := by
  constructor
  · rintro ⟨hn, hinj, ⟨c, r, hc⟩, s, hs⟩
    refine ⟨hn, ?_⟩
    set y : Fin n → ℂ := fun k => toC (v k) - toC c with hy
    have yn : ∀ k, ‖y k‖ = r := fun k => by rw [← hc k, dist_eq_norm_toC]
    have yinj : ∀ j k, y j = y k → j = k := fun j k h => hinj j k (toC_injective (sub_left_injective h))
    have cast0 : ∀ m : ℕ, ((m : ℕ) : Fin n) = 0 ↔ n ∣ m := fun m => Fin.natCast_eq_zero
    have hr : r ≠ 0 := fun h0 => by
      have h1 : ((1 : ℕ) : Fin n) = 0 := yinj _ _ (by
        rw [norm_eq_zero.1 ((yn _).trans h0), norm_eq_zero.1 ((yn 0).trans h0)])
      have := Nat.le_of_dvd one_pos ((cast0 1).1 h1)
      omega
    have y0 : ∀ k, y k ≠ 0 := fun k h => hr (by rw [← yn k, h, norm_zero])
    have step : ∀ k, y (k + 1 + 1) * y k = y (k + 1) * y (k + 1) := fun k => by
      refine same_turn hr (yn _) (yn _) (yn _) ?_ fun h => ?_
      · simp only [hy, sub_sub_sub_cancel_right]
        rw [← dist_eq_norm_toC, ← dist_eq_norm_toC, hs, hs]
      · have h1 := yinj _ _ h
        have h2 : ((2 : ℕ) : Fin n) = 0 := by
          have h3 : k + (1 + 1) = k + 0 := by rw [← add_assoc, h1, add_zero]
          have h4 := add_left_cancel h3
          push_cast
          rw [← h4]
          exact one_add_one_eq_two.symm
        have := Nat.le_of_dvd two_pos ((cast0 2).1 h2)
        omega
    set ζ := y 1 / y 0 with hζ
    have pw : ∀ m : ℕ, y (m : Fin n) = ζ ^ m * y 0 ∧ y ((m + 1 : ℕ) : Fin n) = ζ ^ (m + 1) * y 0 := fun m => by
      induction m with
      | zero =>
          refine ⟨by simp, ?_⟩
          rw [zero_add, pow_one, hζ, div_mul_cancel₀ _ (y0 0), Nat.cast_one]
      | succ m ih =>
          refine ⟨ih.2, ?_⟩
          have h1 := step (m : Fin n)
          rw [← Nat.cast_succ, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.succ_eq_add_one, ih.1, ih.2] at h1
          have hz : ζ ≠ 0 := div_ne_zero (y0 1) (y0 0)
          refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero m hz) (y0 0)) (h1.trans ?_)
          ring
    refine ⟨toC c, y 0, ζ, y0 0, ⟨?_, fun m hm => ?_⟩, fun k => ?_⟩
    · have h1 := (pw n).1
      rw [(cast0 n).2 dvd_rfl] at h1
      exact mul_right_cancel₀ (y0 0) (by rw [← h1, one_mul])
    · exact (cast0 m).1 (yinj _ _ (by rw [(pw m).1, hm, one_mul]))
    · have h1 := (pw k).1
      rw [Fin.cast_val_eq_self] at h1
      rw [← h1]
      simp [hy]
  · rintro ⟨hn, c, z, ζ, hz, hζ, hv⟩
    have h1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
    refine ⟨hn, fun j k h => ?_, ⟨!₂[c.re, c.im], ‖z‖, fun k => ?_⟩, ‖(1 - ζ) * z‖, fun k => ?_⟩
    · have h2 := congrArg toC h
      rw [hv, hv] at h2
      exact Fin.ext (hζ.pow_inj j.2 k.2 (mul_right_cancel₀ hz (add_left_cancel h2)))
    · have hc : toC !₂[c.re, c.im] = c := by apply Complex.ext <;> simp [toC]
      rw [dist_eq_norm_toC, hc, hv, add_sub_cancel_left, norm_mul, norm_pow, h1, one_pow, one_mul]
    · have h2 : ζ ^ ((k + 1 : Fin n) : ℕ) = ζ ^ ((k : ℕ) + 1) := by
        have e : k + 1 = (((k : ℕ) + 1 : ℕ) : Fin n) := by
          rw [Nat.cast_add, Fin.cast_val_eq_self, Nat.cast_one]
        rw [e, Fin.val_natCast, ← pow_eq_pow_mod _ hζ.pow_eq_one]
      rw [dist_eq_norm_toC, hv, hv, h2, show c + ζ ^ (k : ℕ) * z - (c + ζ ^ ((k : ℕ) + 1) * z) =
        ζ ^ (k : ℕ) * ((1 - ζ) * z) by ring, norm_mul, norm_pow, h1, one_pow, one_mul]

/-- **The usual regular polygons meet the definition**: any centre, any size, any turn `θ`, both directions, and every
number `n ≥ 3` of corners. -/
theorem circle_isRegular {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a b θ : ℝ) {R σ : ℝ} (hR : 0 < R) (hσ : σ = 1 ∨ σ = -1) :
    IsRegularPolygon fun k : Fin n => (!₂[a + R * Real.cos (θ + σ * (2 * Real.pi * k / n)),
      b + R * Real.sin (θ + σ * (2 * Real.pi * k / n))] : E) := by
  have hrot : IsPrimitiveRoot (rot n σ) n := by
    have h := Complex.isPrimitiveRoot_exp n (by omega)
    rcases hσ with rfl | rfl
    · convert h using 1
      unfold rot
      congr 1
      push_cast
      ring
    · convert h.inv using 1
      unfold rot
      rw [← Complex.exp_neg]
      congr 1
      push_cast
      ring
  refine (isRegularPolygon_iff _).2 ⟨hn, ⟨a, b⟩, R * Complex.exp (θ * Complex.I), rot n σ,
    mul_ne_zero (Complex.ofReal_ne_zero.2 hR.ne') (Complex.exp_ne_zero _), hrot, fun k => ?_⟩
  have e : rot n σ ^ (k : ℕ) * (R * Complex.exp (θ * Complex.I)) =
      R * Complex.exp (((θ + σ * (2 * Real.pi * k / n) : ℝ) : ℂ) * Complex.I) := by
    unfold rot
    rw [← Complex.exp_natCast_mul, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e]
  apply Complex.ext
  · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rfl
  · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    rfl

/-- **Only squares have corners with fractions as coordinates.** -/
theorem eq_four_of_rational {n : ℕ} [NeZero n] {v : Fin n → E} (h : IsRegularPolygon v)
    (hq : ∀ k i, ∃ q : ℚ, v k i = q) : n = 4 := by
  obtain ⟨hn, c, z, ζ, hz, hζ, hv⟩ := (isRegularPolygon_iff v).1 h
  -- a common denominator `D`
  choose q hq using hq
  let D : ℕ := ∏ k, ∏ i, (q k i).den
  have hD : 0 < D := Finset.prod_pos fun k _ => Finset.prod_pos fun i _ => (q k i).den_pos
  have hint : ∀ k i, ∃ m : ℤ, (m : ℝ) = D * v k i := fun k i => by
    obtain ⟨d, hd⟩ : (q k i).den ∣ D := (Finset.dvd_prod_of_mem (fun i => (q k i).den) (Finset.mem_univ i)).trans
      (Finset.dvd_prod_of_mem (fun k => ∏ i, (q k i).den) (Finset.mem_univ k))
    refine ⟨d * (q k i).num, ?_⟩
    have h1 : ((q k i).num : ℝ) = q k i * (q k i).den := by exact_mod_cast (Rat.mul_den_eq_num (q k i)).symm
    rw [hq, hd]
    push_cast
    rw [h1]
    ring
  choose m hm using hint
  -- the corners in the usual order: the turn by `2π/n` is some power of `ζ`
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (Complex.isPrimitiveRoot_exp n (by omega)).pow_eq_one
  have hDR : (0 : ℝ) < D := Nat.cast_pos.2 hD
  refine scherrer_regular_lattice_polygon (v := fun k => (m ((i * k : ℕ) : Fin n) 0, m ((i * k : ℕ) : Fin n) 1))
    ⟨hn, (D * c.re, D * c.im), D * ‖z‖, mul_pos hDR (norm_pos_iff.2 hz), z.arg, 1, Or.inl rfl, fun k => ?_⟩
  have h1 : toC (v ((i * k : ℕ) : Fin n)) =
      c + (‖z‖ : ℂ) * Complex.exp (((z.arg + 1 * (2 * Real.pi * (k : ℕ) / n) : ℝ) : ℂ) * Complex.I) := by
    rw [hv, Fin.val_natCast, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_mul, hi, ← Complex.exp_natCast_mul]
    congr 1
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  constructor
  · have h2 := congrArg Complex.re h1
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h2
    change v _ 0 = _ at h2
    simp only [hm, h2]
    ring
  · have h2 := congrArg Complex.im h1
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h2
    change v _ 1 = _ at h2
    simp only [hm, h2]
    ring

end LeanBoard.Scherrer
