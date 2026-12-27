import LeanBoard.Defs.RegularPolygon
import LeanBoard.Scherrer.Regular

/-!
# Classification tests: what `IsRegularPolygon` lets in and keeps out

Companion to `LeanBoard/Scherrer/Attack.lean`:
* `exact_classification`: every `IsRegularPolygon v` consists of `n` steps of `exp (2 π i m / n)`
  around some centre with `0 < m < n` and `Nat.Coprime m n` — ordinary regular `n`-gons
  (`m = 1` or `n - 1`) and single-cycle regular stars, and nothing else.
* `pos_radius_and_side`: positive radius and positive side length are forced by injectivity
  and `3 ≤ n`, even though `IsRegularPolygon` does not state `0 < r` or `0 < s`.
* `star_seven_two_ok`: the seven-pointed star `{7/2}` is admitted.
* `double_triangle_out`: wrapping twice around an equilateral triangle in `Fin 6` is rejected.
* `hexagram_out`: the disconnected two-triangle compound `{6/2}` (step `2π/3`) is rejected.
-/

open LatticePolygons

namespace LeanBoard.Scherrer.Classification

/-- **Exact classification**: every `IsRegularPolygon v` is `c + exp (2 π i m / n) ^ k · z`
for some `0 < m < n` coprime to `n` and some `z ≠ 0`. -/
theorem exact_classification {n : ℕ} [NeZero n] {v : Fin n → E}
    (hv : IsRegularPolygon v) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ Nat.Coprime m n ∧
      ∃ c z : ℂ, z ≠ 0 ∧ ∀ k : Fin n,
        toC (v k) =
          c + Complex.exp (2 * Real.pi * Complex.I * m / n) ^ (k : ℕ) * z := by
  obtain ⟨hn, c, z, ζ, hz, hζ, hv⟩ := (isRegularPolygon_iff v).1 hv
  have hω := Complex.isPrimitiveRoot_exp n (by omega)
  obtain ⟨m, hm, rfl⟩ := hω.eq_pow_of_pow_eq_one hζ.pow_eq_one
  have hcop : Nat.Coprime m n := (hω.pow_iff_coprime (by omega) m).1 hζ
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    rw [Nat.coprime_zero_left] at hcop
    omega
  refine ⟨m, hm0, hm, hcop, c, z, hz, fun k => ?_⟩
  rw [hv k]
  congr 2
  rw [← Complex.exp_natCast_mul]
  congr 1
  ring

/-- Positive radius and positive side length follow automatically from `IsRegularPolygon`. -/
theorem pos_radius_and_side {n : ℕ} [NeZero n] {v : Fin n → E}
    (hv : IsRegularPolygon v) :
    (∃ c, ∃ r : ℝ, 0 < r ∧ ∀ k, dist (v k) c = r) ∧
    (∃ s : ℝ, 0 < s ∧ ∀ k, dist (v k) (v (k + 1)) = s) := by
  obtain ⟨hn, hinj, ⟨c, r, hc⟩, s, hs⟩ := hv
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hne : v ⟨0, by omega⟩ ≠ v ⟨1, by omega⟩ := fun h => h01 (hinj _ _ h)
  have hr_pos : 0 < r := by
    by_contra h
    have hr0 : r = 0 := le_antisymm (not_lt.1 h) (hc 0 ▸ dist_nonneg)
    apply hne
    rw [dist_eq_zero.1 ((hc _).trans hr0), dist_eq_zero.1 ((hc _).trans hr0)]
  have hs_pos : 0 < s := by
    have hstep := hs ⟨0, by omega⟩
    have hadd : (⟨0, by omega⟩ : Fin n) + 1 = ⟨1, by omega⟩ := by
      ext
      simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
    rw [hadd] at hstep
    exact hstep ▸ dist_pos.2 hne
  exact ⟨⟨c, r, hr_pos, hc⟩, ⟨s, hs_pos, hs⟩⟩

/-- The seven-pointed star `{7/2}` is admitted (since `gcd(2, 7) = 1`). -/
theorem star_seven_two_ok : IsRegularPolygon fun k : Fin 7 =>
    (!₂[Real.cos (2 * (2 * Real.pi * k / 7)),
        Real.sin (2 * (2 * Real.pi * k / 7))] : E) := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (7 : ℕ)) ^ 2) 7 :=
    (Complex.isPrimitiveRoot_exp 7 (by norm_num)).pow_of_coprime 2 (by norm_num)
  refine (isRegularPolygon_iff _).2 ⟨by norm_num, 0, 1, _, one_ne_zero, hζ, fun k => ?_⟩
  have e : (Complex.exp (2 * Real.pi * Complex.I / (7 : ℕ)) ^ 2) ^ (k : ℕ) =
      Complex.exp (((2 * (2 * Real.pi * k / 7) : ℝ) : ℂ) * Complex.I) := by
    rw [← pow_mul, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [e, zero_add, mul_one]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]; rfl
  · rw [Complex.exp_ofReal_mul_I_im]; rfl

/-- Wrapping twice around an equilateral triangle in `Fin 6` is rejected by injectivity. -/
theorem double_triangle_out : ¬ IsRegularPolygon
    (![!₂[1, 0], !₂[-1 / 2, Real.sqrt 3 / 2], !₂[-1 / 2, -Real.sqrt 3 / 2],
       !₂[1, 0], !₂[-1 / 2, Real.sqrt 3 / 2], !₂[-1 / 2, -Real.sqrt 3 / 2]] : Fin 6 → E) :=
  fun h => absurd (h.2.1 0 3 rfl) (by decide)

/-- The disconnected hexagram `{6/2}` (step `2π/3` twice around the circle) is rejected. -/
theorem hexagram_out : ¬ IsRegularPolygon fun k : Fin 6 =>
    (!₂[Real.cos (2 * (2 * Real.pi * k / 6)),
        Real.sin (2 * (2 * Real.pi * k / 6))] : E) := by
  intro h
  have h03 : (!₂[Real.cos (2 * (2 * Real.pi * (0 : Fin 6) / 6)),
                  Real.sin (2 * (2 * Real.pi * (0 : Fin 6) / 6))] : E) =
             (!₂[Real.cos (2 * (2 * Real.pi * (3 : Fin 6) / 6)),
                  Real.sin (2 * (2 * Real.pi * (3 : Fin 6) / 6))] : E) := by
    ext i
    fin_cases i <;> simp [show (2 * (2 * Real.pi * 3 / 6) : ℝ) = 2 * Real.pi by ring]
  exact absurd (h.2.1 0 3 h03) (by decide)

end LeanBoard.Scherrer.Classification
