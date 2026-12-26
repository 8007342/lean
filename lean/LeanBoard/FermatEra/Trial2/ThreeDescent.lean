import LeanBoard.FermatEra.Trial2.Three

/-!
# Trial 2, target 3: the exponent 3 is complete once Euler's cube lemma is granted

`flt_three_of_euler : EulerCube → Trial.FLT 3`. The descent is Euler's: a primitive solution has exactly one even
member; put it on the right, `x³ + y³ = z³` with `x`, `y` odd (`Arranged`). `euler_descent_step` gives cubes
`v³ + t³ = u³` with `v`, `t` odd, prime to one another, and `u³·v³t³ = x + y` (or `9u³v³t³ = x + y`). The measure is
`|z³|`: `z³ = (x + y)(x² − xy + y²)` and the second factor is more than 1 (else `x = y = ±1`, `z³ = ±2`), so
`|u³| ≤ |x + y| < |z³|`. The library's `descent` ends it.
**The only step not proved is `EulerCube`** (see `Three.lean`).
-/

namespace LeanBoard.FermatEra.Trial2

open LeanBoard.FermatEra.Library

/-- A solution `x³ + y³ = z³` with `x`, `y` odd and prime to one another, `z ≠ 0`, measured by `|z³|`. -/
def Arranged (n : ℕ) : Prop := ∃ x y z : ℤ, IsCoprime x y ∧ (∃ m, x = 2 * m + 1) ∧ (∃ m, y = 2 * m + 1) ∧
  z ≠ 0 ∧ x ^ 3 + y ^ 3 = z ^ 3 ∧ Int.natAbs (z ^ 3) = n

theorem odd_of_cube_odd {v i : ℤ} (h : v ^ 3 = 2 * i + 1) : ∃ m, v = 2 * m + 1 := by
  rcases even_or_odd v with he | ho
  · exfalso
    obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero he
    exact not_even_odd (X := 4 * c ^ 3) (m := i) (by linear_combination h)
  · exact Trial.odd_witness ho

theorem ne_zero_of_odd {v m : ℤ} (h : v = 2 * m + 1) : v ≠ 0 := by omega

theorem nat_chain_eq {U W X N : ℕ} (h1 : U ≤ W) (h2 : X = W) (h3 : X < N) : U < N := by omega

theorem nat_chain_two {U W W' X N : ℕ} (h1 : U ≤ W) (h2 : W ≤ W') (h3 : X = W') (h4 : X < N) : U < N := by omega

theorem nat_pos_of_one_lt {s : ℕ} (h : 1 < s) : 0 < s := by omega

theorem int_lt_le {a b c : ℤ} (h1 : a < b) (h2 : b ≤ c) : a < c := by omega

theorem one_lt_of_three {P Q S : ℤ} (hP : 0 ≤ P) (hQ : 0 < Q) (h : S = P + 3 * Q) : 1 < S := by omega

theorem eight_ne_two {X e : ℤ} (he : e = 1 ∨ e = -1) (h : 8 * X = 2 * e) : False := by
  rcases he with rfl | rfl <;> omega

/-- No cube is `±2`. -/
theorem cube_ne_two {z e : ℤ} (he : e = 1 ∨ e = -1) (h : z ^ 3 = 2 * e) : False := by
  rcases even_or_odd z with h0 | h1
  · obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero h0
    exact eight_ne_two (X := c ^ 3) he (by linear_combination h)
  · obtain ⟨c, rfl⟩ := Trial.odd_witness h1
    rcases he with rfl | rfl
    · exact not_even_odd (X := 1) (m := 4 * c ^ 3 + 6 * c ^ 2 + 3 * c) (by linear_combination -h)
    · exact not_even_odd (X := -1) (m := 4 * c ^ 3 + 6 * c ^ 2 + 3 * c) (by linear_combination -h)

/-- The second factor `x² − xy + y²` of an arranged solution is more than 1. -/
theorem second_factor_gt_one {x y z m n : ℤ} (hxy : IsCoprime x y) (hx : x = 2 * m + 1) (hy : y = 2 * n + 1)
    (h : x ^ 3 + y ^ 3 = z ^ 3) : 1 < x ^ 2 - x * y + y ^ 2 := by
  have hS : x ^ 2 - x * y + y ^ 2 = (m + n + 1) ^ 2 + 3 * (m - n) ^ 2 := by rw [hx, hy]; ring
  by_cases hq : m - n = 0
  · exfalso
    have hxy' : x = y := by rw [hx, hy]; linear_combination 2 * hq
    rw [← hxy'] at hxy h
    rcases Int.isUnit_iff.mp (hxy.isUnit_of_dvd' ⟨1, by ring⟩ ⟨1, by ring⟩) with e | e
    · exact cube_ne_two (Or.inl rfl) (show z ^ 3 = 2 * 1 by rw [← h, e]; ring)
    · exact cube_ne_two (Or.inr rfl) (show z ^ 3 = 2 * (-1) by rw [← h, e]; ring)
  · exact one_lt_of_three (sq_nonneg _) (sq_pos_of_ne_zero hq) hS

/-- **Euler's descent**: an arranged solution gives a smaller one. -/
theorem arranged_step (hE : EulerCube) (N : ℕ) (hN : 0 < N) (hA : Arranged N) :
    ∃ M, 0 < M ∧ M < N ∧ Arranged M := by
  obtain ⟨x, y, z, hxy, ⟨m, hx⟩, ⟨n, hy⟩, hz, h, rfl⟩ := hA
  have hz3 : z ^ 3 = (x + y) * (x ^ 2 - x * y + y ^ 2) := by rw [← h]; ring
  have hs0 : x + y ≠ 0 := by
    intro e
    apply pow_ne_zero 3 hz
    rw [hz3, e]
    ring
  obtain ⟨u, v, t, h1, h2, hc, ⟨i, hi⟩, ⟨i', hi'⟩⟩ := euler_descent_step hE hxy hx hy h
  have hv0 : v ^ 3 ≠ 0 := ne_zero_of_odd hi
  have ht0 : t ^ 3 ≠ 0 := ne_zero_of_odd hi'
  have hu0 : u ^ 3 ≠ 0 := by
    intro e
    apply hs0
    rcases h2 with h2 | h2
    · rw [← h2, e]; ring
    · rw [← h2, e]; ring
  refine ⟨Int.natAbs (u ^ 3), Int.natAbs_pos.mpr hu0, ?_, v, t, u,
    (IsCoprime.pow_iff (Trial.nat_succ_pos 2) (Trial.nat_succ_pos 2)).mp hc,
    odd_of_cube_odd hi, odd_of_cube_odd hi', fun e => hu0 (by rw [e]; ring), h1, rfl⟩
  have hS1 := second_factor_gt_one hxy hx hy h
  have hs1 : 1 < Int.natAbs (x ^ 2 - x * y + y ^ 2) :=
    (Int.natAbs_lt_iff_sq_lt (a := 1) (b := x ^ 2 - x * y + y ^ 2)).mpr
      (by rw [show (1 : ℤ) ^ 2 = 1 by ring]; exact int_lt_le hS1 (Int.le_self_sq _))
  have hX0 : 0 < Int.natAbs (x + y) := Int.natAbs_pos.mpr hs0
  have hXN : Int.natAbs (x + y) < Int.natAbs (z ^ 3) := by
    rw [hz3, Int.natAbs_mul]
    refine lt_of_le_of_ne' (Nat.le_mul_of_pos_right _ (nat_pos_of_one_lt hs1)) ?_
    intro e
    have e1 : Int.natAbs (x + y) * Int.natAbs (x ^ 2 - x * y + y ^ 2) = Int.natAbs (x + y) * 1 := by
      rw [e]; ring
    have e2 := mul_left_cancel₀ hX0.ne' e1
    rw [e2] at hs1
    exact absurd hs1 (by decide)
  have hV : 0 < Int.natAbs (v ^ 3 * t ^ 3) := Int.natAbs_pos.mpr (mul_ne_zero hv0 ht0)
  have hUW : Int.natAbs (u ^ 3) ≤ Int.natAbs (u ^ 3 * (v ^ 3 * t ^ 3)) := by
    rw [Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ hV
  rcases h2 with h2 | h2
  · exact nat_chain_eq hUW (by rw [h2]) hXN
  · have e : Int.natAbs (x + y) = 9 * Int.natAbs (u ^ 3 * (v ^ 3 * t ^ 3)) := by
      rw [← h2, Int.natAbs_mul] <;> rfl
    have e' : Int.natAbs (x + y) = Int.natAbs (u ^ 3 * (v ^ 3 * t ^ 3)) * 9 := by rw [e]; ring
    exact nat_chain_two hUW (Nat.le_mul_of_pos_right _ (by decide)) e' hXN

theorem no_arranged (hE : EulerCube) : ∀ N, 0 < N → ¬ Arranged N :=
  descent Arranged (fun N hN hA => arranged_step hE N hN hA)

/-- **The exponent 3, given Euler's cube lemma**: no nonzero `x, y, z` with `x³ + y³ = z³`. -/
theorem flt_three_of_euler (hE : EulerCube) : Trial.FLT 3 := by
  apply Trial.flt_of_primitive (by decide)
  intro x y z hx hy hz hxy h
  have arr : ∀ a b c : ℤ, IsCoprime a b → a % 2 = 1 → b % 2 = 1 → c ≠ 0 → a ^ 3 + b ^ 3 + c ^ 3 = 0 → False := by
    intro a b c hab ha hb hc habc
    have hc' : -c ≠ 0 := fun e => hc (by linear_combination -e)
    exact no_arranged hE (Int.natAbs ((-c) ^ 3)) (Int.natAbs_pos.mpr (pow_ne_zero 3 hc'))
      ⟨a, b, -c, hab, Trial.odd_witness ha, Trial.odd_witness hb, hc', by linear_combination habc, rfl⟩
  have cxy : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr hxy
  have heq : x ^ 3 + y ^ 3 + (-z) ^ 3 = 0 := by linear_combination h
  have cyw : IsCoprime y (-z) := cop_third 2 cxy heq
  have heq2 : y ^ 3 + (-z) ^ 3 + x ^ 3 = 0 := by linear_combination heq
  have heq3 : (-z) ^ 3 + x ^ 3 + y ^ 3 = 0 := by linear_combination heq
  have cwx : IsCoprime (-z) x := cop_third 2 cyw heq2
  have hw : -z ≠ 0 := fun e => hz (by linear_combination -e)
  rcases even_or_odd x with ex | ox
  · rcases even_or_odd y with ey | oy
    · exact Trial.not_both_even cxy ex ey
    · rcases even_or_odd (-z) with ew | ow
      · exact Trial.not_both_even cwx ew ex
      · exact arr y (-z) x cyw oy ow hx heq2
  · rcases even_or_odd y with ey | oy
    · rcases even_or_odd (-z) with ew | ow
      · exact Trial.not_both_even cyw ey ew
      · exact arr (-z) x y cwx ow ox hy heq3
    · rcases even_or_odd (-z) with ew | ow
      · exact arr x y (-z) cxy ox oy hw heq
      · obtain ⟨a, ha⟩ := Trial.odd_witness ox
        obtain ⟨b, hb⟩ := Trial.odd_witness oy
        obtain ⟨c, hc⟩ := Trial.odd_witness ow
        rw [ha, hb, hc] at heq
        exact not_even_odd (X := 0)
          (m := 4 * a ^ 3 + 6 * a ^ 2 + 3 * a + (4 * b ^ 3 + 6 * b ^ 2 + 3 * b) + (4 * c ^ 3 + 6 * c ^ 2 + 3 * c) + 1)
          (by linear_combination -heq)

end LeanBoard.FermatEra.Trial2
