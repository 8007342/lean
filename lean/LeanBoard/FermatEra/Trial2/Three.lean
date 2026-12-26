import LeanBoard.FermatEra.Trial2.Germain

/-!
# Trial 2, target 3: the exponent 3, Euler's route, and the one step it lacks

Euler (Algebra, 1770, II §243): for `x³ + y³ = z³` with `x`, `y` odd and prime to one another, put `x = p + q`,
`y = p − q`; then `x³ + y³ = 2p(p² + 3q²)`. If `3 ∤ p` the two factors are prime to one another, so `p² + 3q²` is a
cube, and **Euler's cube lemma** (`EulerCube`) gives `p = a³ − 9ab² = a(a − 3b)(a + 3b)`, `q = 3a²b − 3b³`; then
`2a`, `a − 3b`, `a + 3b` are cubes `u³, v³, t³` with `v³ + t³ = u³`. If `3 ∣ p`, `p = 3r`, the same with
`q² + 3r²` gives `2b`, `a − b`, `a + b` cubes.

**The missing step is `EulerCube` itself**: Euler took it from `p + q√−3 = (a + b√−3)³`, computing as if factorisation
in `a + b√−3` were unique (missing √−3, the known trap); the gap can be closed by the theory of the form `x² + 3y²`
(which primes it represents, and how representations multiply), which is not in the library. It is stated here as a
hypothesis, and everything from it to a new solution is proved: `euler_descent_step`. What is not done: that the new
solution is smaller (`|uvt|³ ≤ |x + y| < |z|³`), and the arrangement making `x`, `y` odd (one of `x, y, z` is even).
-/

namespace LeanBoard.FermatEra.Trial2

open LeanBoard.FermatEra.Library

/-- **Euler's cube lemma** (Euler 1770; used, not proved, here): if `p² + 3q²` is a cube, with `p`, `q` prime to one
another and of opposite parity, then `p = a³ − 9ab²`, `q = 3a²b − 3b³` for some `a`, `b`. -/
def EulerCube : Prop := ∀ p q s : ℤ, Int.gcd p q = 1 → (∃ m, p + q = 2 * m + 1) → p ^ 2 + 3 * q ^ 2 = s ^ 3 →
  ∃ a b, p = a ^ 3 - 9 * a * b ^ 2 ∧ q = 3 * a ^ 2 * b - 3 * b ^ 3

theorem odd_three : Odd 3 := (show ∃ m : ℕ, 3 = 2 * m + 1 from ⟨1, rfl⟩)

theorem not_even_odd {X m : ℤ} (h : 2 * X = 2 * m + 1) : False := by omega

theorem cop_two_of_odd {a j : ℤ} (h : a = 2 * j + 1) : IsCoprime a 2 := ⟨1, -j, by rw [h]; ring⟩

/-- `(p + q)³ + (p − q)³ = 2p(p² + 3q²)`. -/
theorem euler_factor (p q : ℤ) : (p + q) ^ 3 + (p - q) ^ 3 = 2 * p * (p ^ 2 + 3 * q ^ 2) := by ring

/-- What Euler's lemma gives, with the side facts: `a`, `b` prime to one another and of opposite parity. -/
theorem euler_params (hE : EulerCube) {p q s : ℤ} (hpq : IsCoprime p q) {m : ℤ} (hm : p + q = 2 * m + 1)
    (hs : p ^ 2 + 3 * q ^ 2 = s ^ 3) :
    ∃ a b, p = a ^ 3 - 9 * a * b ^ 2 ∧ q = 3 * a ^ 2 * b - 3 * b ^ 3 ∧ IsCoprime a b ∧ ∃ j, a + b = 2 * j + 1 := by
  obtain ⟨a, b, hpa, hqb⟩ := hE p q s (Int.isCoprime_iff_gcd_eq_one.mp hpq) ⟨m, hm⟩ hs
  refine ⟨a, b, hpa, hqb, ?_, ?_⟩
  · obtain ⟨u0, v0, huv⟩ := hpq
    rw [hpa, hqb] at huv
    exact ⟨u0 * a ^ 2 - 9 * u0 * b ^ 2 + 3 * v0 * a * b, -3 * v0 * b ^ 2, by linear_combination huv⟩
  · rcases even_or_odd (a + b) with he | ho
    · exfalso
      obtain ⟨j, hj⟩ := Int.dvd_of_emod_eq_zero he
      rw [hpa, hqb] at hm
      exact not_even_odd (X := j * (a ^ 2 + b ^ 2) + (a ^ 2 * b - 5 * a * b ^ 2 - 2 * b ^ 3)) (m := m)
        (by linear_combination hm - (a ^ 2 + b ^ 2) * hj)
    · exact Trial.odd_witness ho

/-- Three numbers `c, d, e` with `c·(d·e)` a cube, `c` prime to `d·e` and `d` prime to `e`, are cubes. -/
theorem three_cubes {c d e U : ℤ} (hc : IsCoprime c (d * e)) (hd : IsCoprime d e) (h : c * (d * e) = U ^ 3) :
    (∃ u, c = u ^ 3) ∧ (∃ v, d = v ^ 3) ∧ ∃ t, e = t ^ 3 := by
  obtain ⟨Y, hY⟩ := coprime_mul_eq_pow_odd (Int.isCoprime_iff_gcd_eq_one.mp hc.symm) odd_three
    (show d * e * c = U ^ 3 by linear_combination h)
  exact ⟨coprime_mul_eq_pow_odd (Int.isCoprime_iff_gcd_eq_one.mp hc) odd_three h,
    coprime_mul_eq_pow_odd (Int.isCoprime_iff_gcd_eq_one.mp hd) odd_three hY,
    coprime_mul_eq_pow_odd (Int.isCoprime_iff_gcd_eq_one.mp hd.symm) odd_three
      (show e * d = Y ^ 3 by linear_combination hY)⟩

/-- `2c`, `c − d`, `c + d` are prime to one another when `c`, `d` are and `c + d` is odd. -/
theorem cop_sum_diff {c d j : ℤ} (hcd : IsCoprime c d) (hj : c + d = 2 * j + 1) :
    IsCoprime (2 * c) ((c - d) * (c + d)) ∧ IsCoprime (c - d) (c + d) := by
  have c2m : IsCoprime (c - d) 2 := cop_two_of_odd (j := j - d) (by linear_combination hj)
  have c2p : IsCoprime (c + d) 2 := cop_two_of_odd (j := j) hj
  have cma : IsCoprime (c - d) c := by
    have h0 := hcd.neg_right.add_mul_left_right 1
    rw [show -d + c * 1 = c - d by ring] at h0
    exact h0.symm
  have cpa : IsCoprime (c + d) c := by
    have h0 := hcd.add_mul_left_right 1
    rw [show d + c * 1 = c + d by ring] at h0
    exact h0.symm
  have cm2a : IsCoprime (c - d) (2 * c) := c2m.mul_right cma
  have cp2a : IsCoprime (c + d) (2 * c) := c2p.mul_right cpa
  refine ⟨cm2a.symm.mul_right cp2a.symm, ?_⟩
  have h0 := cm2a.add_mul_left_right (-1)
  rw [show 2 * c + (c - d) * -1 = c + d by ring] at h0
  exact h0

/-- Euler's branch `3 ∤ p`: from `2p(p² + 3q²) = w³`, cubes `u³ = 2a`, `v³ = a − 3b`, `t³ = a + 3b`. -/
theorem euler_branch (hE : EulerCube) {p q w : ℤ} (hpq : IsCoprime p q) {m : ℤ} (hm : p + q = 2 * m + 1)
    (h3 : ¬ (3 : ℤ) ∣ p) (h : 2 * p * (p ^ 2 + 3 * q ^ 2) = w ^ 3) :
    ∃ u v t : ℤ, v ^ 3 + t ^ 3 = u ^ 3 ∧ u ^ 3 * (v ^ 3 * t ^ 3) = 2 * p ∧ IsCoprime (v ^ 3) (t ^ 3) ∧
      (∃ i, v ^ 3 = 2 * i + 1) ∧ ∃ i, t ^ 3 = 2 * i + 1 := by
  have c2S : IsCoprime 2 (p ^ 2 + 3 * q ^ 2) :=
    ⟨-(2 * m ^ 2 + 2 * m + q ^ 2 - p * q), 1, by linear_combination (p + q + 2 * m + 1) * hm⟩
  have cpS : IsCoprime p (p ^ 2 + 3 * q ^ 2) := by
    have h0 := ((cop_three p h3).mul_right (hpq.pow_right (n := 2))).add_mul_left_right p
    rw [show 3 * q ^ 2 + p * p = p ^ 2 + 3 * q ^ 2 by ring] at h0
    exact h0
  have c2pS : IsCoprime (2 * p) (p ^ 2 + 3 * q ^ 2) := c2S.mul_left cpS
  obtain ⟨s, hs⟩ := coprime_mul_eq_pow_odd (Int.isCoprime_iff_gcd_eq_one.mp c2pS.symm) odd_three
    (show (p ^ 2 + 3 * q ^ 2) * (2 * p) = w ^ 3 by linear_combination h)
  obtain ⟨U, hU⟩ := coprime_mul_eq_pow_odd (Int.isCoprime_iff_gcd_eq_one.mp c2pS) odd_three h
  obtain ⟨a, b, hpa, -, cab, j, hj⟩ := euler_params hE hpq hm hs
  have h3a : ¬ (3 : ℤ) ∣ a := by
    rintro ⟨c, rfl⟩
    exact h3 ⟨9 * c ^ 3 - 9 * c * b ^ 2, by rw [hpa]; ring⟩
  have c3b : IsCoprime a (3 * b) := (cop_three a h3a).mul_right cab
  obtain ⟨c1, c2⟩ := cop_sum_diff c3b (j := j + b) (by linear_combination hj)
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨t, ht⟩⟩ := three_cubes c1 c2
    (show 2 * a * ((a - 3 * b) * (a + 3 * b)) = U ^ 3 by linear_combination hU - 2 * hpa)
  refine ⟨u, v, t, by rw [← hu, ← hv, ← ht]; ring, by rw [← hu, ← hv, ← ht, hpa]; ring, by rw [← hv, ← ht]; exact c2,
    ⟨j - 2 * b, by rw [← hv]; linear_combination hj⟩, ⟨j + b, by rw [← ht]; linear_combination hj⟩⟩

/-- Euler's branch `3 ∣ p`, `p = 3r`: from `2·3r((3r)² + 3q²) = w³`, cubes `u³ = 2b`, `v³ = a − b`, `t³ = a + b`
with `q = a³ − 9ab²`, `r = 3a²b − 3b³`. -/
theorem euler_branch_three (hE : EulerCube) {r q w : ℤ} (hrq : IsCoprime q r) {m : ℤ} (hm : q + r = 2 * m + 1)
    (h3 : ¬ (3 : ℤ) ∣ q) (h : 2 * (3 * r) * ((3 * r) ^ 2 + 3 * q ^ 2) = w ^ 3) :
    ∃ u v t : ℤ, v ^ 3 + t ^ 3 = u ^ 3 ∧ 3 * (u ^ 3 * (v ^ 3 * t ^ 3)) = 2 * r ∧ IsCoprime (v ^ 3) (t ^ 3) ∧
      (∃ i, v ^ 3 = 2 * i + 1) ∧ ∃ i, t ^ 3 = 2 * i + 1 := by
  have c2S : IsCoprime 2 (q ^ 2 + 3 * r ^ 2) :=
    ⟨-(2 * m ^ 2 + 2 * m + r ^ 2 - q * r), 1, by linear_combination (q + r + 2 * m + 1) * hm⟩
  have c3S : IsCoprime 3 (q ^ 2 + 3 * r ^ 2) := ((cop_three q h3).symm.pow_right (n := 2)).add_mul_left_right (r ^ 2)
  have crS : IsCoprime r (q ^ 2 + 3 * r ^ 2) := by
    have h0 := (hrq.symm.pow_right (n := 2)).add_mul_left_right (3 * r)
    rw [show q ^ 2 + r * (3 * r) = q ^ 2 + 3 * r ^ 2 by ring] at h0
    exact h0
  have cS : IsCoprime (2 * (3 * (3 * r))) (q ^ 2 + 3 * r ^ 2) := c2S.mul_left (c3S.mul_left (c3S.mul_left crS))
  have h' : 2 * (3 * (3 * r)) * (q ^ 2 + 3 * r ^ 2) = w ^ 3 := by linear_combination h
  obtain ⟨s, hs⟩ := coprime_mul_eq_pow_odd (Int.isCoprime_iff_gcd_eq_one.mp cS.symm) odd_three
    (show (q ^ 2 + 3 * r ^ 2) * (2 * (3 * (3 * r))) = w ^ 3 by linear_combination h')
  obtain ⟨W, hW⟩ := coprime_mul_eq_pow_odd (Int.isCoprime_iff_gcd_eq_one.mp cS) odd_three h'
  obtain ⟨a, b, hqa, hrb, cab, j, hj⟩ := euler_params hE hrq hm hs
  -- 3 measures W: else W³ would be prime to 3
  have h3W : (3 : ℤ) ∣ W := by
    by_contra hn
    exact cop_contra (q := 3) (by rintro ⟨c, hc⟩; omega) ((cop_three W hn).pow_left (m := 3))
      ⟨6 * r, by linear_combination -hW⟩ ⟨1, by ring⟩
  obtain ⟨W', rfl⟩ := h3W
  have hX : 2 * b * ((a - b) * (a + b)) = W' ^ 3 := by
    have e : (27 : ℤ) * (2 * b * ((a - b) * (a + b))) = 27 * W' ^ 3 := by linear_combination hW - 18 * hrb
    exact mul_left_cancel₀ (show (27 : ℤ) ≠ 0 by omega) e
  obtain ⟨c1, c2⟩ := cop_sum_diff cab.symm (j := j) (by linear_combination hj)
  have c1' : IsCoprime (2 * b) ((a - b) * (a + b)) := by
    rw [show (a - b) * (a + b) = (b - a) * (b + a) * -1 by ring]
    exact c1.mul_right (⟨0, -1, by ring⟩ : IsCoprime (2 * b) (-1))
  have c2' : IsCoprime (a - b) (a + b) := by
    have h0 := c2.neg_left
    rw [show -(b - a) = a - b by ring, show b + a = a + b by ring] at h0
    exact h0
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨t, ht⟩⟩ := three_cubes c1' c2' hX
  have e : (-t) ^ 3 = -(t ^ 3) := by ring
  refine ⟨-u, v, -t, by rw [e, ← hv, ← ht]; linear_combination -hu, ?_, ?_,
    ⟨j - b, by rw [← hv]; linear_combination hj⟩,
    ⟨-j - 1, by rw [e, ← ht]; linear_combination -hj⟩⟩
  · have e2 : (-u) ^ 3 = -(u ^ 3) := by ring
    rw [e, e2, ← hu, ← hv, ← ht, hrb]
    ring
  · rw [e, ← hv, ← ht]
    exact c2'.neg_right

/-- **Euler's descent step, from his lemma**: a solution `x³ + y³ = z³` with `x`, `y` odd and prime to one another
gives cubes `v³ + t³ = u³` with `u³v³t³ = x + y` (when `3 ∤ x + y`) or `9u³v³t³ = x + y` (when `3 ∣ x + y`). -/
theorem euler_descent_step (hE : EulerCube) {x y z : ℤ} (hxy : IsCoprime x y) {m n : ℤ}
    (hx : x = 2 * m + 1) (hy : y = 2 * n + 1) (h : x ^ 3 + y ^ 3 = z ^ 3) :
    ∃ u v t : ℤ, v ^ 3 + t ^ 3 = u ^ 3 ∧
      (u ^ 3 * (v ^ 3 * t ^ 3) = x + y ∨ 9 * (u ^ 3 * (v ^ 3 * t ^ 3)) = x + y) ∧ IsCoprime (v ^ 3) (t ^ 3) ∧
      (∃ i, v ^ 3 = 2 * i + 1) ∧ ∃ i, t ^ 3 = 2 * i + 1 := by
  have hpq : IsCoprime (m + n + 1) (m - n) := by
    obtain ⟨u0, v0, huv⟩ := hxy
    rw [hx, hy] at huv
    exact ⟨u0 + v0, u0 - v0, by linear_combination huv⟩
  have hfac : 2 * (m + n + 1) * ((m + n + 1) ^ 2 + 3 * (m - n) ^ 2) = z ^ 3 := by
    rw [← h, hx, hy]; ring
  by_cases h3 : (3 : ℤ) ∣ m + n + 1
  · obtain ⟨r, hr⟩ := h3
    have hq3 : ¬ (3 : ℤ) ∣ m - n := fun hq => cop_contra (q := 3) (by rintro ⟨c, hc⟩; omega) hpq ⟨r, hr⟩ hq
    have hrq : IsCoprime (m - n) r := by
      have h0 := hpq.symm
      rw [hr] at h0
      exact h0.of_mul_right_right
    obtain ⟨u, v, t, h1, h2, h4⟩ := euler_branch_three hE hrq (m := m - r) (by linear_combination -hr) hq3
      (show 2 * (3 * r) * ((3 * r) ^ 2 + 3 * (m - n) ^ 2) = z ^ 3 by rw [← hr]; exact hfac)
    exact ⟨u, v, t, h1, Or.inr (by rw [hx, hy]; linear_combination 3 * h2 - 2 * hr), h4⟩
  · obtain ⟨u, v, t, h1, h2, h4⟩ := euler_branch hE hpq (m := m) (by ring) h3 hfac
    exact ⟨u, v, t, h1, Or.inl (by rw [h2, hx, hy]; ring), h4⟩

end LeanBoard.FermatEra.Trial2
