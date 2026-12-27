import Mathlib

/-!
# Points with whole-number distances: a bound, and the line

Take three points `A`, `B`, `C` that are not on one line. Let `r` be the distance of a point `P` from `A`, and let
`r - k` and `r - m` be its distances from `B` and `C`.

* `quadratic`: for fixed `k` and `m`, the number `r` solves an equation `a r² + b r + c = 0` in which `a`, `b`, `c` are
  not all 0. The reason: subtract the equations of two circles. This gives `P` as `r u + v`, and then `|r u + v|² = r²`.
  If this equation were `0 = 0`, then `|u| = 1` and `v = 0`, so `B = k u` and `C = m u` (seen from `A`), and the three
  points would be on one line.
* `card_fibre_le`: so at most two points belong to one pair `(k, m)`.
* `few_points`: if `k` and `m` are whole numbers, there are at most `2a + 1` and `2b + 1` of them, where `a` and `b` are
  at least the distances from `A` to `B` and to `C`. So there are at most `2 (2a + 1) (2b + 1)` such points `P`.
* `on_a_line`: so infinitely many points with whole-number distances are on one line (Anning and Erdős, 1945).
-/

open Finset Polynomial

namespace LeanBoard.Anning

/-- The plane. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- Twice the signed area of the triangle `A B P`. It is 0 exactly if the three points are on one line. -/
def cross (A B P : E) : ℝ := (B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)

lemma dist_sq (P Q : E) : dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs,
    sq_abs]

/-- If the area is 0 and `A ≠ B`, then `P` is on the line through `A` and `B`. -/
lemma on_line {A B P : E} (hAB : A ≠ B) (h : cross A B P = 0) : ∃ t : ℝ, P = A + t • (B - A) := by
  have hd : 0 < (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
    rw [← dist_sq]
    exact pow_pos (dist_pos.2 hAB.symm) 2
  unfold cross at h
  refine ⟨((P 0 - A 0) * (B 0 - A 0) + (P 1 - A 1) * (B 1 - A 1)) / ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2), ?_⟩
  ext i
  fin_cases i <;> simp <;> field_simp
  · linear_combination -(B 1 - A 1) * h
  · linear_combination (B 0 - A 0) * h

lemma collinear_of_cross {A B C : E} (h : cross A B C = 0) : Collinear ℝ {A, B, C} := by
  by_cases hAB : A = B
  · subst hAB
    simpa using collinear_pair ℝ A C
  · obtain ⟨t, ht⟩ := on_line hAB h
    refine (collinear_iff_of_mem (p₀ := A) (by simp)).2 ⟨B - A, fun p hp => ?_⟩
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨t, by rw [ht, vadd_eq_add, add_comm]⟩

/-- **The equation for `r`**, with `A` at the origin: its three numbers are not all 0. -/
lemma quadratic {b₀ b₁ c₀ c₁ : ℝ} (k m : ℝ) (hD : b₀ * c₁ - b₁ * c₀ ≠ 0) : ∃ a b c : ℝ, ¬ (a = 0 ∧ b = 0 ∧ c = 0) ∧
    ∀ x y r : ℝ, r ^ 2 = x ^ 2 + y ^ 2 → (r - k) ^ 2 = (x - b₀) ^ 2 + (y - b₁) ^ 2 →
      (r - m) ^ 2 = (x - c₀) ^ 2 + (y - c₁) ^ 2 → a * r ^ 2 + b * r + c = 0 := by
  set D := b₀ * c₁ - b₁ * c₀ with hDdef
  -- `2 P · B = 2 k r + 2 β` and `2 P · C = 2 m r + 2 γ`
  set β := (b₀ ^ 2 + b₁ ^ 2 - k ^ 2) / 2 with hβ
  set γ := (c₀ ^ 2 + c₁ ^ 2 - m ^ 2) / 2 with hγ
  refine ⟨(k * c₁ - m * b₁) ^ 2 + (b₀ * m - c₀ * k) ^ 2 - D ^ 2,
    2 * ((k * c₁ - m * b₁) * (β * c₁ - γ * b₁) + (b₀ * m - c₀ * k) * (b₀ * γ - c₀ * β)),
    (β * c₁ - γ * b₁) ^ 2 + (b₀ * γ - c₀ * β) ^ 2, ?_, fun x y r h h1 h2 => ?_⟩
  · rintro ⟨ha, -, hc⟩
    have e1 : β * c₁ - γ * b₁ = 0 := by nlinarith [sq_nonneg (β * c₁ - γ * b₁), sq_nonneg (b₀ * γ - c₀ * β)]
    have e2 : b₀ * γ - c₀ * β = 0 := by nlinarith [sq_nonneg (β * c₁ - γ * b₁), sq_nonneg (b₀ * γ - c₀ * β)]
    have hβ0 : β = 0 := (mul_eq_zero.1 (by linear_combination b₀ * e1 + b₁ * e2 : D * β = 0)).resolve_left hD
    have hγ0 : γ = 0 := (mul_eq_zero.1 (by linear_combination c₀ * e1 + c₁ * e2 : D * γ = 0)).resolve_left hD
    have hk : k ^ 2 = b₀ ^ 2 + b₁ ^ 2 := by linarith
    have hm : m ^ 2 = c₀ ^ 2 + c₁ ^ 2 := by linarith
    -- now `|B|² = k²`, `|C|² = m²`, and `a = 0` says `B · C = k m`: equality in the inequality of Cauchy and Schwarz
    have h1 : (k * m - (b₀ * c₀ + b₁ * c₁)) ^ 2 = 0 := by
      linear_combination ha + (m ^ 2 - (c₀ ^ 2 + c₁ ^ 2)) * hk
    have h2 : k * m = b₀ * c₀ + b₁ * c₁ := by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h1]
    refine hD (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    linear_combination (k * m + (b₀ * c₀ + b₁ * c₁)) * h2 - m ^ 2 * hk - (b₀ ^ 2 + b₁ ^ 2) * hm
  · have f1 : x * b₀ + y * b₁ = k * r + β := by rw [hβ]; linarith
    have f2 : x * c₀ + y * c₁ = m * r + γ := by rw [hγ]; linarith
    have hx : D * x = (k * c₁ - m * b₁) * r + (β * c₁ - γ * b₁) := by linear_combination c₁ * f1 - b₁ * f2
    have hy : D * y = (b₀ * m - c₀ * k) * r + (b₀ * γ - c₀ * β) := by linear_combination b₀ * f2 - c₀ * f1
    linear_combination -(D ^ 2) * h - (D * x + ((k * c₁ - m * b₁) * r + (β * c₁ - γ * b₁))) * hx -
      (D * y + ((b₀ * m - c₀ * k) * r + (b₀ * γ - c₀ * β))) * hy

/-- For `A`, `B`, `C` not on one line, at most two points `P` have given differences `k` and `m` of distances. -/
lemma card_fibre_le {A B C : E} (hD : cross A B C ≠ 0) (k m : ℝ) (s : Finset E)
    (hs : ∀ P ∈ s, dist P A - dist P B = k ∧ dist P A - dist P C = m) : s.card ≤ 2 := by
  classical
  obtain ⟨a, b, c, h0, h⟩ := quadratic k m hD
  set q : ℝ[X] := Polynomial.C a * X ^ 2 + Polynomial.C b * X + Polynomial.C c with hq
  have hq0 : q ≠ 0 := fun hz => h0 ⟨by simpa [hq] using congrArg (fun f => f.coeff 2) hz,
    by simpa [hq] using congrArg (fun f => f.coeff 1) hz, by simpa [hq] using congrArg (fun f => f.coeff 0) hz⟩
  have sq1 : ∀ P ∈ s, (dist P A - k) ^ 2 = (P 0 - A 0 - (B 0 - A 0)) ^ 2 + (P 1 - A 1 - (B 1 - A 1)) ^ 2 := by
    intro P hP
    rw [show dist P A - k = dist P B by linarith [(hs P hP).1], dist_sq]
    ring
  have sq2 : ∀ P ∈ s, (dist P A - m) ^ 2 = (P 0 - A 0 - (C 0 - A 0)) ^ 2 + (P 1 - A 1 - (C 1 - A 1)) ^ 2 := by
    intro P hP
    rw [show dist P A - m = dist P C by linarith [(hs P hP).2], dist_sq]
    ring
  calc s.card ≤ q.roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (dist · A) (fun P hP => ?_) fun P hP Q hQ hPQ => ?_
        · have := h (P 0 - A 0) (P 1 - A 1) (dist P A) (dist_sq P A) (sq1 P hP) (sq2 P hP)
          refine Multiset.mem_toFinset.2 ((mem_roots hq0).2 ?_)
          simpa [hq] using this
        · -- the distance from `A` decides the point
          have hr : dist P A = dist Q A := hPQ
          have p0 := dist_sq P A
          have q0 := dist_sq Q A
          have p1 := sq1 P hP
          have q1 := sq1 Q hQ
          have p2 := sq2 P hP
          have q2 := sq2 Q hQ
          rw [hr] at p0 p1 p2
          have g1 : (P 0 - Q 0) * (B 0 - A 0) + (P 1 - Q 1) * (B 1 - A 1) = 0 := by linarith
          have g2 : (P 0 - Q 0) * (C 0 - A 0) + (P 1 - Q 1) * (C 1 - A 1) = 0 := by linarith
          have e0 : cross A B C * (P 0 - Q 0) = 0 := by
            unfold cross
            linear_combination (C 1 - A 1) * g1 - (B 1 - A 1) * g2
          have e1 : cross A B C * (P 1 - Q 1) = 0 := by
            unfold cross
            linear_combination (B 0 - A 0) * g2 - (C 0 - A 0) * g1
          ext i
          fin_cases i
          · exact sub_eq_zero.1 ((mul_eq_zero.1 e0).resolve_left hD)
          · exact sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left hD)
    _ ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := card_roots' q
    _ ≤ 2 := natDegree_quadratic_le

/-- **Only a few points.** Let `A`, `B`, `C` be three points that are not on one line, with `B` at most `a` and `C` at
most `b` away from `A`. Then at most `2 (2a + 1) (2b + 1)` points `P` of the plane have distances from `A`, `B`, `C`
that differ by whole numbers. The distances themselves need not be whole,
and nothing is asked about two such points `P`. -/
theorem few_points {A B C : E} (hABC : ¬ Collinear ℝ {A, B, C}) {a b : ℕ} (ha : dist A B ≤ a) (hb : dist A C ≤ b) :
    {P : E | (∃ k : ℤ, dist P A - dist P B = k) ∧ ∃ m : ℤ, dist P A - dist P C = m}.encard ≤
      (2 * (2 * a + 1) * (2 * b + 1) : ℕ) := by
  classical
  have hD : cross A B C ≠ 0 := fun h => hABC (collinear_of_cross h)
  set S := {P : E | (∃ k : ℤ, dist P A - dist P B = k) ∧ ∃ m : ℤ, dist P A - dist P C = m} with hS
  have key : ∀ s : Finset E, (s : Set E) ⊆ S → s.card ≤ 2 * (2 * a + 1) * (2 * b + 1) := by
    intro s hs
    let f : E → ℤ × ℤ := fun P => (⌊dist P A - dist P B⌋, ⌊dist P A - dist P C⌋)
    have hf : ∀ P ∈ s, dist P A - dist P B = (f P).1 ∧ dist P A - dist P C = (f P).2 := by
      intro P hP
      obtain ⟨⟨k, hk⟩, m, hm⟩ := hs hP
      simp [f, hk, hm]
    have hT : s.image f ⊆ Finset.Icc (-(a : ℤ)) a ×ˢ Finset.Icc (-(b : ℤ)) b := by
      intro z hz
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨h1, h2⟩ := hf P hP
      have t1 := (abs_dist_sub_le A B P).trans ha
      have t2 := (abs_dist_sub_le A C P).trans hb
      rw [dist_comm A, dist_comm B, h1, abs_le] at t1
      rw [dist_comm A, dist_comm C, h2, abs_le] at t2
      simp only [Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨by exact_mod_cast t1.1, by exact_mod_cast t1.2⟩, by exact_mod_cast t2.1, by exact_mod_cast t2.2⟩
    have hc := (Finset.card_le_card hT)
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc, show ((a : ℤ) + 1 - -(a : ℤ)).toNat = 2 * a + 1 by omega,
      show ((b : ℤ) + 1 - -(b : ℤ)).toNat = 2 * b + 1 by omega] at hc
    have h2 := Finset.card_le_mul_card_image (f := f) s 2 fun z _ => card_fibre_le hD z.1 z.2 _ fun P hP => by
      obtain ⟨hP', rfl⟩ := Finset.mem_filter.1 hP
      exact hf P hP'
    calc s.card ≤ 2 * (s.image f).card := h2
      _ ≤ 2 * ((2 * a + 1) * (2 * b + 1)) := Nat.mul_le_mul_left 2 hc
      _ = _ := by ring
  have hfin : S.Finite := by
    by_contra h
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq h (2 * (2 * a + 1) * (2 * b + 1) + 1)
    have := key s hs
    omega
  rw [hfin.encard_eq_coe_toFinset_card]
  exact_mod_cast key hfin.toFinset (by simp)

/-- **A bound for whole-number distances.** If all distances in `S` are whole numbers and `S` has three points `A`, `B`,
`C` that are not on one line, then `S` has at most `2 (2 |AB| + 1) (2 |AC| + 1)` points, these three included. -/
theorem card_le {S : Set E} (hd : ∀ p ∈ S, ∀ q ∈ S, ∃ n : ℤ, dist p q = n) {A B C : E} (hA : A ∈ S) (hB : B ∈ S)
    (hC : C ∈ S) (hABC : ¬ Collinear ℝ {A, B, C}) {a b : ℕ} (ha : dist A B ≤ a) (hb : dist A C ≤ b) :
    S.encard ≤ (2 * (2 * a + 1) * (2 * b + 1) : ℕ) := by
  refine (Set.encard_le_encard fun P hP => ?_).trans (few_points hABC ha hb)
  obtain ⟨x, hx⟩ := hd P hP A hA
  obtain ⟨y, hy⟩ := hd P hP B hB
  obtain ⟨z, hz⟩ := hd P hP C hC
  exact ⟨⟨x - y, by rw [hx, hy]; push_cast; rfl⟩, x - z, by rw [hx, hz]; push_cast; rfl⟩

/-- **The theorem of Anning and Erdős (1945).** -/
theorem on_a_line {S : Set E} (hinf : S.Infinite) (hd : ∀ p ∈ S, ∀ q ∈ S, ∃ n : ℤ, dist p q = n) :
    ∃ a b : E, a ≠ b ∧ S ⊆ {x | ∃ t : ℝ, x = a + t • (b - a)} := by
  obtain ⟨A, hA, B, hB, hAB⟩ := hinf.nontrivial
  refine ⟨A, B, hAB, fun C hC => ?_⟩
  by_contra hno
  have hABC : ¬ Collinear ℝ {A, B, C} := fun h => by
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := A) (by simp)).1 h
    obtain ⟨r, hr⟩ := hv B (by simp)
    obtain ⟨s, hs⟩ := hv C (by simp)
    refine hno (on_line hAB ?_)
    rw [hr, hs]
    simp [cross]
    ring
  obtain ⟨a, ha⟩ := exists_nat_ge (dist A B)
  obtain ⟨b, hb⟩ := exists_nat_ge (dist A C)
  exact hinf (Set.finite_of_encard_le_coe (card_le hd hA hB hC hABC ha hb))

end LeanBoard.Anning
