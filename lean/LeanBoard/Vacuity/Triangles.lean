import Mathlib

/-!
# Five right triangles for the painting of `fermat-right-triangle`

The shapes are 20-21-29, 7-24-25, 8-15-17, 5-12-13, 3-4-5, each written as
`(short leg, long leg, hypotenuse)`. Each has a right angle, its area is
210, 84, 60, 30, 6 respectively, no area is a square, and no two shapes are
similar. The picture of `fermat-right-triangle` uses exactly these five.
-/

namespace LeanBoard.Vacuity

/-- The five right triangles, as `(short leg, long leg, hypotenuse)`. -/
def rightTriangles : List (ℕ × ℕ × ℕ) :=
  [(20, 21, 29), (7, 24, 25), (8, 15, 17), (5, 12, 13), (3, 4, 5)]

/-- A triple is a right triangle: the legs satisfy Pythagoras. -/
def isRight (t : ℕ × ℕ × ℕ) : Prop := t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2

/-- Its area, half the product of the legs (each product here is even). -/
def area (t : ℕ × ℕ × ℕ) : ℕ := t.1 * t.2.1 / 2

/-- Two right triangles with ordered legs have the same shape iff their leg ratios agree. -/
def sameShape (s t : ℕ × ℕ × ℕ) : Prop := s.1 * t.2.1 = t.1 * s.2.1

theorem all_right : ∀ t ∈ rightTriangles, isRight t := by
  intro t ht
  simp [rightTriangles] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num [isRight]

theorem areas : rightTriangles.map area = [210, 84, 60, 30, 6] := by
  decide

theorem no_square_area : ∀ a ∈ rightTriangles.map area, ¬ ∃ k : ℕ, k * k = a := by
  intro a ha
  simp [rightTriangles, area] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · rintro ⟨k, hk⟩
    have hk_le : k ≤ 15 := by nlinarith
    interval_cases k <;> norm_num at hk
  · rintro ⟨k, hk⟩
    have hk_le : k ≤ 10 := by nlinarith
    interval_cases k <;> norm_num at hk
  · rintro ⟨k, hk⟩
    have hk_le : k ≤ 8 := by nlinarith
    interval_cases k <;> norm_num at hk
  · rintro ⟨k, hk⟩
    have hk_le : k ≤ 6 := by nlinarith
    interval_cases k <;> norm_num at hk
  · rintro ⟨k, hk⟩
    have hk_le : k ≤ 3 := by nlinarith
    interval_cases k <;> norm_num at hk

theorem shapes_distinct :
    ∀ s ∈ rightTriangles, ∀ t ∈ rightTriangles, sameShape s t → s = t := by
  intro s hs t ht hst
  simp [rightTriangles] at hs ht
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
  simp [sameShape] at hst ⊢

end LeanBoard.Vacuity
