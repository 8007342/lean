import LeanBoard.Defs.RegularPolygon
import LeanBoard.Scherrer.Regular

/-!
# Only squares live on graph paper

The proof for whole numbers is by Antigravity (Google), in `LeanBoard/Scherrer/Polygon.lean`. Claude (Anthropic)
attacked it, and added the step from the definition by distances to the one by cosine and sine, the stars, and the
step from fractions to whole numbers: multiply everything by a common denominator (`LeanBoard/Scherrer/Regular.lean`).
The hostile tests are in `LeanBoard/Scherrer/Attack.lean`. A second, shorter proof with Niven's theorem from Mathlib
is in `LeanBoard/Scherrer/Niven.lean`. This file uses the first one, by ever smaller polygons.
-/

namespace LatticePolygons

/-- **Only squares live on graph paper** (É. Lucas, 1878, for three and six corners; W. Scherrer, 1946, for the rest).
Take a regular polygon in the plane: at least three different corners on a circle, and all sides equally long. Suppose
that both coordinates of every corner are fractions. **Then it has four corners: it is a square.** Whole numbers are
fractions too. So on the crossings of the lines on graph paper there is no regular polygon but the square: no triangle
with equal sides, no regular pentagon, no regular hexagon.

Squares do fit, tilted ones too: `(0, 0)`, `(3, 1)`, `(2, 4)`, `(-1, 3)`. Regular stars are included: the star with five
points does not fit either. In space the theorem is false: the points `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` are the
corners of a triangle with equal sides. Our tests prove all this (`LeanBoard/Scherrer/Attack.lean` and `Test.lean`).

Why is it true? For five corners, and for seven or more, one makes from a polygon on the crossings a smaller one of the
same kind, also on crossings. That could go on for ever, but whole numbers cannot shrink for ever. For three and six
corners the reason is that the square root of 3 is not a fraction. -/
theorem lattice_polygons {n : ℕ} [NeZero n] {v : Fin n → EuclideanSpace ℝ (Fin 2)} (hv : IsRegularPolygon v)
    (hq : ∀ k i, ∃ q : ℚ, v k i = q) : n = 4 :=
  LeanBoard.Scherrer.eq_four_of_rational hv hq

end LatticePolygons
