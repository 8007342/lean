import LeanBoard.Defs.RegularPolygon

/-!
# Statement: only squares live on graph paper

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Stated for this project, with the definition in `LeanBoard/Defs/RegularPolygon.lean`.

Known mathematics, not new. É. Lucas, 1878 (we read it): no triangle with equal sides and no regular hexagon on the
grid. W. Scherrer, 1946: we know it only through arXiv 2005.13598, which retells the proof. We searched Lean,
Isabelle, HOL Light and Metamath and found none there on 27 December 2026: `research/lean/scherrer-prior-art.md`.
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
    (hq : ∀ k i, ∃ q : ℚ, v k i = q) : n = 4 := by
  sorry

end LatticePolygons
