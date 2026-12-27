import Mathlib

/-!
# Definition: a regular polygon in the plane

Trusted: this file's hash is in `lean/statements.lock`. Written for this project. Tests in
`LeanBoard/Scherrer/Regular.lean`: `isRegularPolygon_iff` says that these are exactly the lists of corners that one gets
by turning one point again and again round a centre until it is back, and `circle_isRegular` finds the usual regular
polygons with cosine and sine among them, of every size, at every place, turned in every way, in both directions.
-/

namespace LatticePolygons

/-- The points `v 0`, `v 1`, …, `v (n - 1)` of the plane are the corners of a regular polygon, one after the other:
* there are at least three, and no two are the same;
* all have the same distance from some point `c`, so they are on a circle;
* all sides have the same length. In `Fin n` one counts in a circle: after the last corner `v (n - 1)` comes `v 0`.

Regular stars, such as the star with five points, meet these conditions too, if one follows their long lines. Their
corners are those of an ordinary regular polygon, in another order. -/
def IsRegularPolygon {n : ℕ} [NeZero n] (v : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  3 ≤ n ∧ (∀ j k, v j = v k → j = k) ∧ (∃ c, ∃ r : ℝ, ∀ k, dist (v k) c = r) ∧ ∃ s : ℝ, ∀ k, dist (v k) (v (k + 1)) = s

end LatticePolygons
