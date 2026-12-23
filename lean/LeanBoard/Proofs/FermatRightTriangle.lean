import LeanBoard.Proofs.FermatRightTriangle.Coprime
import LeanBoard.Proofs.FermatRightTriangle.OddDescent
import LeanBoard.Proofs.FermatRightTriangle.EvenDescent

namespace FermatRightTriangle

/-- There are no nonzero integers `x`, `y`, `z` with `x⁴ - y⁴ = z²`. -/
theorem not_fourth_sub_fourth_eq_sq {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  sorry

end FermatRightTriangle
