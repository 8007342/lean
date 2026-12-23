import LeanBoard.Proofs.FermatRightTriangle.Coprime
import LeanBoard.Proofs.FermatRightTriangle.OddDescent
import LeanBoard.Proofs.FermatRightTriangle.EvenDescent

namespace FermatRightTriangle

/-- There are no nonzero integers `x`, `y`, `z` with `x⁴ - y⁴ = z²`. -/
theorem not_fourth_sub_fourth_eq_sq {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  suffices H : ∀ k : ℕ, ∀ x y z : ℤ, x.natAbs = k → x ≠ 0 → y ≠ 0 → z ≠ 0 → x ^ 4 - y ^ 4 ≠ z ^ 2 from
    H _ x y z rfl hx hy hz
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x y z hk hx hy hz h
    obtain ⟨x', y', z', hx', hy', hz', hc, hle, h'⟩ := exists_coprime hx hy hz h
    rcases Int.even_or_odd y' with he | ho
    · obtain ⟨a, b, c, ha, hb, hc', hlt, hh⟩ := descent_even hx' hy' hz' hc he h'
      exact ih _ (by omega) a b c rfl ha hb hc' hh
    · obtain ⟨a, b, c, ha, hb, hc', hlt, hh⟩ := descent_odd hx' hy' hz' hc ho h'
      exact ih _ (by omega) a b c rfl ha hb hc' hh

end FermatRightTriangle
