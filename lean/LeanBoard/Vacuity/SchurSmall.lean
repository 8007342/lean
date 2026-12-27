import Mathlib

/-!
# Small moduli for Schur's theorem, exponent 3

In `ZMod 7` there are no nonzero `x y z` with `x ^ 3 + y ^ 3 = z ^ 3`, while in `ZMod 11`
there are. Hence the "for all large primes" in `SchurFermat.exists_nonzero_fermat_mod_prime`
is needed.
-/

namespace LeanBoard.Vacuity

theorem no_nonzero_cubes_mod_seven :
    ¬ ∃ x y z : ZMod 7, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 3 + y ^ 3 = z ^ 3 := by
  decide

theorem nonzero_cubes_mod_eleven :
    ∃ x y z : ZMod 11, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 3 + y ^ 3 = z ^ 3 := by
  decide

end LeanBoard.Vacuity
