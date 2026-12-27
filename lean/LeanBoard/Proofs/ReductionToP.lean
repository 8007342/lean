import LeanBoard.Defs.Reductions
import LeanBoard.PNP.Composition

/-!
# What reduces to a problem in P is in P

The proof is in `LeanBoard/PNP/`. `Reductions.lean` runs the machine of the reduction inside a larger one and bounds
the length of its output. `Composition.lean` carries that output over to the machine of `B` and adds up the steps.
Others proved this before us: `research/lean/composition-prior-art.md`.
-/

namespace ComplexityClasses

/-- **What reduces to a problem in P is in P.** `A` and `B` are yes-or-no questions about strings of bits. Suppose that
one machine turns, in polynomial time, every question `x` of `A` into a question of `B` with the same answer (`hAB`),
and that another machine answers `B` in polynomial time (`hB`). Then one machine answers `A` in polynomial time: it
runs the two one after the other. -/
theorem p_of_reduces_to_p {A B : DecisionProblem} (hAB : PolyTimeManyOneReduces A B) (hB : B ∈ P) : A ∈ P :=
  P_of_reduces_to_P hAB hB

end ComplexityClasses
