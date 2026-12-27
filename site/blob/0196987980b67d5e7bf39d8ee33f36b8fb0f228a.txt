import LeanBoard.Defs.Reductions

/-!
# Statement: what reduces to a problem in P is in P

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`. Known mathematics, a textbook
step, and others proved it in Lean before us. Stated for this project, with the definitions in
`LeanBoard/Defs/PNP.lean` and `LeanBoard/Defs/Reductions.lean`, which use the machines with stacks of Mathlib. It says
nothing about whether P and NP are equal.
-/

namespace ComplexityClasses

/-- **What reduces to a problem in P is in P.** `A` and `B` are yes-or-no questions about strings of bits. Suppose that
one machine turns, in polynomial time, every question `x` of `A` into a question of `B` with the same answer (`hAB`),
and that another machine answers `B` in polynomial time (`hB`). Then one machine answers `A` in polynomial time: it
runs the two one after the other. -/
theorem p_of_reduces_to_p {A B : DecisionProblem} (hAB : PolyTimeManyOneReduces A B) (hB : B ∈ P) : A ∈ P := by
  sorry

end ComplexityClasses
