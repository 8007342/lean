import LeanBoard.Defs.Reductions

/-!
# NP-hard and NP-complete problems

A problem is NP-hard when every problem in NP reduces to it, so it is at least as hard as each of them. It is NP-complete
when it is also in NP itself. The reductions are those of `LeanBoard/Defs/Reductions.lean`: one function, computed in
polynomial time, turns each question into one question with the same answer.

These are definitions. They do not say that such a problem exists. That there is one is the theorem of Cook and Levin,
which is not proved here. They also say nothing about whether P and NP are equal.
-/

namespace ComplexityClasses

/-- `B` is NP-hard: every problem `A` in NP reduces to `B` in polynomial time. Each `A` may have its own reduction.
`B` itself need not be in NP. -/
def NPHard (B : DecisionProblem) : Prop := ∀ A ∈ NP, PolyTimeManyOneReduces A B

/-- `B` is NP-complete: `B` is in NP, and every problem in NP reduces to `B` in polynomial time. -/
def NPComplete (B : DecisionProblem) : Prop := B ∈ NP ∧ NPHard B

end ComplexityClasses
