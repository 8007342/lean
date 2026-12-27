import LeanBoard.Defs.PNP

/-!
# Reductions between decision problems

A reduction from `A` to `B` is a way to answer questions about `A` with the answers of `B`. It turns each question `x`
of `A` into one question `f x` of `B` that has the same answer. Here `f` must be computed by one machine in polynomial
time.

This kind is called a many-one reduction, or a Karp reduction: exactly one question is asked of `B`, and its answer is
taken as it is. The machines and the count of their steps are those of `LeanBoard/Defs/PNP.lean`.
-/

namespace ComplexityClasses

/-- One machine computes `f` in polynomial time. It gets a string of bits and leaves a string of bits on its output
stack. The time is counted in the length of the input. So the output cannot be longer than some polynomial in that
length either. -/
def IsPolyTimeStringFunction (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime
    (Computability.encodingList Bool).encode
    (Computability.encodingList Bool).encode
    f)

/-- `A` reduces to `B` in polynomial time: some function `f`, computed in polynomial time, turns every string `x` into
a string `f x` such that the answer of `A` for `x` is yes exactly when the answer of `B` for `f x` is yes. The function
`f` is the same for all `x`. It may send many strings to one string, and it need not reach every string. -/
def PolyTimeManyOneReduces (A B : DecisionProblem) : Prop :=
  ∃ f : List Bool → List Bool,
    IsPolyTimeStringFunction f ∧
    ∀ x, A x = true ↔ B (f x) = true

end ComplexityClasses
