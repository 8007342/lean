import Mathlib.Computability.Encoding
import Mathlib.Computability.TuringMachine.Computable

/-!
# The classes P and NP

A decision problem is a yes-or-no question about finite strings of bits. P contains the problems that one machine answers in
polynomial time. NP contains those for which a yes can be confirmed in polynomial time with the help of a short extra string,
the certificate.

The machine is Mathlib's `Turing.FinTM2`: finitely many stacks, finitely many labels, finitely many values of the memory. A
machine with two stacks or more can do the work of a Turing machine with a tape, and the other way round, with at most a
polynomial loss of time. That is well known, but it is not proved here, and Mathlib proves it without the time.

What `Turing.TM2ComputableInPolyTime ea eb f` asks, in Mathlib's words and ours:
* one machine and one polynomial `time`, with natural coefficients, for all inputs `a`;
* the machine starts with the symbols `ea a` on its input stack, the first one on top, and with all other stacks empty;
* it halts after at most `time.eval (ea a).length` steps. So the time is counted in the length of the encoded input;
* when it halts, the output stack holds exactly `eb (f a)`, every other stack is empty, and the memory is as at the start.

One step runs the whole program at one label. That is a fixed finite number of stack operations, whatever the input is.
Mathlib asks for a finite alphabet only on the input stack. The other stacks start empty, and a program with finitely many
labels and memory values can put only finitely many different symbols on them. So this gives no extra power.
-/

namespace ComplexityClasses

/-- A decision problem: a yes-or-no question about finite strings of bits. The value `true` means yes. -/
abbrev DecisionProblem := List Bool → Bool

/-- One machine answers `f` in polynomial time. The input is the string itself, so the time is counted in its length.
The output is one bit. -/
def IsPolyTime (f : DecisionProblem) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime
    (Computability.encodingList Bool).encode
    Computability.encodingBoolBool.encode
    f)

/-- One machine computes `R` in polynomial time from two strings. The input is the first string and then the second. The bits
of the first are marked as `Sum.inl` and those of the second as `Sum.inr`, so the machine can tell them apart. The time is
counted in the sum of the two lengths. -/
def IsPolyTimeVerifier (R : (List Bool × List Bool) → Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime
    (Computability.encodingProd
      (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
    Computability.encodingBoolBool.encode
    R)

/-- P: the decision problems that one machine answers in polynomial time. -/
def P : Set DecisionProblem := { L | IsPolyTime L }

/-- NP: the decision problems `L` with a polynomial `p` and a checker `R` that runs in polynomial time, such that the answer
for `x` is yes exactly when `R` accepts `x` together with some certificate `w`. The length of `w` is at most `p` of the length
of `x`. The same `p` and `R` serve for all `x`. -/
def NP : Set DecisionProblem :=
  { L | ∃ p : Polynomial ℕ, ∃ R : (List Bool × List Bool) → Bool,
      IsPolyTimeVerifier R ∧
      ∀ x, L x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true }

end ComplexityClasses
