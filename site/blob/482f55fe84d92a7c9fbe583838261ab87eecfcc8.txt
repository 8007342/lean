import LeanBoard.Defs.PNP

/-!
# The problem SAT

A formula says something about variables that are true or false. Here it is in *conjunctive normal form*: an "and" of
clauses, where each clause is an "or" of literals, and a literal is a variable or its opposite. For example
`(x or not y) and (y or z)` has two clauses with two literals each. SAT asks: can one choose true or false for
every variable so that the whole formula is true?

**The code.** The machines of `LeanBoard/Defs/PNP.lean` read strings of bits, so a formula must be written in bits. It
is written with four signs, and each sign takes two bits:

* `00` and `01` are the bits 0 and 1;
* `10` ends a literal;
* `11` ends a clause.

The name of a variable is a string of bits, of any length. A literal is the name, then one more bit (1: the variable
itself, 0: its opposite), then the end sign. A clause is its literals one after the other, then the end sign. A formula
is its clauses one after the other.

**Is this fair?** The number `k` can be written in binary as the name of variable number `k`, so a name is not longer
than usual. Nothing is written in unary. The code has two bits for each bit of a name, four more for each literal
and two more for each clause. So it is longer than the usual way by a fixed factor at most.
-/

namespace ComplexityClasses

/-- A variable is known by its name, a string of bits. Two variables are the same exactly when their names are. -/
abbrev VarName := List Bool

/-- A literal: a variable, or its opposite ("not x"). -/
structure Literal where
  /-- the name of the variable -/
  name : VarName
  /-- `true` for the variable itself, `false` for its opposite -/
  positive : Bool
  deriving DecidableEq

/-- A clause is an "or" of literals. -/
abbrev Clause := List Literal

/-- A formula in conjunctive normal form: an "and" of clauses. -/
abbrev CNF := List Clause

/-- `v` says for each variable whether it is true. The literal "x" is true when `v x` is true, and "not x" when `v x` is
false. -/
def Literal.IsTrue (v : VarName → Bool) (l : Literal) : Prop := v l.name = l.positive

/-- A formula is true under the choice `v` when every clause contains a literal that is true. So the formula without
clauses is always true, and a formula with an empty clause is never true. -/
def CNF.IsTrue (v : VarName → Bool) (φ : CNF) : Prop := ∀ c ∈ φ, ∃ l ∈ c, l.IsTrue v

/-- A formula is satisfiable when some choice for the variables makes it true. -/
def CNF.Satisfiable (φ : CNF) : Prop := ∃ v : VarName → Bool, φ.IsTrue v

/-- The four signs in which a formula is written. -/
inductive Token
  | bit (b : Bool)
  | endLiteral
  | endClause
  deriving DecidableEq, Fintype

/-- Each sign takes two bits. -/
def Token.bits : Token → List Bool
  | .bit b => [false, b]
  | .endLiteral => [true, false]
  | .endClause => [true, true]

/-- A literal: the name, then 1 for the variable itself or 0 for its opposite, then the end sign. -/
def Literal.tokens (l : Literal) : List Token := l.name.map .bit ++ [.bit l.positive, .endLiteral]

/-- A clause: its literals one after the other, then the end sign. -/
def Clause.tokens (c : Clause) : List Token := c.flatMap Literal.tokens ++ [.endClause]

/-- A formula: its clauses one after the other. -/
def CNF.tokens (φ : CNF) : List Token := φ.flatMap Clause.tokens

/-- The code of a formula, as a string of bits. -/
def CNF.encode (φ : CNF) : List Bool := φ.tokens.flatMap Token.bits

open Classical in
/-- **The problem SAT.** The answer for a string `x` is yes exactly when `x` is the code of a formula that is
satisfiable. For a string that is not the code of any formula the answer is no. -/
noncomputable def SAT : DecisionProblem := fun x => decide (∃ φ : CNF, φ.encode = x ∧ φ.Satisfiable)

end ComplexityClasses
