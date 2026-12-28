import LeanBoard.PNP.SATCheck

/-!
# Tests of the definition of SAT

Formulas with known answers, the round trip of the code, strings that are no code, and runs of the
checker.
-/

namespace ComplexityClasses

/-- Three variables, with the names 0, 1 and 10. -/
def varX : VarName := [false]
def varY : VarName := [true]
def varZ : VarName := [true, false]

/-- `(x or not y) and (y or z)`, the example of the definition. -/
def exampleFormula : CNF := [[⟨varX, true⟩, ⟨varY, false⟩], [⟨varY, true⟩, ⟨varZ, true⟩]]

/-- Its code, sign by sign. -/
example : exampleFormula.encode =
    [false, false,  false, true,  true, false,   -- x
     false, true,  false, false,  true, false,   -- not y
     true, true,                                 -- end of the clause
     false, true,  false, true,  true, false,    -- y
     false, true,  false, false,  false, true,  true, false,  -- z
     true, true] := rfl

example : CNF.decode exampleFormula.encode = some exampleFormula := by decide

/-! ## Known answers -/

/-- Yes: make every variable true. -/
example : SAT exampleFormula.encode = true := (SAT_encode _).mpr ⟨fun _ => true, by
  simp [CNF.IsTrue, Literal.IsTrue, exampleFormula]⟩

/-- No: `x and not x`. -/
example : SAT (CNF.encode [[⟨varX, true⟩], [⟨varX, false⟩]]) = false := by
  rw [Bool.eq_false_iff, ne_eq, SAT_encode]
  rintro ⟨v, h⟩
  simp [CNF.IsTrue, Literal.IsTrue] at h

/-- Yes: `x and not y`. Variables with other names are other variables. -/
example : SAT (CNF.encode [[⟨varX, true⟩], [⟨varY, false⟩]]) = true := (SAT_encode _).mpr ⟨fun n => n == varX, by
  simp [CNF.IsTrue, Literal.IsTrue, varX, varY]⟩

/-- No: all four clauses with `x` and `y`. Any three of them can be made true, but not all four. -/
example : SAT (CNF.encode [[⟨varX, true⟩, ⟨varY, true⟩], [⟨varX, true⟩, ⟨varY, false⟩],
    [⟨varX, false⟩, ⟨varY, true⟩], [⟨varX, false⟩, ⟨varY, false⟩]]) = false := by
  rw [Bool.eq_false_iff, ne_eq, SAT_encode]
  rintro ⟨v, h⟩
  simp only [CNF.IsTrue, Literal.IsTrue, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left] at h
  cases hx : v varX <;> cases hy : v varY <;> simp [hx, hy] at h

/-- The empty string is the code of the formula without clauses. Nothing is asked, so the answer is yes. -/
example : CNF.encode [] = [] ∧ SAT [] = true := ⟨rfl, (SAT_encode []).mpr ⟨fun _ => true, by simp [CNF.IsTrue]⟩⟩

/-- The formula with one empty clause: the answer is no. -/
example : CNF.encode [[]] = [true, true] ∧ SAT [true, true] = false := by
  refine ⟨rfl, ?_⟩
  rw [Bool.eq_false_iff, ne_eq]
  exact fun h => by
    obtain ⟨v, hv⟩ := (SAT_encode [[]]).mp h
    simp [CNF.IsTrue] at hv

/-! ## Strings that are no code -/

/-- A single bit; a literal without an end; a clause without an end; an end of a literal with nothing in front of it. -/
example : SAT [true] = false ∧ SAT [false, true] = false ∧ SAT [false, true, true, false] = false ∧
    SAT [true, false, true, true] = false :=
  ⟨SAT_of_decode_none (by decide), SAT_of_decode_none (by decide), SAT_of_decode_none (by decide),
    SAT_of_decode_none (by decide)⟩

/-- The variable with the empty name is allowed: its literal is one bit and the end sign. -/
example : CNF.decode [false, true, true, false, true, true] = some [[⟨[], true⟩]] := by decide

/-! ## The checker -/

/-- In a certificate the mark `10` stands in front of each name. Here only `y`, with the name 1, is in the list. -/
example : let v := chosen (items [true, false, false, true]).reverse
    v varX = false ∧ v varY = true ∧ v varZ = false := by decide

/-- With this certificate the first clause of the example is false. -/
example : satChecker (exampleFormula.encode, [true, false, false, true]) = false := by decide

/-- Bits in front of the first mark are ignored, not refused. Here the name 1 has no mark in front of it, so `y` is
false. The mark at the end lists the variable with the empty name. -/
example : let v := chosen (items [false, true, true, false]).reverse
    v varY = false ∧ v [] = true := by decide

/-- A list with two names: `y` and `z` are true, and `x` is false. -/
example : let v := chosen (items [true, false, false, true, true, false, false, true, false, false]).reverse
    v varX = false ∧ v varY = true ∧ v varZ = true := by decide

/-- Only `z`, with the name 10, is true. Then both clauses are true. The name is written in its usual order. -/
example : satChecker (exampleFormula.encode, [true, false, false, true, false, false]) = true := by decide

/-- The empty certificate makes every variable false. Then the second clause is false. -/
example : satChecker (exampleFormula.encode, []) = false := by decide

/-- For `x and not x` every certificate is rejected, however long. -/
example (w : List Bool) : satChecker (CNF.encode [[⟨varX, true⟩], [⟨varX, false⟩]], w) = false := by
  rw [Bool.eq_false_iff, ne_eq, satChecker_encode, formulaValue_iff]
  simp [CNF.IsTrue, Literal.IsTrue]

end ComplexityClasses
