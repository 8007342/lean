import LeanBoard.PNP.TableMachine

/-!
# A reduction that does something

Question A: is there a 1 in the string? Question B: is the first bit a 1? For the empty string both answers are no. The
rule "leave out every 0" turns A into B, because after it the first bit is a 1 as soon as there is any bit left.

Here are a machine for the rule and a machine that answers B, both in polynomial time. So the theorem about reductions
gives a machine that answers A: `hasOne_mem_P`. A is easy to answer without this detour. It is an example, small enough
to follow by hand.
-/

namespace ComplexityClasses

open Turing StateTransition

/-- Question A: is there a 1 in the string? -/
def hasOne (x : List Bool) : Bool := x.any id

/-- Question B: is the first bit a 1? For the empty string the answer is no. -/
def firstBit (x : List Bool) : Bool := x.headD false

/-- The rule: leave out every 0. -/
def leaveOut (x : List Bool) : List Bool := x.filter id

example : [[], [false], [true, false], [false, true, true], [false, true, true, false], [false, false, false]].map
    leaveOut = [[], [], [true], [true, true], [true, true], []] := rfl

/-- The rule keeps the answer: A for `x` is the same as B for the string without its 0s. -/
theorem firstBit_leaveOut (x : List Bool) : firstBit (leaveOut x) = hasOne x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
      cases b
      · exact ih
      · rfl

/-! ## The machine for the rule -/

/-- Two stacks, `false` for the input and the output, `true` for the way. Two labels: at `false` every symbol leaves the
input and only a 1 is kept; at `true` the kept symbols come back. -/
def leaveOutAct : Bool → Option Bool → List (Σ _ : Bool, Bool) × Option Bool
  | false, some true => ([⟨true, true⟩], some false)
  | false, some false => ([], some false)
  | false, none => ([], some true)
  | true, some c => ([⟨false, c⟩], some true)
  | true, none => ([], none)

noncomputable def leaveOutTM : FinTM2 :=
  tableTM (Γ := fun _ : Bool => Bool) false false false (none : Option Bool) (fun l => l) (fun _ o => o) leaveOutAct

noncomputable def leaveOutCfg (l : Option Bool) (io way : List Bool) : leaveOutTM.Cfg :=
  tableCfg (Γ := fun _ : Bool => Bool) false false false (none : Option Bool) (fun l => l) (fun _ o => o) leaveOutAct l
    (fun k => bif k then way else io)

macro "bool_step" : tactic => `(tactic| exact tableStep _ _ _ _ _ _ _ rfl (by rintro (_ | _) <;> rfl))

noncomputable def leaveOutRun (x : List Bool) :
    TM2OutputsInTime leaveOutTM x (some (leaveOut x)) (2 * x.length + 2) := by
  have h1 := loopRun (f := leaveOutTM.step)
    (fun (r d : List Bool) => leaveOutCfg (some false) r (leaveOut d)) 1
    (fun c r d => by cases c <;> bool_step) x []
  have h2 : EvalsToInTime leaveOutTM.step (leaveOutCfg (some false) [] (leaveOut (x.reverse ++ [])))
      (some (leaveOutCfg (some true) [] (leaveOut (x.reverse ++ [])))) 1 := by bool_step
  have h3 := loopRun (f := leaveOutTM.step) (fun (r d : List Bool) => leaveOutCfg (some true) d r) 1
    (fun c r d => by bool_step) (leaveOut (x.reverse ++ [])) []
  have h4 : EvalsToInTime leaveOutTM.step (leaveOutCfg (some true) ((leaveOut (x.reverse ++ [])).reverse ++ []) [])
      (some (leaveOutCfg none ((leaveOut (x.reverse ++ [])).reverse ++ []) [])) 1 := by bool_step
  have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    h1 h2) h3) h4
  have e : (leaveOut (x.reverse ++ [])).reverse ++ [] = leaveOut x := by simp [leaveOut, List.filter_reverse]
  have hl : (leaveOut (x.reverse ++ [])).length ≤ x.length := by
    exact (List.length_filter_le id (x.reverse ++ [])).trans (by simp)
  rw [e] at h
  exact tableOutputs _ _ _ _ _ _ _ (evalsMono h (by omega)) (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)

/-- One machine computes the rule, in at most `2 * n + 2` steps for a string of length `n`. -/
theorem leaveOut_isPolyTime : IsPolyTimeStringFunction leaveOut :=
  ⟨{ tm := leaveOutTM
     inputAlphabet := Equiv.refl Bool
     outputAlphabet := Equiv.refl Bool
     time := 2 * Polynomial.X + 2
     outputsFun := fun x => outputsRefl (evalsMono (leaveOutRun x) (by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      exact le_rfl)) }⟩

/-- **Question A reduces to question B**, by the rule that leaves out every 0. -/
theorem hasOne_reduces_firstBit : PolyTimeManyOneReduces hasOne firstBit :=
  ⟨leaveOut, leaveOut_isPolyTime, fun x => by rw [firstBit_leaveOut]⟩

/-! ## The machine for question B -/

/-- The stack `false` holds the input, `true` the answer. At the label `false` the first bit is the answer (no, if
there is none); at `true` the rest of the input is thrown away. -/
def firstBitAct : Bool → Option Bool → List (Σ _ : Bool, Bool) × Option Bool
  | false, o => ([⟨true, o.getD false⟩], some true)
  | true, some _ => ([], some true)
  | true, none => ([], none)

noncomputable def firstBitTM : FinTM2 :=
  tableTM (Γ := fun _ : Bool => Bool) false true false (none : Option Bool) (fun _ => false) (fun _ o => o) firstBitAct

noncomputable def firstBitCfg (l : Option Bool) (io out : List Bool) : firstBitTM.Cfg :=
  tableCfg (Γ := fun _ : Bool => Bool) false true false (none : Option Bool) (fun _ => false) (fun _ o => o) firstBitAct
    l (fun k => bif k then out else io)

noncomputable def firstBitRun (x : List Bool) :
    TM2OutputsInTime firstBitTM x (some [firstBit x]) (x.length + 2) := by
  have h1 : EvalsToInTime firstBitTM.step (firstBitCfg (some false) x [])
      (some (firstBitCfg (some true) x.tail [firstBit x])) 1 := by
    cases x with
    | nil => bool_step
    | cons b x => bool_step
  have h2 := loopRun (f := firstBitTM.step) (fun (r _ : List Bool) => firstBitCfg (some true) r [firstBit x]) 1
    (fun c r d => by bool_step) x.tail []
  have h3 : EvalsToInTime firstBitTM.step (firstBitCfg (some true) [] [firstBit x])
      (some (firstBitCfg none [] [firstBit x])) 1 := by bool_step
  have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3
  exact tableOutputs _ _ _ _ _ _ _ (evalsMono h (by rw [List.length_tail]; omega)) (by rintro (_ | _) <;> rfl)
    (by rintro (_ | _) <;> rfl)

/-- **Question B is in P**: at most `n + 2` steps for a string of length `n`. -/
theorem firstBit_mem_P : firstBit ∈ P :=
  ⟨{ tm := firstBitTM
     inputAlphabet := Equiv.refl Bool
     outputAlphabet := Equiv.refl Bool
     time := Polynomial.X + 2
     outputsFun := fun x => outputsRefl (evalsMono (firstBitRun x) (by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
      exact le_rfl)) }⟩

/-- **So question A is in P**, by the theorem about reductions. -/
theorem hasOne_mem_P : hasOne ∈ P := P_of_reduces_to_P hasOne_reduces_firstBit firstBit_mem_P

/-! ## Two rules that are not allowed -/

/-- To leave `x` as it is would not do: for 01 the answer of A is yes and that of B is no. -/
example : ¬ ∀ x, hasOne x = true ↔ firstBit x = true := fun h => by simpa [hasOne, firstBit] using h [false, true]

/-- To put a 1 in front would not do either: for 00 the answer of A is no and that of B becomes yes. -/
example : ¬ ∀ x, hasOne x = true ↔ firstBit (true :: x) = true := fun h => by
  simpa [hasOne, firstBit] using h [false, false]

end ComplexityClasses
