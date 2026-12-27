import LeanBoard.PNP.Inclusion

namespace ComplexityClasses

private def boolNotEquiv : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := by
    intro b
    cases b <;> rfl
  right_inv := by
    intro b
    cases b <;> rfl

private def complementDecider {L : DecisionProblem}
    (decider : Turing.TM2ComputableInPolyTime
      (Computability.encodingList Bool).encode
      Computability.encodingBoolBool.encode L) :
    Turing.TM2ComputableInPolyTime
      (Computability.encodingList Bool).encode
      Computability.encodingBoolBool.encode
      (fun x => !L x) := by
  refine {
    tm := decider.tm
    inputAlphabet := decider.inputAlphabet
    outputAlphabet := decider.outputAlphabet.trans boolNotEquiv
    time := decider.time
    outputsFun := ?_
  }
  intro x
  convert decider.outputsFun x using 1 <;>
    simp [boolNotEquiv, Computability.encodingBoolBool, Computability.encodeBool]

/-- A P decider for `L` also decides its Boolean complement in polynomial time. -/
theorem complement_mem_P {L : DecisionProblem} (hL : L ∈ P) :
    (fun x => !L x) ∈ P := by
  change IsPolyTime L at hL
  rcases hL with ⟨decider⟩
  change IsPolyTime (fun x => !L x)
  exact ⟨complementDecider decider⟩

/-- If `L` is in P, then both `L` and its complement are in NP. -/
theorem mem_NP_and_complement_of_mem_P {L : DecisionProblem} (hL : L ∈ P) :
    L ∈ NP ∧ (fun x => !L x) ∈ NP :=
  ⟨p_in_np hL, p_in_np (complement_mem_P hL)⟩

end ComplexityClasses
