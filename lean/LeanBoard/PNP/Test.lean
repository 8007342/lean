import LeanBoard.PNP.Inclusion

/-!
# Tests of the definitions of P and NP

Neither class is empty: the two constant problems are in P, and one of them is shown to be in NP directly, with a checker that
accepts everything. The problem `firstBit` depends on its input. It is in P, and by the theorem in NP.
-/

namespace ComplexityClasses

open Turing.TM2.Stmt

def emptyLanguage : DecisionProblem := fun _ => false
def universalLanguage : DecisionProblem := fun _ => true
def alwaysAcceptVerifier : (List Bool × List Bool) → Bool := fun _ => true

/-- Drains any finite input alphabet and halts with the chosen output bit. -/
def constTM (α : Type) [Fintype α] (b : Bool) : Turing.FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ
    | false => α
    | true => Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := pop false (fun _ o => o.isSome)
    (branch id (goto (fun _ => ())) (push true (fun _ => b) halt))

def constTMCfg {α : Type} [Fintype α] (b : Bool) (xs : List α) (state : Bool) :
    (constTM α b).Cfg where
  l := some ()
  var := state
  stk
    | false => xs
    | true => []

theorem constTM_initCfg {α : Type} [Fintype α] (b : Bool) (xs : List α) :
    constTMCfg b xs false = Turing.initList (constTM α b) xs := by
  apply tm2Cfg_ext
  · rfl
  · rfl
  · intro k
    cases k <;> dsimp [constTMCfg, Turing.initList, constTM]

def constTMOutputSymbol {α : Type} [Fintype α] (b : Bool) :
    (constTM α b).Γ (constTM α b).k₁ := by
  change Bool
  exact b

def constTM_outputs {α : Type} [Fintype α] (out : Bool) (xs : List α) (state : Bool) :
    StateTransition.EvalsToInTime (constTM α out).step (constTMCfg out xs state)
      (some (Turing.haltList (constTM α out) [constTMOutputSymbol out])) (xs.length + 1) := by
  induction xs generalizing state with
  | nil =>
      refine { steps := 1, evals_in_steps := ?_, steps_le_m := ?_ }
      · change (constTM α out).step (constTMCfg out [] state) =
          some (Turing.haltList (constTM α out) [constTMOutputSymbol out])
        simp only [Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux, constTM, constTMCfg]
        congr 1
        apply tm2Cfg_ext
        · rfl
        · rfl
        · intro k
          cases k <;>
            simp [constTMOutputSymbol, Turing.haltList, Function.update, id]
      · simp
  | cons x xs ih =>
      have hfirst :
          StateTransition.EvalsToInTime (constTM α out).step (constTMCfg out (x :: xs) state)
            (some (constTMCfg out xs true)) 1 := by
        refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }
        change (constTM α out).step (constTMCfg out (x :: xs) state) =
          some (constTMCfg out xs true)
        simp only [Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux, constTM, constTMCfg]
        congr 1
        apply tm2Cfg_ext
        · rfl
        · rfl
        · intro k
          cases k <;> simp [Function.update]
      simpa [List.length] using
        StateTransition.EvalsToInTime.trans (constTM α out).step 1 (xs.length + 1)
          (constTMCfg out (x :: xs) state) (constTMCfg out xs true)
          (some (Turing.haltList (constTM α out) [constTMOutputSymbol out])) hfirst (ih true)

theorem constantDecision_mem_P (b : Bool) : (fun _ : List Bool => b) ∈ P := by
  change IsPolyTime (fun _ : List Bool => b)
  refine ⟨{
    tm := constTM Bool b
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := ?_
  }⟩
  intro x
  convert constTM_outputs b
    (List.map (Equiv.refl Bool).invFun ((Computability.encodingList Bool).encode x)) false using 1
  · simp only [Turing.TM2OutputsInTime, constTM_initCfg, Equiv.refl]
    have hcfg := congrArg (Turing.initList (constTM Bool b))
      (List.map_id ((Computability.encodingList Bool).encode x))
    congr 1
    · simp [Polynomial.eval]

theorem emptyLanguage_mem_P : emptyLanguage ∈ P := by
  change (fun _ : List Bool => false) ∈ P
  exact constantDecision_mem_P false

theorem universalLanguage_mem_P : universalLanguage ∈ P := by
  change (fun _ : List Bool => true) ∈ P
  exact constantDecision_mem_P true

theorem alwaysAcceptVerifier_isPolyTimeVerifier : IsPolyTimeVerifier alwaysAcceptVerifier := by
  change Nonempty (Turing.TM2ComputableInPolyTime
    (Computability.encodingProd
      (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
    Computability.encodingBoolBool.encode
    alwaysAcceptVerifier)
  refine ⟨{
    tm := constTM (Bool ⊕ Bool) true
    inputAlphabet := Equiv.refl (Bool ⊕ Bool)
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := ?_
  }⟩
  intro pair
  convert constTM_outputs (α := Bool ⊕ Bool) true
    (List.map (Equiv.refl (Bool ⊕ Bool)).invFun
      ((Computability.encodingProd
        (Computability.encodingList Bool) (Computability.encodingList Bool)).encode pair)) false using 1
  · simp only [Turing.TM2OutputsInTime, constTM_initCfg, Equiv.refl]
    have hcfg := congrArg (Turing.initList (constTM (Bool ⊕ Bool) true))
      (List.map_id
        ((Computability.encodingProd
          (Computability.encodingList Bool) (Computability.encodingList Bool)).encode pair))
    congr 1
    · simp [Polynomial.eval]

theorem universalLanguage_mem_NP : universalLanguage ∈ NP := by
  change ∃ p : Polynomial ℕ, ∃ R : (List Bool × List Bool) → Bool,
    IsPolyTimeVerifier R ∧
      ∀ x, universalLanguage x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true
  refine ⟨0, alwaysAcceptVerifier, alwaysAcceptVerifier_isPolyTimeVerifier, ?_⟩
  intro x
  constructor
  · intro _
    exact ⟨[], by simp, rfl⟩
  · intro _
    rfl
/-! ## A problem that depends on its input -/

/-- Is the first bit 1? For the empty string the answer is no. -/
def firstBit : DecisionProblem := fun x => x.headD false

/-- The answer is yes for some strings and no for others. -/
theorem firstBit_depends : firstBit [true, false] = true ∧ firstBit [false, true] = false := ⟨rfl, rfl⟩

/-- A machine for `firstBit` with one stack. At the label `false` it removes the first bit and remembers it. At the label `true`
it removes the other bits. When the stack is empty, it writes the answer and forgets what it remembered. -/
def firstBitTM : Turing.FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Bool × Bool
  initialState := (false, false)
  m
    | false => pop () (fun _ o => (o.getD false, false)) (goto fun _ => true)
    | true => pop () (fun s o => (s.1, o.isSome))
        (branch Prod.snd (goto fun _ => true) (push () Prod.fst (load (fun _ => (false, false)) halt)))

/-- The configuration in which the other bits are removed: `b` is the first bit, `xs` is left on the stack. -/
def firstBitCfg (b c : Bool) (xs : List Bool) : firstBitTM.Cfg where
  l := some true
  var := (b, c)
  stk _ := xs

def firstBit_drain (b c : Bool) (xs : List Bool) :
    StateTransition.EvalsToInTime firstBitTM.step (firstBitCfg b c xs)
      (some (Turing.haltList firstBitTM [b])) (xs.length + 1) := by
  induction xs generalizing c with
  | nil =>
      refine evalsToInTimeOneStep _ _ _ (congrArg some (tm2Cfg_ext rfl rfl fun k => ?_))
      cases k; rfl
  | cons x xs ih =>
      refine StateTransition.EvalsToInTime.trans _ 1 (xs.length + 1) _ (firstBitCfg b true xs) _ ?_ (ih true)
      refine evalsToInTimeOneStep _ _ _ (congrArg some (tm2Cfg_ext rfl rfl fun k => ?_))
      cases k; rfl

/-- `firstBit` is in P: its machine needs at most `n + 2` steps. -/
theorem firstBit_mem_P : firstBit ∈ P := by
  refine ⟨{
    tm := firstBitTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 2
    outputsFun := fun x => ?_ }⟩
  have hx : List.map (Equiv.refl Bool).invFun ((Computability.encodingList Bool).encode x) = x := List.map_id x
  have hn : (Polynomial.X + 2 : Polynomial ℕ).eval ((Computability.encodingList Bool).encode x).length = x.length + 2 := by
    simp [Computability.encodingList]
  rw [hn]
  have h1 : StateTransition.EvalsToInTime firstBitTM.step (Turing.initList firstBitTM x)
      (some (firstBitCfg (firstBit x) false x.tail)) 1 := by
    refine evalsToInTimeOneStep _ _ _ (congrArg some (tm2Cfg_ext rfl ?_ fun k => ?_))
    · cases x <;> rfl
    · cases k; rfl
  have h := StateTransition.EvalsToInTime.trans _ 1 (x.tail.length + 1) _ _ _ h1 (firstBit_drain (firstBit x) false x.tail)
  have h0 := congrArg (fun y => (flip bind firstBitTM.step)^[h.steps] (some (Turing.initList firstBitTM y))) hx
  exact ⟨⟨h.steps, h0.trans h.evals_in_steps⟩, h.steps_le_m.trans (by cases x <;> simp)⟩

/-- The theorem at work: `firstBit` is in NP. -/
theorem firstBit_mem_NP : firstBit ∈ NP := p_in_np firstBit_mem_P

end ComplexityClasses
