import Mathlib.Computability.Encoding
import Mathlib.Computability.TuringMachine.Computable

/-!
# Draft P and NP definitions

These are draft definitions over binary-string decision problems, following the
formal-conjectures model and the polynomial-time TM2 interface in Mathlib.
The complexity conjecture is not stated here. The small languages and verifier
below illustrate the data model. Constant-language witnesses are included;
`P ⊆ NP` remains open.

Open witness goals (not asserted as theorems here):
- `P_subset_NP`: build a verifier from an arbitrary polynomial-time decider.
-/

namespace ComplexityTheoryDraft

abbrev DecisionProblem := List Bool → Bool
abbrev DecisionClass := Set DecisionProblem

/-- Polynomial-time computation of a bit-valued function on binary strings. -/
def IsPolyTime (f : DecisionProblem) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime
    (Computability.encodingList Bool).encode
    Computability.encodingBoolBool.encode
    f)

/-- Polynomial-time computation of a verifier on an input-certificate pair. -/
def IsPolyTimeVerifier (R : (List Bool × List Bool) → Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime
    (Computability.encodingProd
      (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
    Computability.encodingBoolBool.encode
    R)

/-- P: binary languages decidable by a deterministic polynomial-time TM2 machine. -/
def P : DecisionClass := { L | IsPolyTime L }

/-- NP: polynomially bounded binary certificates checked by a polynomial-time verifier. -/
def NP : DecisionClass :=
  { L | ∃ p : Polynomial ℕ, ∃ R : (List Bool × List Bool) → Bool,
      IsPolyTimeVerifier R ∧
      ∀ x, L x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true }

/-- Polynomial-time many-one reducibility on binary decision problems. -/
def IsPolyTimeStringFunction (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime
    (Computability.encodingList Bool).encode
    (Computability.encodingList Bool).encode
    f)

def PolyTimeManyOneReduces (A B : DecisionProblem) : Prop :=
  ∃ f : List Bool → List Bool,
    IsPolyTimeStringFunction f ∧
    ∀ x, A x = true ↔ B (f x) = true

def emptyLanguage : DecisionProblem := fun _ => false
def universalLanguage : DecisionProblem := fun _ => true

def alwaysAcceptVerifier : (List Bool × List Bool) → Bool := fun _ => true

open Turing.TM2.Stmt

abbrev ExtensionPhase := Bool

def extendAlphabet (tm : Turing.FinTM2) : tm.K ⊕ Bool → Type
  | .inl k => tm.Γ k
  | .inr _ => Unit

def extendStmt (tm : Turing.FinTM2) :
    Turing.TM2.Stmt tm.Γ tm.Λ tm.σ →
      Turing.TM2.Stmt (extendAlphabet tm) (tm.Λ ⊕ ExtensionPhase) tm.σ
  | .push k f q => .push (.inl k) f (extendStmt tm q)
  | .peek k f q => .peek (.inl k) f (extendStmt tm q)
  | .pop k f q => .pop (.inl k) f (extendStmt tm q)
  | .load f q => .load f (extendStmt tm q)
  | .branch f q₁ q₂ => .branch f (extendStmt tm q₁) (extendStmt tm q₂)
  | .goto f => .goto (fun s => .inl (f s))
  | .halt => .halt

def extendTM (tm : Turing.FinTM2) : Turing.FinTM2 := by
  letI : DecidableEq tm.K := tm.kDecidableEq
  letI : Fintype tm.K := tm.kFin
  letI : Fintype tm.Λ := tm.ΛFin
  letI : Fintype tm.σ := tm.σFin
  letI : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin
  letI : Fintype (extendAlphabet tm (.inl tm.k₀)) := by
    change Fintype (tm.Γ tm.k₀)
    exact tm.Γk₀Fin
  exact {
    K := tm.K ⊕ Bool
    k₀ := .inl tm.k₀
    k₁ := .inl tm.k₁
    Γ := extendAlphabet tm
    Λ := tm.Λ ⊕ ExtensionPhase
    main := .inl tm.main
    σ := tm.σ
    initialState := tm.initialState
    m
      | .inl l => extendStmt tm (tm.m l)
      | .inr _ => .halt
  }

def extendStacks {tm : Turing.FinTM2} (S : ∀ k, List (tm.Γ k)) :
    ∀ k : tm.K ⊕ Bool, List (extendAlphabet tm k)
  | .inl k => S k
  | .inr _ => []

def extendCfg {tm : Turing.FinTM2} (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) :
    Turing.TM2.Cfg (extendAlphabet tm) (tm.Λ ⊕ ExtensionPhase) tm.σ where
  l := c.l.map Sum.inl
  var := c.var
  stk := extendStacks c.stk

private theorem extendStacks_update {tm : Turing.FinTM2}
    (S : ∀ k, List (tm.Γ k)) (k : tm.K) (xs : List (tm.Γ k)) :
    extendStacks (Function.update S k xs) =
      Function.update (extendStacks S) (Sum.inl k) xs := by
  funext i
  cases i with
  | inl j =>
      by_cases h : j = k
      · subst j
        simp [extendStacks, extendAlphabet, Function.update]
      · have h' : (Sum.inl j : tm.K ⊕ Bool) ≠ Sum.inl k := by
          intro heq
          exact h (Sum.inl.inj heq)
        simp [extendStacks, extendAlphabet, Function.update, h, h']
  | inr b => simp [extendStacks, extendAlphabet, Function.update]

theorem extendTM_stepAux (tm : Turing.FinTM2)
    (s : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ)
    (S : ∀ k, List (tm.Γ k)) :
    Turing.TM2.stepAux (extendStmt tm s) v (extendStacks S) =
      extendCfg (Turing.TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih =>
      simpa [extendStmt, Turing.TM2.stepAux, extendCfg, extendAlphabet,
        extendStacks, extendStacks_update] using ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
      simpa [extendStmt, Turing.TM2.stepAux, extendCfg, extendStacks,
        extendAlphabet] using ih (f v (S k).head?) S
  | pop k f q ih =>
      simpa [extendStmt, Turing.TM2.stepAux, extendCfg, extendAlphabet,
        extendStacks, extendStacks_update] using ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
      simpa [extendStmt, Turing.TM2.stepAux, extendCfg, extendStacks,
        extendAlphabet] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      by_cases h : f v = true <;>
        simp [extendStmt, Turing.TM2.stepAux, extendCfg, h, ih₁, ih₂]
  | goto f =>
      rfl
  | halt =>
      rfl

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

private theorem tm2Cfg_ext {K : Type} {Γ : K → Type} {Λ σ : Type}
    {c₁ c₂ : Turing.TM2.Cfg Γ Λ σ}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁ with
  | mk l₁ var₁ stk₁ =>
      cases c₂ with
      | mk l₂ var₂ stk₂ =>
          cases hl
          cases hv
          have hstk : stk₁ = stk₂ := funext hs
          cases hstk
          rfl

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

example : ∀ x, emptyLanguage x = false := by
  intro x
  rfl

example : ∀ x, universalLanguage x = true := by
  intro x
  rfl

example : ∀ x w, alwaysAcceptVerifier (x, w) = true := by
  intro x w
  rfl

end ComplexityTheoryDraft
