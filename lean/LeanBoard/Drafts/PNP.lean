import Mathlib.Computability.Encoding
import Mathlib.Computability.TuringMachine.Computable

/-!
# Draft P and NP definitions

These are draft definitions over binary-string decision problems, following the
formal-conjectures model and the polynomial-time TM2 interface in Mathlib.
The complexity conjecture is not stated here. The small languages and verifier
below illustrate the data model. Constant-language witnesses and `P ⊆ NP` are
proved below; `P ≠ NP` remains open.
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

def embedAlphabet {K' : Type} (tm : Turing.FinTM2) (Γ' : K' → Type) :
    tm.K ⊕ K' → Type
  | .inl k => tm.Γ k
  | .inr k => Γ' k

def embedStmt {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
    (tm : Turing.FinTM2) :
    Turing.TM2.Stmt tm.Γ tm.Λ tm.σ →
      Turing.TM2.Stmt (embedAlphabet tm Γ') (tm.Λ ⊕ Λ') (tm.σ × σ')
  | .push k f q => .push (.inl k) (fun s => f s.1) (embedStmt tm q)
  | .peek k f q =>
      .peek (.inl k) (fun s o => (f s.1 o, s.2)) (embedStmt tm q)
  | .pop k f q =>
      .pop (.inl k) (fun s o => (f s.1 o, s.2)) (embedStmt tm q)
  | .load f q => .load (fun s => (f s.1, s.2)) (embedStmt tm q)
  | .branch f q₁ q₂ =>
      .branch (fun s => f s.1) (embedStmt tm q₁) (embedStmt tm q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .halt

def embedTM {K' : Type} [DecidableEq K'] [Fintype K'] {Γ' : K' → Type}
    {Λ' σ' : Type} [Fintype Λ'] [Fintype σ'] (tm : Turing.FinTM2)
    (k₀' : K') [Fintype (Γ' k₀')] (main' : Λ') (initialState' : σ')
    (prog : Λ' → Turing.TM2.Stmt (embedAlphabet tm Γ') (tm.Λ ⊕ Λ') (tm.σ × σ')) :
    Turing.FinTM2 := by
  letI : DecidableEq tm.K := tm.kDecidableEq
  letI : DecidableEq (tm.K ⊕ K') := inferInstance
  letI : Fintype tm.K := tm.kFin
  letI : Fintype tm.Λ := tm.ΛFin
  letI : Fintype tm.σ := tm.σFin
  letI : Fintype (embedAlphabet tm Γ' (.inr k₀')) := by
    change Fintype (Γ' k₀')
    infer_instance
  exact {
    K := tm.K ⊕ K'
    k₀ := .inr k₀'
    k₁ := .inl tm.k₁
    Γ := embedAlphabet tm Γ'
    Λ := tm.Λ ⊕ Λ'
    main := .inr main'
    σ := tm.σ × σ'
    initialState := (tm.initialState, initialState')
    m
      | .inl l => embedStmt tm (tm.m l)
      | .inr l => prog l
  }

def embedStacks {K' : Type} {Γ' : K' → Type} {tm : Turing.FinTM2}
    (S : ∀ k, List (tm.Γ k)) (T : ∀ k, List (Γ' k)) :
    ∀ k : tm.K ⊕ K', List (embedAlphabet tm Γ' k)
  | .inl k => S k
  | .inr k => T k

def embedCfg {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
    {tm : Turing.FinTM2} (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
    (s' : σ') (T : ∀ k, List (Γ' k)) :
    Turing.TM2.Cfg (embedAlphabet tm Γ') (tm.Λ ⊕ Λ') (tm.σ × σ') where
  l := c.l.map Sum.inl
  var := (c.var, s')
  stk := embedStacks c.stk T

private theorem embedStacks_update_left {K' : Type} [DecidableEq K']
    {Γ' : K' → Type} {tm : Turing.FinTM2} [DecidableEq tm.K]
    [DecidableEq (tm.K ⊕ K')]
    (S : ∀ k, List (tm.Γ k)) (T : ∀ k, List (Γ' k))
    (k : tm.K) (xs : List (tm.Γ k)) :
    embedStacks (Function.update S k xs) T =
      Function.update (embedStacks S T) (Sum.inl k) xs := by
  funext i
  cases i with
  | inl j =>
      by_cases h : j = k
      · subst j
        simp [embedStacks, embedAlphabet, Function.update]
      · have h' : (Sum.inl j : tm.K ⊕ K') ≠ Sum.inl k := by
          intro heq
          exact h (Sum.inl.inj heq)
        simp [embedStacks, embedAlphabet, Function.update, h, h']
  | inr b => simp [embedStacks, embedAlphabet, Function.update]

private theorem embedStacks_update_right {K' : Type} [DecidableEq K']
    {Γ' : K' → Type} {tm : Turing.FinTM2} [DecidableEq tm.K]
    [DecidableEq (tm.K ⊕ K')]
    (S : ∀ k, List (tm.Γ k)) (T : ∀ k, List (Γ' k))
    (k : K') (xs : List (Γ' k)) :
    embedStacks S (Function.update T k xs) =
      Function.update (embedStacks S T) (Sum.inr k) xs := by
  funext i
  cases i with
  | inl j => simp [embedStacks, Function.update] <;> rfl
  | inr j =>
      by_cases h : j = k
      · subst j
        simp [embedStacks, embedAlphabet, Function.update]
      · have h' : (Sum.inr j : tm.K ⊕ K') ≠ Sum.inr k := by
          intro heq
          exact h (Sum.inr.inj heq)
        simp [embedStacks, embedAlphabet, Function.update, h, h']

private theorem update_embedStacks_right {K' : Type} [DecidableEq K']
    {Γ' : K' → Type} {tm : Turing.FinTM2} [DecidableEq tm.K]
    [DecidableEq (tm.K ⊕ K')]
    (S : ∀ k, List (tm.Γ k)) (T : ∀ k, List (Γ' k))
    (k : K') (xs : List (Γ' k)) :
    Function.update (embedStacks S T) (Sum.inr k) xs =
      embedStacks S (Function.update T k xs) := by
  rw [embedStacks_update_right]

theorem embedTM_stepAux {K' : Type} [DecidableEq K'] {Γ' : K' → Type}
    {Λ' σ' : Type} (tm : Turing.FinTM2) [DecidableEq tm.K]
    [DecidableEq (tm.K ⊕ K')]
    (s : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ)
    (s' : σ') (S : ∀ k, List (tm.Γ k)) (T : ∀ k, List (Γ' k)) :
    Turing.TM2.stepAux (embedStmt (Λ' := Λ') (σ' := σ') tm s) (v, s')
        (embedStacks S T) =
      embedCfg (Λ' := Λ') (σ' := σ') (Turing.TM2.stepAux s v S) s' T := by
  induction s generalizing v s' S T with
  | push k f q ih =>
      simpa [embedStmt, Turing.TM2.stepAux, embedCfg, embedAlphabet,
        embedStacks, embedStacks_update_left] using
        ih v s' (Function.update S k (f v :: S k)) T
  | peek k f q ih =>
      simpa [embedStmt, Turing.TM2.stepAux, embedCfg, embedStacks,
        embedAlphabet] using ih (f v (S k).head?) s' S T
  | pop k f q ih =>
      simpa [embedStmt, Turing.TM2.stepAux, embedCfg, embedAlphabet,
        embedStacks, embedStacks_update_left] using
        ih (f v (S k).head?) s' (Function.update S k (S k).tail) T
  | load f q ih =>
      simpa [embedStmt, Turing.TM2.stepAux, embedCfg, embedStacks,
        embedAlphabet] using ih (f v) s' S T
  | branch f q₁ q₂ ih₁ ih₂ =>
      by_cases h : f v = true <;>
        simp [embedStmt, Turing.TM2.stepAux, embedCfg, h, ih₁, ih₂]
  | goto f =>
      rfl
  | halt =>
      rfl

theorem embedTM_step {K' : Type} [DecidableEq K'] [Fintype K']
    {Γ' : K' → Type} {Λ' σ' : Type} [Fintype Λ'] [Fintype σ']
    (tm : Turing.FinTM2) (k₀' : K')
    [Fintype (Γ' k₀')] (main' : Λ') (initialState' : σ')
    (prog : Λ' → Turing.TM2.Stmt (embedAlphabet tm Γ')
      (tm.Λ ⊕ Λ') (tm.σ × σ'))
    (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) (s' : σ')
    (T : ∀ k, List (Γ' k)) :
    Turing.FinTM2.step (embedTM tm k₀' main' initialState' prog)
        (embedCfg (Λ' := Λ') (σ' := σ') c s' T) =
      (Turing.FinTM2.step tm c).map
        (fun c' => embedCfg (Λ' := Λ') (σ' := σ') c' s' T) := by
  letI : DecidableEq tm.K := tm.kDecidableEq
  letI : DecidableEq (tm.K ⊕ K') :=
    (embedTM tm k₀' main' initialState' prog).kDecidableEq
  cases c with
  | mk l v S =>
      cases l with
      | none => rfl
      | some l =>
          simp only [Turing.FinTM2.step, Turing.TM2.step, embedCfg, Option.map, embedTM]
          apply congrArg some
          simpa [embedCfg, Option.map] using
            (embedTM_stepAux (Λ' := Λ') (σ' := σ') tm (tm.m l) v s' S T)

private theorem iterate_bind_map {α β : Type} (f : α → Option α)
    (g : β → Option β) (e : α → β)
    (hstep : ∀ a, g (e a) = Option.map e (f a)) :
    ∀ n x, (flip bind g)^[n] (Option.map e x) =
      Option.map e ((flip bind f)^[n] x) := by
  have hmap (x : Option α) :
      (flip bind g) (Option.map e x) =
        Option.map e ((flip bind f) x) := by
    cases x with
    | none => rfl
    | some a =>
        change g (e a) = Option.map e (f a)
        exact hstep a
  intro n
  induction n with
  | zero =>
      intro x
      rfl
  | succ n ih =>
      intro x
      calc
        (flip bind g)^[n.succ] (Option.map e x) =
            (flip bind g) ((flip bind g)^[n] (Option.map e x)) := by
              rw [Function.iterate_succ_apply']
        _ = (flip bind g) (Option.map e ((flip bind f)^[n] x)) := by
              rw [ih]
        _ = Option.map e ((flip bind f) ((flip bind f)^[n] x)) :=
              hmap _
        _ = Option.map e ((flip bind f)^[n.succ] x) := by
              exact congrArg (Option.map e)
                (Function.iterate_succ_apply' (flip bind f) n x).symm

def embedTM_evalsToInTime {K' : Type} [DecidableEq K'] [Fintype K']
    {Γ' : K' → Type} {Λ' σ' : Type} [Fintype Λ'] [Fintype σ']
    (tm : Turing.FinTM2) (k₀' : K') [Fintype (Γ' k₀')] (main' : Λ')
    (initialState' : σ')
    (prog : Λ' → Turing.TM2.Stmt (embedAlphabet tm Γ')
      (tm.Λ ⊕ Λ') (tm.σ × σ'))
    (s' : σ') (T : ∀ k, List (Γ' k))
    {a : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ}
    {b : Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)} {m : ℕ}
    (h : StateTransition.EvalsToInTime (Turing.FinTM2.step tm) a b m) :
    StateTransition.EvalsToInTime
      (Turing.FinTM2.step (embedTM tm k₀' main' initialState' prog))
      (embedCfg (Λ' := Λ') (σ' := σ') a s' T)
      (Option.map (fun c' => embedCfg (Λ' := Λ') (σ' := σ') c' s' T) b)
      m := by
  let e : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ →
      Turing.TM2.Cfg (embedAlphabet tm Γ') (tm.Λ ⊕ Λ') (tm.σ × σ') :=
    fun c => embedCfg (Λ' := Λ') (σ' := σ') c s' T
  have hstep (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) :
      Turing.FinTM2.step (embedTM tm k₀' main' initialState' prog) (e c) =
        Option.map e (Turing.FinTM2.step tm c) := by
    exact embedTM_step tm k₀' main' initialState' prog c s' T
  refine ⟨⟨h.toEvalsTo.steps, ?_⟩, h.steps_le_m⟩
  have hiter := iterate_bind_map (Turing.FinTM2.step tm)
    (Turing.FinTM2.step (embedTM tm k₀' main' initialState' prog))
    e hstep h.toEvalsTo.steps (some a)
  rw [h.toEvalsTo.evals_in_steps] at hiter
  change (flip bind (Turing.FinTM2.step
      (embedTM tm k₀' main' initialState' prog)))^[h.toEvalsTo.steps]
      (some (embedCfg (Λ' := Λ') (σ' := σ') a s' T)) =
    Option.map (fun c' => embedCfg (Λ' := Λ') (σ' := σ') c' s' T) b at hiter
  exact hiter

inductive PairPhase
  | moveLeft
  | discardRight
  | restore
  deriving DecidableEq, Fintype

def pairStackAlphabet : Bool → Type
  | false => Bool ⊕ Bool
  | true => Bool

def pairSymbolIsLeft : Option (Bool ⊕ Bool) → Bool
  | some (.inl _) => true
  | _ => false

def pairSymbolIsRight : Option (Bool ⊕ Bool) → Bool
  | some (.inr _) => true
  | _ => false

def pairPhaseAfterLeft (w : List Bool) : PairPhase :=
  if w.isEmpty then .restore else .discardRight

def pairProgram (tm : Turing.FinTM2) (inputAlphabet : tm.Γ tm.k₀ ≃ Bool) :
    PairPhase → Turing.TM2.Stmt (embedAlphabet tm pairStackAlphabet)
      (tm.Λ ⊕ PairPhase) (tm.σ × Option (Bool ⊕ Bool))
  | .moveLeft =>
      .peek (.inr false) (fun s o => (s.1, o)) <|
        .branch (fun s => pairSymbolIsLeft s.2)
          (.pop (.inr false) (fun s o => (s.1, o)) <|
            .push (.inr true)
              (fun s => match s.2 with
                | some (.inl b) => b
                | _ => false)
              (.goto (fun _ => .inr .moveLeft)))
          (.branch (fun s => pairSymbolIsRight s.2)
            (.goto (fun _ => .inr .discardRight))
            (.goto (fun _ => .inr .restore)))
  | .discardRight =>
      .pop (.inr false) (fun s o => (s.1, o)) <|
        .branch (fun s => s.2.isSome)
          (.goto (fun _ => .inr .discardRight))
          (.goto (fun _ => .inr .restore))
  | .restore =>
      .pop (.inr true) (fun s o => (s.1, o.map Sum.inl)) <|
        .branch (fun s => s.2.isSome)
          (.push (.inl tm.k₀)
            (fun s => match s.2 with
              | some (.inl b) => inputAlphabet.invFun b
              | _ => inputAlphabet.invFun false)
            (.goto (fun _ => .inr .restore)))
          (.load (fun s => (s.1, none))
            (.goto (fun s => .inl tm.main)))

def pairTM (tm : Turing.FinTM2) (inputAlphabet : tm.Γ tm.k₀ ≃ Bool) :
    Turing.FinTM2 := by
  letI : Fintype (pairStackAlphabet false) := by
    change Fintype (Bool ⊕ Bool)
    infer_instance
  exact embedTM tm false PairPhase.moveLeft none (pairProgram tm inputAlphabet)

def pairExtraStacks (input : List (Bool ⊕ Bool)) (aux : List Bool) :
    ∀ k : Bool, List (pairStackAlphabet k)
  | false => input
  | true => aux

private theorem pairStacks_moveLeft {tm : Turing.FinTM2}
    [DecidableEq tm.K] [DecidableEq (tm.K ⊕ Bool)]
    (S : ∀ k, List (tm.Γ k)) (rest : List (Bool ⊕ Bool))
    (aux : List Bool) (b : Bool) :
    Function.update
        (Function.update
          (embedStacks (Γ' := pairStackAlphabet) S
            (pairExtraStacks (Sum.inl b :: rest) aux))
          (Sum.inr false) rest)
        (Sum.inr true) (b :: aux) =
      embedStacks (Γ' := pairStackAlphabet) S (pairExtraStacks rest (b :: aux)) := by
  funext i
  cases i with
  | inl k =>
      simp [embedStacks, pairExtraStacks, Function.update]
      rfl
  | inr k =>
      cases k <;> simp [embedStacks, pairExtraStacks, pairStackAlphabet,
        Function.update] <;> rfl

def pairCfg {tm : Turing.FinTM2} (inputAlphabet : tm.Γ tm.k₀ ≃ Bool)
    (phase : PairPhase) (s : tm.σ)
    (remembered : Option (Bool ⊕ Bool)) (S : ∀ k, List (tm.Γ k))
    (input : List (Bool ⊕ Bool)) (aux : List Bool) :
    (pairTM tm inputAlphabet).Cfg where
  l := some (.inr phase)
  var := (s, remembered)
  stk := embedStacks S (pairExtraStacks input aux)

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

private def evalsToInTimeOneStep {α : Type} (f : α → Option α) (a b : α)
    (h : f a = some b) : StateTransition.EvalsToInTime f a (some b) 1 := by
  refine ⟨⟨1, ?_⟩, by simp⟩
  change f a = some b
  exact h

def pairMoveLeftRun (tm : Turing.FinTM2)
    (inputAlphabet : tm.Γ tm.k₀ ≃ Bool) (x w : List Bool)
    (s : tm.σ) (remembered : Option (Bool ⊕ Bool))
    (S : ∀ k, List (tm.Γ k)) (aux : List Bool) :
    StateTransition.EvalsToInTime (Turing.FinTM2.step (pairTM tm inputAlphabet))
      (pairCfg inputAlphabet .moveLeft s remembered S (x.map Sum.inl ++ w.map Sum.inr) aux)
      (some (pairCfg inputAlphabet (pairPhaseAfterLeft w) s (w.head?.map Sum.inr) S
        (w.map Sum.inr) (x.reverse ++ aux)))
      (x.length + 1) := by
  letI : DecidableEq tm.K := tm.kDecidableEq
  letI : DecidableEq (tm.K ⊕ Bool) := (pairTM tm inputAlphabet).kDecidableEq
  induction x generalizing remembered aux with
  | nil =>
      cases w with
      | nil =>
          apply evalsToInTimeOneStep
          simp [pairTM, pairProgram, pairCfg, pairExtraStacks, pairPhaseAfterLeft,
            embedTM, embedAlphabet, embedStacks, pairStackAlphabet,
            pairSymbolIsLeft, pairSymbolIsRight,
            Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux]
          rfl
      | cons b w =>
          apply evalsToInTimeOneStep
          simp [pairTM, pairProgram, pairCfg, pairExtraStacks, pairPhaseAfterLeft,
            embedTM, embedAlphabet, embedStacks, pairStackAlphabet,
            pairSymbolIsLeft, pairSymbolIsRight,
            Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux]
          rfl
  | cons b x ih =>
      let next := pairCfg inputAlphabet .moveLeft s (some (.inl b)) S
        (x.map Sum.inl ++ w.map Sum.inr) (b :: aux)
      have hfirst :
          StateTransition.EvalsToInTime
            (Turing.FinTM2.step (pairTM tm inputAlphabet))
            (pairCfg inputAlphabet .moveLeft s remembered S
              ((b :: x).map Sum.inl ++ w.map Sum.inr) aux)
            (some next) 1 := by
        apply evalsToInTimeOneStep
        simp [next, pairTM, pairProgram, pairCfg, pairExtraStacks,
        embedTM, embedAlphabet, embedStacks, pairStackAlphabet,
        pairSymbolIsLeft, pairSymbolIsRight, pairStacks_moveLeft,
        Function.update, Turing.FinTM2.step, Turing.TM2.step,
          Turing.TM2.stepAux]
        apply congrArg some
        apply tm2Cfg_ext
        · rfl
        · rfl
        · intro k
          cases k with
          | inl k => simp [embedStacks, Function.update] <;> rfl
          | inr k =>
              cases k with
              | false =>
                  exact congrArg (fun t => t (Sum.inr false))
                    (pairStacks_moveLeft S
                      (List.map Sum.inl x ++ List.map Sum.inr w) aux b)
              | true => simp [embedStacks, pairExtraStacks, Function.update] <;> rfl
      have hrest := ih (some (.inl b)) (b :: aux)
      have htrans := StateTransition.EvalsToInTime.trans
        (Turing.FinTM2.step (pairTM tm inputAlphabet)) 1 (x.length + 1)
        (pairCfg inputAlphabet .moveLeft s remembered S
          ((b :: x).map Sum.inl ++ w.map Sum.inr) aux)
        (pairCfg inputAlphabet .moveLeft s (some (.inl b)) S
          (x.map Sum.inl ++ w.map Sum.inr) (b :: aux))
        (some (pairCfg inputAlphabet (pairPhaseAfterLeft w) s (w.head?.map Sum.inr) S
          (w.map Sum.inr) (x.reverse ++ (b :: aux))))
        hfirst hrest
      simpa [next, List.reverse_cons, List.append_assoc, Nat.add_assoc] using htrans

private theorem pairStacks_discardRight {tm : Turing.FinTM2}
    [DecidableEq tm.K] [DecidableEq (tm.K ⊕ Bool)]
    (S : ∀ k, List (tm.Γ k)) (rest : List (Bool ⊕ Bool))
    (aux : List Bool) (b : Bool) :
    Function.update
        (embedStacks (Γ' := pairStackAlphabet) S
          (pairExtraStacks (Sum.inr b :: rest) aux))
        (Sum.inr false) rest =
      embedStacks (Γ' := pairStackAlphabet) S (pairExtraStacks rest aux) := by
  funext i
  cases i with
  | inl k =>
      simp [embedStacks, pairExtraStacks, Function.update] <;> rfl
  | inr k =>
      cases k <;> simp [embedStacks, pairExtraStacks, Function.update] <;> rfl

private theorem pairStacks_emptyRight {tm : Turing.FinTM2}
    [DecidableEq tm.K] [DecidableEq (tm.K ⊕ Bool)]
    (S : ∀ k, List (tm.Γ k)) (aux : List Bool) :
    Function.update
        (embedStacks (Γ' := pairStackAlphabet) S (pairExtraStacks [] aux))
        (Sum.inr false) [] =
      embedStacks (Γ' := pairStackAlphabet) S (pairExtraStacks [] aux) := by
  funext i
  cases i with
  | inl k => simp [embedStacks, pairExtraStacks, Function.update] <;> rfl
  | inr k => cases k <;> simp [embedStacks, pairExtraStacks, Function.update] <;> rfl

def pairDiscardRightRun (tm : Turing.FinTM2)
    (inputAlphabet : tm.Γ tm.k₀ ≃ Bool) (w : List Bool)
    (s : tm.σ) (remembered : Option (Bool ⊕ Bool))
    (S : ∀ k, List (tm.Γ k)) (aux : List Bool) :
    StateTransition.EvalsToInTime (Turing.FinTM2.step (pairTM tm inputAlphabet))
      (pairCfg inputAlphabet .discardRight s remembered S (w.map Sum.inr) aux)
      (some (pairCfg inputAlphabet .restore s none S [] aux))
      (w.length + 1) := by
  letI : DecidableEq tm.K := tm.kDecidableEq
  letI : DecidableEq (tm.K ⊕ Bool) := (pairTM tm inputAlphabet).kDecidableEq
  induction w generalizing remembered with
  | nil =>
      apply evalsToInTimeOneStep
      simp [pairTM, pairProgram, pairCfg, pairExtraStacks,
        embedTM, embedAlphabet, embedStacks, pairStackAlphabet,
        Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux]
      apply congrArg some
      apply tm2Cfg_ext
      · rfl
      · rfl
      · intro k
        cases k with
        | inl k => simp [embedStacks, Function.update] <;> rfl
        | inr k =>
            cases k with
            | false =>
                exact congrArg (fun t => t (Sum.inr false))
                  (pairStacks_emptyRight S aux)
            | true => simp [embedStacks, pairExtraStacks, Function.update] <;> rfl
  | cons b w ih =>
      let next := pairCfg inputAlphabet .discardRight s (some (.inr b)) S
        (w.map Sum.inr) aux
      have hfirst :
          StateTransition.EvalsToInTime
            (Turing.FinTM2.step (pairTM tm inputAlphabet))
            (pairCfg inputAlphabet .discardRight s remembered S
              ((b :: w).map Sum.inr) aux)
            (some next) 1 := by
        apply evalsToInTimeOneStep
        simp [next, pairTM, pairProgram, pairCfg, pairExtraStacks,
          embedTM, embedAlphabet, embedStacks, pairStackAlphabet,
          pairStacks_discardRight, Function.update,
          Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux]
        apply congrArg some
        apply tm2Cfg_ext
        · rfl
        · rfl
        · intro k
          cases k with
          | inl k => simp [embedStacks, Function.update] <;> rfl
          | inr k =>
              cases k with
              | false =>
                  exact congrArg (fun t => t (Sum.inr false))
                    (pairStacks_discardRight S (List.map Sum.inr w) aux b)
              | true => simp [embedStacks, pairExtraStacks, Function.update] <;> rfl
      have hrest := ih (some (.inr b))
      have htrans := StateTransition.EvalsToInTime.trans
        (Turing.FinTM2.step (pairTM tm inputAlphabet)) 1 (w.length + 1)
        (pairCfg inputAlphabet .discardRight s remembered S
          ((b :: w).map Sum.inr) aux)
        (pairCfg inputAlphabet .discardRight s (some (.inr b)) S
          (w.map Sum.inr) aux)
        (some (pairCfg inputAlphabet .restore s none S [] aux))
        hfirst hrest
      simpa [next, List.length] using htrans

private theorem pairStacks_restore {tm : Turing.FinTM2}
    [DecidableEq tm.K] [DecidableEq (tm.K ⊕ Bool)]
    (S : ∀ k, List (tm.Γ k)) (aux : List Bool) (b : Bool)
    (symbol : tm.Γ tm.k₀) :
    Function.update
        (Function.update
          (embedStacks (Γ' := pairStackAlphabet) S
            (pairExtraStacks [] (b :: aux)))
          (Sum.inr true) aux)
        (Sum.inl tm.k₀) (symbol :: S tm.k₀) =
      embedStacks (Γ' := pairStackAlphabet)
        (Function.update S tm.k₀ (symbol :: S tm.k₀))
        (pairExtraStacks [] aux) := by
  funext i
  cases i with
  | inl k =>
      by_cases h : k = tm.k₀
      · subst k
        simp [embedStacks, Function.update] <;> rfl
      · have h' : (Sum.inl k : tm.K ⊕ Bool) ≠ Sum.inl tm.k₀ := by
          intro heq
          exact h (Sum.inl.inj heq)
        simp [embedStacks, Function.update, h, h'] <;> rfl
  | inr k =>
      cases k <;> simp [embedStacks, pairExtraStacks, Function.update] <;> rfl

def pairRestoreRun (tm : Turing.FinTM2)
    (inputAlphabet : tm.Γ tm.k₀ ≃ Bool) (aux : List Bool)
    (s : tm.σ) (remembered : Option (Bool ⊕ Bool))
    (S : ∀ k, List (tm.Γ k)) :
    StateTransition.EvalsToInTime (Turing.FinTM2.step (pairTM tm inputAlphabet))
      (pairCfg inputAlphabet .restore s remembered S [] aux)
      (some (embedCfg (Λ' := PairPhase) (σ' := Option (Bool ⊕ Bool))
        ({ l := some tm.main
           var := s
           stk := Function.update S tm.k₀
             (List.map inputAlphabet.invFun aux.reverse ++ S tm.k₀) })
        none (pairExtraStacks [] [])))
      (aux.length + 1) := by
  letI : DecidableEq tm.K := tm.kDecidableEq
  letI : DecidableEq (tm.K ⊕ Bool) := (pairTM tm inputAlphabet).kDecidableEq
  induction aux generalizing remembered S with
  | nil =>
      apply evalsToInTimeOneStep
      simp [pairTM, pairProgram, pairCfg, pairExtraStacks,
        embedTM, embedAlphabet, embedStacks, pairStackAlphabet,
        Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
        Function.update]
      apply congrArg some
      apply tm2Cfg_ext
      · rfl
      · rfl
      · intro k
        cases k with
        | inl k => simp [embedStacks, Function.update] <;> rfl
        | inr k =>
            cases k <;> simp [embedStacks, pairExtraStacks, Function.update] <;> rfl
  | cons b aux ih =>
      let nextStacks := Function.update S tm.k₀
        (inputAlphabet.invFun b :: S tm.k₀)
      let next := pairCfg inputAlphabet .restore s (some (.inl b))
        nextStacks [] aux
      have hfirst :
          StateTransition.EvalsToInTime
            (Turing.FinTM2.step (pairTM tm inputAlphabet))
            (pairCfg inputAlphabet .restore s remembered S [] (b :: aux))
            (some next) 1 := by
        apply evalsToInTimeOneStep
        simp [next, nextStacks, pairTM, pairProgram, pairCfg, pairExtraStacks,
          embedTM, embedAlphabet, embedStacks, pairStackAlphabet,
          pairStacks_restore, Function.update,
          Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux]
        apply congrArg some
        apply tm2Cfg_ext
        · rfl
        · rfl
        · intro k
          cases k with
          | inl k =>
              by_cases h : k = tm.k₀
              · subst k
                simp [embedStacks, Function.update] <;> rfl
              · simp [embedStacks, Function.update, h] <;> rfl
          | inr k =>
              cases k <;> simp [embedStacks, pairExtraStacks, Function.update] <;> rfl
      have hrest := ih (some (.inl b)) nextStacks
      have htrans := StateTransition.EvalsToInTime.trans
        (Turing.FinTM2.step (pairTM tm inputAlphabet)) 1 (aux.length + 1)
        (pairCfg inputAlphabet .restore s remembered S [] (b :: aux))
        (pairCfg inputAlphabet .restore s (some (.inl b)) nextStacks [] aux)
        (some (embedCfg (Λ' := PairPhase) (σ' := Option (Bool ⊕ Bool))
          ({ l := some tm.main
             var := s
             stk := Function.update nextStacks tm.k₀
               (List.map inputAlphabet.invFun aux.reverse ++ nextStacks tm.k₀) })
          none (pairExtraStacks [] [])))
        hfirst hrest
      simpa [next, nextStacks, List.length, List.reverse_cons, List.map_append,
        Function.update] using htrans

/-- Runs the pair wrapper from its encoded input to the embedded initial configuration. -/
def pairWrapperRun (tm : Turing.FinTM2)
    (inputAlphabet : tm.Γ tm.k₀ ≃ Bool) (x w : List Bool) :
    StateTransition.EvalsToInTime (Turing.FinTM2.step (pairTM tm inputAlphabet))
      (Turing.initList (pairTM tm inputAlphabet)
        (x.map Sum.inl ++ w.map Sum.inr))
      (some (embedCfg (Λ' := PairPhase) (σ' := Option (Bool ⊕ Bool))
        (Turing.initList tm (x.map inputAlphabet.invFun)) none
        (pairExtraStacks [] [])))
      (2 * (x.length + w.length) + 3) := by
  let emptyStacks : ∀ k, List (tm.Γ k) := fun _ => []
  have hstart :
      Turing.initList (pairTM tm inputAlphabet)
        (x.map Sum.inl ++ w.map Sum.inr) =
      pairCfg inputAlphabet .moveLeft tm.initialState none emptyStacks
        (x.map Sum.inl ++ w.map Sum.inr) [] := by
    apply tm2Cfg_ext
    · rfl
    · rfl
    · intro k
      cases k with
      | inl k =>
          simp [Turing.initList, pairTM, pairCfg, pairExtraStacks,
            embedTM, embedAlphabet, embedStacks, emptyStacks]
      | inr k =>
          cases k <;>
            simp [Turing.initList, pairTM, pairCfg, pairExtraStacks,
              embedTM, embedAlphabet, embedStacks, pairStackAlphabet,
              emptyStacks] <;> rfl
  have hcore :
      ({ l := some tm.main
         var := tm.initialState
         stk := Function.update emptyStacks tm.k₀
           (List.map inputAlphabet.invFun x ++ emptyStacks tm.k₀) } :
        Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) =
      Turing.initList tm (x.map inputAlphabet.invFun) := by
    apply tm2Cfg_ext
    · rfl
    · rfl
    · intro k
      by_cases hk : k = tm.k₀
      · subst k
        simp [Turing.initList, Function.update, emptyStacks]
      · simp [Turing.initList, Function.update, emptyStacks, hk]
  have hfinish :
      ((some (embedCfg (Λ' := PairPhase) (σ' := Option (Bool ⊕ Bool))
        ({ l := some tm.main
           var := tm.initialState
           stk := Function.update emptyStacks tm.k₀
             (List.map inputAlphabet.invFun (x.reverse.reverse) ++
               emptyStacks tm.k₀) } : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
          none (pairExtraStacks [] []))) : Option (pairTM tm inputAlphabet).Cfg) =
      ((some (embedCfg (Λ' := PairPhase) (σ' := Option (Bool ⊕ Bool))
        (Turing.initList tm (x.map inputAlphabet.invFun)) none
        (pairExtraStacks [] []))) : Option (pairTM tm inputAlphabet).Cfg) := by
    apply congrArg some
    apply tm2Cfg_ext
    · rfl
    · rfl
    · intro k
      cases k with
      | inl k =>
          have hk := congrArg (fun c => c.stk k) hcore
          change Function.update emptyStacks tm.k₀
              (List.map inputAlphabet.invFun (x.reverse.reverse) ++ emptyStacks tm.k₀) k =
            (Turing.initList tm (x.map inputAlphabet.invFun)).stk k
          simpa [emptyStacks, List.reverse_reverse] using hk
      | inr k =>
          cases k <;>
            simp [embedCfg, embedStacks, pairExtraStacks, emptyStacks] <;> rfl
  have hleft := pairMoveLeftRun tm inputAlphabet x w tm.initialState none
    emptyStacks []
  cases w with
  | nil =>
      have hright : StateTransition.EvalsToInTime
          (Turing.FinTM2.step (pairTM tm inputAlphabet))
          (pairCfg inputAlphabet .restore tm.initialState none emptyStacks [] x.reverse)
          (some (embedCfg (Λ' := PairPhase) (σ' := Option (Bool ⊕ Bool))
            ({ l := some tm.main
               var := tm.initialState
               stk := Function.update emptyStacks tm.k₀
                 (List.map inputAlphabet.invFun (x.reverse.reverse) ++
                   emptyStacks tm.k₀) } : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
            none (pairExtraStacks [] [])))
          (x.length + 1) := by
        simpa [List.length_reverse] using
          pairRestoreRun tm inputAlphabet x.reverse tm.initialState none emptyStacks
      have hjoined := StateTransition.EvalsToInTime.trans
        (Turing.FinTM2.step (pairTM tm inputAlphabet))
        (x.length + 1) (x.length + 1)
        (pairCfg inputAlphabet .moveLeft tm.initialState none emptyStacks
          (x.map Sum.inl) [])
        (pairCfg inputAlphabet .restore tm.initialState none emptyStacks []
          x.reverse)
        (some (embedCfg (Λ' := PairPhase) (σ' := Option (Bool ⊕ Bool))
          ({ l := some tm.main
             var := tm.initialState
             stk := Function.update emptyStacks tm.k₀
               (List.map inputAlphabet.invFun (x.reverse.reverse) ++
                 emptyStacks tm.k₀) } : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
            none (pairExtraStacks [] [])))
        (by simpa [pairPhaseAfterLeft] using hleft) hright
      refine ⟨⟨hjoined.toEvalsTo.steps, ?_⟩, ?_⟩
      · rw [hstart, ← hfinish]
        simpa [List.map] using hjoined.toEvalsTo.evals_in_steps
      · have hbound := hjoined.steps_le_m
        exact hbound.trans (by omega)
  | cons b w =>
      have hmiddle := pairDiscardRightRun tm inputAlphabet (b :: w)
        tm.initialState (some (.inr b)) emptyStacks x.reverse
      have hright : StateTransition.EvalsToInTime
          (Turing.FinTM2.step (pairTM tm inputAlphabet))
          (pairCfg inputAlphabet .restore tm.initialState none emptyStacks [] x.reverse)
          (some (embedCfg (Λ' := PairPhase) (σ' := Option (Bool ⊕ Bool))
            ({ l := some tm.main
               var := tm.initialState
               stk := Function.update emptyStacks tm.k₀
                 (List.map inputAlphabet.invFun (x.reverse.reverse) ++
                   emptyStacks tm.k₀) } : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
            none (pairExtraStacks [] [])))
          (x.length + 1) := by
        simpa [List.length_reverse] using
          pairRestoreRun tm inputAlphabet x.reverse tm.initialState none emptyStacks
      have hjoined := StateTransition.EvalsToInTime.trans
        (Turing.FinTM2.step (pairTM tm inputAlphabet))
        (x.length + 1) ((b :: w).length + 1)
        (pairCfg inputAlphabet .moveLeft tm.initialState none emptyStacks
          (x.map Sum.inl ++ (b :: w).map Sum.inr) [])
        (pairCfg inputAlphabet .discardRight tm.initialState
          (some (.inr b)) emptyStacks ((b :: w).map Sum.inr) x.reverse)
        (some (pairCfg inputAlphabet .restore tm.initialState none emptyStacks []
          x.reverse))
        (by simpa [pairPhaseAfterLeft] using hleft) hmiddle
      have hjoined := StateTransition.EvalsToInTime.trans
        (Turing.FinTM2.step (pairTM tm inputAlphabet))
        ((b :: w).length + 1 + (x.length + 1)) (x.length + 1)
        (pairCfg inputAlphabet .moveLeft tm.initialState none emptyStacks
          (x.map Sum.inl ++ (b :: w).map Sum.inr) [])
        (pairCfg inputAlphabet .restore tm.initialState none emptyStacks []
          x.reverse)
        (some (embedCfg (Λ' := PairPhase) (σ' := Option (Bool ⊕ Bool))
          ({ l := some tm.main
             var := tm.initialState
             stk := Function.update emptyStacks tm.k₀
               (List.map inputAlphabet.invFun (x.reverse.reverse) ++
                 emptyStacks tm.k₀) } : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
            none (pairExtraStacks [] [])))
        hjoined hright
      refine ⟨⟨hjoined.toEvalsTo.steps, ?_⟩, ?_⟩
      · rw [hstart, ← hfinish]
        exact hjoined.toEvalsTo.evals_in_steps
      · have hbound := hjoined.steps_le_m
        simp only [List.length] at hbound ⊢
        omega

private theorem polynomialNatEval_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b hab
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      gcongr

private theorem pairEmbed_haltList (tm : Turing.FinTM2)
    (inputAlphabet : tm.Γ tm.k₀ ≃ Bool) (out : List (tm.Γ tm.k₁)) :
    embedCfg (Λ' := PairPhase) (σ' := Option (Bool ⊕ Bool))
        (Turing.haltList tm out) none (pairExtraStacks [] []) =
      Turing.haltList (pairTM tm inputAlphabet) out := by
  letI : DecidableEq tm.K := tm.kDecidableEq
  letI : DecidableEq (tm.K ⊕ Bool) := (pairTM tm inputAlphabet).kDecidableEq
  apply tm2Cfg_ext
  · rfl
  · rfl
  · intro k
    cases k with
    | inl k =>
        by_cases hk : k = tm.k₁
        · subst k
          simp [Turing.haltList, embedCfg, embedStacks, pairTM, embedTM] <;> rfl
        · have hk' : (Sum.inl k : tm.K ⊕ Bool) ≠ Sum.inl tm.k₁ := by
            intro heq
            exact hk (Sum.inl.inj heq)
          simp [Turing.haltList, embedCfg, embedStacks, pairTM, embedTM, hk, hk'] <;> rfl
    | inr k =>
        cases k <;>
          simp [Turing.haltList, embedCfg, embedStacks, pairExtraStacks,
            pairTM, embedTM] <;> rfl

def pairTM_outputsInTime (tm : Turing.FinTM2)
    (inputAlphabet : tm.Γ tm.k₀ ≃ Bool) (x w : List Bool)
    (out : List (tm.Γ tm.k₁)) {m : ℕ}
    (h : Turing.TM2OutputsInTime tm (x.map inputAlphabet.invFun) (some out) m) :
    Turing.TM2OutputsInTime (pairTM tm inputAlphabet)
      (x.map Sum.inl ++ w.map Sum.inr) (some out)
      (2 * (x.length + w.length) + 3 + m) := by
  let extraStacks := pairExtraStacks [] []
  letI : Fintype (pairStackAlphabet false) := by
    change Fintype (Bool ⊕ Bool)
    infer_instance
  let pairInput : List ((pairTM tm inputAlphabet).Γ (pairTM tm inputAlphabet).k₀) := by
    change List (Bool ⊕ Bool)
    exact x.map Sum.inl ++ w.map Sum.inr
  have hpre := pairWrapperRun tm inputAlphabet x w
  have hpre' : StateTransition.EvalsToInTime (Turing.FinTM2.step (pairTM tm inputAlphabet))
      (Turing.initList (pairTM tm inputAlphabet) pairInput)
      (some (embedCfg (Λ' := PairPhase) (σ' := Option (Bool ⊕ Bool))
        (Turing.initList tm (x.map inputAlphabet.invFun)) none extraStacks))
      (2 * (x.length + w.length) + 3) := by
    exact hpre
  have hsim := embedTM_evalsToInTime tm false PairPhase.moveLeft none
    (pairProgram tm inputAlphabet) none extraStacks h
  have hsim' :
      StateTransition.EvalsToInTime (Turing.FinTM2.step (pairTM tm inputAlphabet))
        (embedCfg (Λ' := PairPhase) (σ' := Option (Bool ⊕ Bool))
          (Turing.initList tm (x.map inputAlphabet.invFun)) none extraStacks)
        (Option.map (fun c => embedCfg (Λ' := PairPhase) (σ' := Option (Bool ⊕ Bool))
          c none extraStacks) (some (Turing.haltList tm out))) m := by
    convert hsim using 1 <;> rfl
  have hjoined := StateTransition.EvalsToInTime.trans
    (Turing.FinTM2.step (pairTM tm inputAlphabet))
    (2 * (x.length + w.length) + 3) m
    (Turing.initList (pairTM tm inputAlphabet) pairInput)
    (embedCfg (Λ' := PairPhase) (σ' := Option (Bool ⊕ Bool))
      (Turing.initList tm (x.map inputAlphabet.invFun)) none extraStacks)
    (Option.map (fun c => embedCfg (Λ' := PairPhase) (σ' := Option (Bool ⊕ Bool))
      c none extraStacks) (some (Turing.haltList tm out)))
    hpre' hsim'
  have hfinish :
      Option.map (fun c => embedCfg (Λ' := PairPhase) (σ' := Option (Bool ⊕ Bool))
        c none extraStacks) (some (Turing.haltList tm out)) =
      Option.map (Turing.haltList (pairTM tm inputAlphabet)) (some out) := by
    simp only [Option.map]
    exact congrArg some (pairEmbed_haltList tm inputAlphabet out)
  refine ⟨⟨hjoined.toEvalsTo.steps, ?_⟩, ?_⟩
  · rw [← hfinish]
    exact hjoined.toEvalsTo.evals_in_steps
  · simpa [Nat.add_comm] using hjoined.steps_le_m

set_option backward.isDefEq.respectTransparency false in
noncomputable def pairTM_firstProjectionInPolyTime {f : List Bool → Bool}
    (decider : Turing.TM2ComputableInPolyTime
      (Computability.encodingList Bool).encode
      Computability.encodingBoolBool.encode f) :
    Turing.TM2ComputableInPolyTime
      (Computability.encodingProd
        (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
      Computability.encodingBoolBool.encode
      (fun pair : List Bool × List Bool => f pair.1) := by
  refine {
    tm := pairTM decider.tm decider.inputAlphabet
    inputAlphabet := Equiv.refl (Bool ⊕ Bool)
    outputAlphabet := decider.outputAlphabet
    time := 2 * Polynomial.X + 3 + decider.time
    outputsFun := ?_
  }
  intro pair
  rcases pair with ⟨x, w⟩
  let pairEncoding := Computability.encodingProd
    (Computability.encodingList Bool) (Computability.encodingList Bool)
  let n := (pairEncoding.encode (x, w)).length
  have hlength : n = x.length + w.length := by
    simp [n, pairEncoding, Computability.encodingProd, Computability.encodingList]
  have hx : x.length ≤ n := by
    rw [hlength]
    omega
  have hpoly := polynomialNatEval_mono decider.time hx
  have hbase : Turing.TM2OutputsInTime decider.tm
      (x.map decider.inputAlphabet.invFun)
      (some (List.map decider.outputAlphabet.invFun [f x]))
      (decider.time.eval x.length) := by
    simpa [Computability.encodingList, Computability.encodingBoolBool,
      Computability.encodeBool] using decider.outputsFun x
  have hrun := pairTM_outputsInTime decider.tm decider.inputAlphabet x w
    (List.map decider.outputAlphabet.invFun [f x]) hbase
  let pairInput : List ((pairTM decider.tm decider.inputAlphabet).Γ
      (pairTM decider.tm decider.inputAlphabet).k₀) := by
    change List (Bool ⊕ Bool)
    exact x.map Sum.inl ++ w.map Sum.inr
  have hinput :
      List.map (Equiv.refl (Bool ⊕ Bool)).invFun
        ((Computability.encodingProd
          (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
          (x, w)) = pairInput := by
    simp [pairInput, Computability.encodingProd, Computability.encodingList,
      Equiv.refl] <;> rfl
  have houtput :
      List.map decider.outputAlphabet.invFun
        (Computability.encodingBoolBool.encode (f x)) =
      List.map decider.outputAlphabet.invFun [f x] := by
    simp [Computability.encodingBoolBool, Computability.encodeBool]
  refine ⟨⟨hrun.toEvalsTo.steps, ?_⟩, ?_⟩
  · rw [hinput]
    rw [houtput]
    exact hrun.toEvalsTo.evals_in_steps
  · have hfirst :
        2 * (x.length + w.length) + 3 + decider.time.eval x.length ≤
          2 * n + 3 + decider.time.eval n := by
      rw [← hlength]
      exact Nat.add_le_add_left hpoly _
    have hencoded :
        ((Computability.encodingProd
          (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
          (x, w)).length = x.length + w.length := by
      simp [Computability.encodingProd, Computability.encodingList]
    have hfinal :
        2 * n + 3 + decider.time.eval n ≤
          (2 * Polynomial.X + 3 + decider.time).eval
            ((Computability.encodingProd
              (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
              (x, w)).length := by
      rw [hencoded, ← hlength]
      simp
    exact hrun.steps_le_m.trans (hfirst.trans hfinal)

theorem P_subset_NP : P ⊆ NP := by
  intro L hL
  change IsPolyTime L at hL
  rcases hL with ⟨decider⟩
  change ∃ p : Polynomial ℕ, ∃ R : (List Bool × List Bool) → Bool,
    IsPolyTimeVerifier R ∧
      ∀ x, L x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true
  refine ⟨0, fun pair => L pair.1, ?_, ?_⟩
  · change Nonempty (Turing.TM2ComputableInPolyTime
      (Computability.encodingProd
        (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
      Computability.encodingBoolBool.encode
      (fun pair : List Bool × List Bool => L pair.1))
    exact ⟨pairTM_firstProjectionInPolyTime decider⟩
  · intro x
    constructor
    · intro hx
      exact ⟨[], by simp, hx⟩
    · rintro ⟨w, _, hR⟩
      simpa using hR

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
