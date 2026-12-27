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
