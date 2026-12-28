import LeanBoard.PNP.Wrapper

namespace ComplexityClasses

/-- One machine computes `f` in polynomial time, from strings of bits to strings of bits. -/
def IsPolyTimeStringFunction (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime
    (Computability.encodingList Bool).encode
    (Computability.encodingList Bool).encode
    f)

/-- Polynomial-time many-one reducibility on binary decision problems. -/
def PolyTimeManyOneReduces (A B : DecisionProblem) : Prop :=
  ∃ f : List Bool → List Bool,
    IsPolyTimeStringFunction f ∧
    ∀ x, A x = true ↔ B (f x) = true

/-- Embed a statement while redirecting any nested halt to a handoff label. -/
def embedStmtRedirectHalt {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
    (tm : Turing.FinTM2) (handoff : Λ') :
    Turing.TM2.Stmt tm.Γ tm.Λ tm.σ →
      Turing.TM2.Stmt (embedAlphabet tm Γ') (tm.Λ ⊕ Λ') (tm.σ × σ')
  | .push k f q =>
      .push (.inl k) (fun s => f s.1) (embedStmtRedirectHalt tm handoff q)
  | .peek k f q =>
      .peek (.inl k) (fun s o => (f s.1 o, s.2))
        (embedStmtRedirectHalt tm handoff q)
  | .pop k f q =>
      .pop (.inl k) (fun s o => (f s.1 o, s.2))
        (embedStmtRedirectHalt tm handoff q)
  | .load f q =>
      .load (fun s => (f s.1, s.2)) (embedStmtRedirectHalt tm handoff q)
  | .branch f q₁ q₂ =>
      .branch (fun s => f s.1)
        (embedStmtRedirectHalt tm handoff q₁)
        (embedStmtRedirectHalt tm handoff q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr handoff)

/-- Embed a configuration, replacing its halted label with the handoff label. -/
def embedCfgRedirectHalt {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
    (handoff : Λ') (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
    (s' : σ') (T : ∀ k, List (Γ' k)) :
    Turing.TM2.Cfg (embedAlphabet tm Γ') (tm.Λ ⊕ Λ') (tm.σ × σ') where
  l := c.l.elim (some (.inr handoff)) (fun l => some (.inl l))
  var := (c.var, s')
  stk := embedStacks c.stk T

private theorem embedStacks_update_left_for_handoff {K' : Type} [DecidableEq K']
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

/-- The redirected statement follows the original step, with halt sent to handoff. -/
theorem embedStmtRedirectHalt_stepAux {K' : Type} [DecidableEq K']
    {Γ' : K' → Type} {Λ' σ' : Type} (tm : Turing.FinTM2)
    [DecidableEq tm.K] [DecidableEq (tm.K ⊕ K')]
    (handoff : Λ') (stmt : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ)
    (v : tm.σ) (s' : σ') (S : ∀ k, List (tm.Γ k)) (T : ∀ k, List (Γ' k)) :
    Turing.TM2.stepAux (embedStmtRedirectHalt tm handoff stmt) (v, s')
        (embedStacks S T) =
      embedCfgRedirectHalt (tm := tm) handoff
        (Turing.TM2.stepAux stmt v S) s' T := by
  induction stmt generalizing v s' S T with
  | push k f q ih =>
      simpa [embedStmtRedirectHalt, Turing.TM2.stepAux, embedCfgRedirectHalt,
        embedAlphabet, embedStacks, embedStacks_update_left_for_handoff] using
        ih v s' (Function.update S k (f v :: S k)) T
  | peek k f q ih =>
      simpa [embedStmtRedirectHalt, Turing.TM2.stepAux, embedCfgRedirectHalt,
        embedStacks, embedAlphabet] using ih (f v (S k).head?) s' S T
  | pop k f q ih =>
      simpa [embedStmtRedirectHalt, Turing.TM2.stepAux, embedCfgRedirectHalt,
        embedStacks, embedAlphabet, embedStacks_update_left_for_handoff] using
        ih (f v (S k).head?) s' (Function.update S k (S k).tail) T
  | load f q ih =>
      simpa [embedStmtRedirectHalt, Turing.TM2.stepAux, embedCfgRedirectHalt,
        embedStacks, embedAlphabet] using ih (f v) s' S T
  | branch f q₁ q₂ ih₁ ih₂ =>
      by_cases h : f v = true <;>
        simp [embedStmtRedirectHalt, Turing.TM2.stepAux, embedCfgRedirectHalt,
          embedStacks, embedAlphabet, h, ih₁, ih₂]
  | goto f =>
      rfl
  | halt =>
      rfl

/-- Embed `tm` as the first phase of a machine, redirecting its halt to `handoff`. -/
def embedTMRedirectHalt {K' : Type} [DecidableEq K'] [Fintype K']
    {Γ' : K' → Type} {Λ' σ' : Type} [Fintype Λ'] [Fintype σ']
    (tm : Turing.FinTM2)
    [Fintype (embedAlphabet tm Γ' (.inl tm.k₀))]
    (outputStack : K') (handoff : Λ')
    (initialState' : σ')
    (prog : Λ' → Turing.TM2.Stmt (embedAlphabet tm Γ')
      (tm.Λ ⊕ Λ') (tm.σ × σ')) : Turing.FinTM2 := by
  letI : DecidableEq tm.K := tm.kDecidableEq
  letI : DecidableEq (tm.K ⊕ K') := inferInstance
  letI : Fintype tm.K := tm.kFin
  letI : Fintype tm.Λ := tm.ΛFin
  letI : Fintype tm.σ := tm.σFin
  exact {
    K := tm.K ⊕ K'
    k₀ := .inl tm.k₀
    k₁ := .inr outputStack
    Γ := embedAlphabet tm Γ'
    Λ := tm.Λ ⊕ Λ'
    main := .inl tm.main
    initialState := (tm.initialState, initialState')
    σ := tm.σ × σ'
    m
      | .inl l => embedStmtRedirectHalt tm handoff (tm.m l)
      | .inr l => prog l
  }

/-- Every step of the embedded first phase follows `tm`, redirecting its halt. -/
theorem embedTMRedirectHalt_step {K' : Type} [DecidableEq K'] [Fintype K']
    {Γ' : K' → Type} {Λ' σ' : Type} [Fintype Λ'] [Fintype σ']
    (tm : Turing.FinTM2)
    [Fintype (embedAlphabet tm Γ' (.inl tm.k₀))]
    (outputStack : K') (handoff : Λ')
    (initialState' : σ')
    (prog : Λ' → Turing.TM2.Stmt (embedAlphabet tm Γ')
      (tm.Λ ⊕ Λ') (tm.σ × σ'))
    (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) (hc : c.l.isSome) (s' : σ')
    (T : ∀ k, List (Γ' k)) :
    Turing.FinTM2.step
        (embedTMRedirectHalt tm outputStack handoff initialState' prog)
        (embedCfgRedirectHalt (tm := tm) handoff c s' T) =
      (Turing.FinTM2.step tm c).map
        (fun c' => embedCfgRedirectHalt (tm := tm) handoff c' s' T) := by
  letI : DecidableEq tm.K := tm.kDecidableEq
  letI : DecidableEq (tm.K ⊕ K') :=
    (embedTMRedirectHalt tm outputStack handoff initialState' prog).kDecidableEq
  cases c with
  | mk l v S =>
      cases l with
      | none =>
          simp at hc
      | some l =>
          simp only [Turing.FinTM2.step, Turing.TM2.step, embedCfgRedirectHalt,
            Option.map, embedTMRedirectHalt]
          apply congrArg some
          simpa [embedCfgRedirectHalt] using
            (embedStmtRedirectHalt_stepAux tm handoff (tm.m l) v s' S T)

private theorem iterate_bind_some_lift {α β : Type}
    (f : α → Option α) (g : β → Option β) (e : α → β)
    (hstep : ∀ a b, f a = some b → g (e a) = some (e b)) :
    ∀ n a b, (flip bind f)^[n] (some a) = some b →
      (flip bind g)^[n] (some (e a)) = some (e b) := by
  intro n
  induction n with
  | zero =>
      intro a b h
      have hab : a = b := by simpa using h
      subst b
      rfl
  | succ n ih =>
      intro a b h
      rw [Function.iterate_succ_apply'] at h ⊢
      let mid := (flip bind f)^[n] (some a)
      change (flip bind f mid) = some b at h
      cases hm : mid with
      | none =>
          simp [flip, hm] at h
      | some c =>
          have hprefix : (flip bind f)^[n] (some a) = some c := by
            simpa [mid] using hm
          have hlast : f c = some b := by
            simpa [flip, hm] using h
          rw [ih a c hprefix]
          simpa [flip] using hstep c b hlast

/-- Lift an exact run of `tm`, redirecting its halting configuration to `handoff`. -/
def embedTMRedirectHalt_evalsToInTime {K' : Type} [DecidableEq K'] [Fintype K']
    {Γ' : K' → Type} {Λ' σ' : Type} [Fintype Λ'] [Fintype σ']
    (tm : Turing.FinTM2)
    [Fintype (embedAlphabet tm Γ' (.inl tm.k₀))]
    (outputStack : K') (handoff : Λ')
    (initialState' : σ')
    (prog : Λ' → Turing.TM2.Stmt (embedAlphabet tm Γ')
      (tm.Λ ⊕ Λ') (tm.σ × σ'))
    {a b : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ} {m : ℕ}
    (h : StateTransition.EvalsToInTime (Turing.FinTM2.step tm) a (some b) m)
    (s' : σ') (T : ∀ k, List (Γ' k)) :
    StateTransition.EvalsToInTime
      (Turing.FinTM2.step
        (embedTMRedirectHalt tm outputStack handoff initialState' prog))
      (embedCfgRedirectHalt (tm := tm) handoff a s' T)
      (some (embedCfgRedirectHalt (tm := tm) handoff b s' T))
      m := by
  let e : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ →
      Turing.TM2.Cfg (embedAlphabet tm Γ') (tm.Λ ⊕ Λ') (tm.σ × σ') :=
    fun c => embedCfgRedirectHalt (tm := tm) handoff c s' T
  have hstep (c c' : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)
      (hc : Turing.FinTM2.step tm c = some c') :
      Turing.FinTM2.step
          (embedTMRedirectHalt tm outputStack handoff initialState' prog) (e c) =
        some (e c') := by
    have hlabel : c.l.isSome := by
      cases c with
      | mk l v S =>
          cases l with
          | none => simp [Turing.FinTM2.step, Turing.TM2.step] at hc
          | some l => rfl
    have hsim := embedTMRedirectHalt_step tm outputStack handoff
      initialState' prog c hlabel s' T
    have hc' : Turing.TM2.step tm.m c = some c' := by
      simpa [Turing.FinTM2.step, Turing.FinTM2.Cfg] using hc
    simpa [hc'] using hsim
  refine ⟨⟨h.toEvalsTo.steps, ?_⟩, h.steps_le_m⟩
  exact iterate_bind_some_lift
    (Turing.FinTM2.step tm)
    (Turing.FinTM2.step
      (embedTMRedirectHalt tm outputStack handoff initialState' prog))
    e hstep h.toEvalsTo.steps a b h.toEvalsTo.evals_in_steps

/-- A computed output runs from `initList` to the handoff label in the same time. -/
def embedTMRedirectHalt_outputsInTime {K' : Type} [DecidableEq K'] [Fintype K']
    {Γ' : K' → Type} {Λ' σ' : Type} [Fintype Λ'] [Fintype σ']
    (tm : Turing.FinTM2)
    [Fintype (embedAlphabet tm Γ' (.inl tm.k₀))]
    (outputStack : K') (handoff : Λ')
    (initialState' : σ')
    (prog : Λ' → Turing.TM2.Stmt (embedAlphabet tm Γ')
      (tm.Λ ⊕ Λ') (tm.σ × σ'))
    {input : List (tm.Γ tm.k₀)} {output : List (tm.Γ tm.k₁)} {m : ℕ}
    (h : Turing.TM2OutputsInTime tm input (some output) m)
    (s' : σ') (T : ∀ k, List (Γ' k)) :
    StateTransition.EvalsToInTime
      (Turing.FinTM2.step
        (embedTMRedirectHalt tm outputStack handoff initialState' prog))
      (embedCfgRedirectHalt (tm := tm) handoff (Turing.initList tm input) s' T)
      (some (embedCfgRedirectHalt (tm := tm) handoff (Turing.haltList tm output) s' T))
      m := by
  exact embedTMRedirectHalt_evalsToInTime tm outputStack handoff initialState' prog
    h s' T

inductive HandoffPhase
  | copyOutput
  | restoreInput
  deriving DecidableEq, Fintype

/-- Transfer F's encoded output to G's input, restoring its original order. -/
def orderedHandoffStmt (F G : Turing.FinTM2)
    (outputAlphabet : F.Γ F.k₁ ≃ Bool)
    (inputAlphabet : G.Γ G.k₀ ≃ Bool) (phase : HandoffPhase) :
    Turing.TM2.Stmt
      (embedAlphabet F (fun (k : G.K ⊕ Unit) =>
        match k with
        | Sum.inl k => G.Γ k
        | Sum.inr _ => Bool))
      (F.Λ ⊕ (G.Λ ⊕ HandoffPhase))
      (F.σ × (G.σ × Option Bool)) :=
  match phase with
  | .copyOutput =>
      .pop (Sum.inl F.k₁) (fun s o => (s.1, (s.2.1, o.map outputAlphabet))) <|
        .branch (fun s => s.2.2.isSome)
          (.push (Sum.inr (Sum.inr ())) (fun s => s.2.2.getD false) <|
            .goto (fun _ => Sum.inr (Sum.inr HandoffPhase.copyOutput)))
          (.goto (fun _ => Sum.inr (Sum.inr HandoffPhase.restoreInput)))
  | .restoreInput =>
      .pop (Sum.inr (Sum.inr ())) (fun s o => (s.1, (s.2.1, o))) <|
        .branch (fun s => s.2.2.isSome)
          (.push (Sum.inr (Sum.inl G.k₀))
            (fun s => inputAlphabet.invFun (s.2.2.getD false)) <|
            .goto (fun _ => Sum.inr (Sum.inr HandoffPhase.restoreInput)))
          (.load (fun s => (s.1, (s.2.1, none))) <|
            .goto (fun _ => Sum.inr (Sum.inl G.main)))

/-- Embed a G statement after F, keeping F's stacks and transfer scratch separate. -/
def embedGStmtAfterHandoff (F G : Turing.FinTM2)
    (stmt : Turing.TM2.Stmt G.Γ G.Λ G.σ) :
    Turing.TM2.Stmt
      (embedAlphabet F (fun (k : G.K ⊕ Unit) =>
        match k with
        | Sum.inl k => G.Γ k
        | Sum.inr _ => Bool))
      (F.Λ ⊕ (G.Λ ⊕ HandoffPhase))
      (F.σ × (G.σ × Option Bool)) :=
  match stmt with
  | .push k f q =>
      .push (Sum.inr (Sum.inl k)) (fun s => f s.2.1)
        (embedGStmtAfterHandoff F G q)
  | .peek k f q =>
      .peek (Sum.inr (Sum.inl k)) (fun s o => (s.1, (f s.2.1 o, s.2.2)))
        (embedGStmtAfterHandoff F G q)
  | .pop k f q =>
      .pop (Sum.inr (Sum.inl k)) (fun s o => (s.1, (f s.2.1 o, s.2.2)))
        (embedGStmtAfterHandoff F G q)
  | .load f q =>
      .load (fun s => (s.1, (f s.2.1, s.2.2)))
        (embedGStmtAfterHandoff F G q)
  | .branch f q₁ q₂ =>
      .branch (fun s => f s.2.1)
        (embedGStmtAfterHandoff F G q₁)
        (embedGStmtAfterHandoff F G q₂)
  | .goto f =>
      .goto (fun s => Sum.inr (Sum.inl (f s.2.1)))
  | .halt => .halt

/-- The `prog` argument for a machine that transfers F's output and then runs G. -/
def orderedHandoffProg (F G : Turing.FinTM2)
    (outputAlphabet : F.Γ F.k₁ ≃ Bool)
    (inputAlphabet : G.Γ G.k₀ ≃ Bool) :
    (G.Λ ⊕ HandoffPhase) →
      Turing.TM2.Stmt
        (embedAlphabet F (fun (k : G.K ⊕ Unit) =>
          match k with
          | Sum.inl k => G.Γ k
          | Sum.inr _ => Bool))
        (F.Λ ⊕ (G.Λ ⊕ HandoffPhase))
        (F.σ × (G.σ × Option Bool))
  | Sum.inl l => embedGStmtAfterHandoff F G (G.m l)
  | Sum.inr phase => orderedHandoffStmt F G outputAlphabet inputAlphabet phase

private def stmtPushBound {K : Type} {Γ : K → Type} {Λ σ : Type} :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushBound q + 1
  | .peek _ _ q => stmtPushBound q
  | .pop _ _ q => stmtPushBound q
  | .load _ q => stmtPushBound q
  | .branch _ q₁ q₂ => max (stmtPushBound q₁) (stmtPushBound q₂)
  | .goto _ => 0
  | .halt => 0

private theorem stepAux_stack_length_le {K : Type} {Γ : K → Type} {Λ σ : Type}
    [DecidableEq K] (stmt : Turing.TM2.Stmt Γ Λ σ) (state : σ)
    (S : ∀ k, List (Γ k)) (k : K) :
    ((Turing.TM2.stepAux stmt state S).stk k).length ≤
      (S k).length + stmtPushBound stmt := by
  induction stmt generalizing state S with
  | push i f q ih =>
      have h := ih state (Function.update S i (f state :: S i))
      by_cases hk : k = i
      · subst k
        simp [Turing.TM2.stepAux, stmtPushBound, Function.update] at h ⊢
        omega
      · have hsame : Function.update S i (f state :: S i) k = S k := by
          simp [Function.update, hk]
        simp [Turing.TM2.stepAux, stmtPushBound, hsame] at h ⊢
        omega
  | peek i f q ih =>
      simpa [Turing.TM2.stepAux, stmtPushBound] using
        ih (f state (S i).head?) S
  | pop i f q ih =>
      have h := ih (f state (S i).head?)
        (Function.update S i (S i).tail)
      have hpop : (Function.update S i (S i).tail k).length ≤ (S k).length := by
        by_cases hk : k = i
        · subst k
          simp [Function.update]
        · simp [Function.update, hk]
      have hsize := Nat.add_le_add_right hpop (stmtPushBound q)
      simpa [Turing.TM2.stepAux, stmtPushBound] using h.trans hsize
  | load f q ih =>
      simpa [Turing.TM2.stepAux, stmtPushBound] using ih (f state) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      by_cases hbranch : f state
      · have h := ih₁ state S
        have hmax :
            (S k).length + stmtPushBound q₁ ≤
              (S k).length + max (stmtPushBound q₁) (stmtPushBound q₂) :=
          Nat.add_le_add_left
            (Nat.le_max_left (stmtPushBound q₁) (stmtPushBound q₂)) (S k).length
        simpa [Turing.TM2.stepAux, stmtPushBound, hbranch] using h.trans hmax
      · have h := ih₂ state S
        have hmax :
            (S k).length + stmtPushBound q₂ ≤
              (S k).length + max (stmtPushBound q₁) (stmtPushBound q₂) :=
          Nat.add_le_add_left
            (Nat.le_max_right (stmtPushBound q₁) (stmtPushBound q₂)) (S k).length
        simpa [Turing.TM2.stepAux, stmtPushBound, hbranch] using h.trans hmax
  | goto f =>
      simp [Turing.TM2.stepAux, stmtPushBound]
  | halt =>
      simp [Turing.TM2.stepAux, stmtPushBound]

def machinePushBound (tm : Turing.FinTM2) : ℕ := by
  letI : Fintype tm.Λ := tm.ΛFin
  exact ∑ label : tm.Λ, stmtPushBound (tm.m label)

private theorem stmtPushBound_le_machinePushBound (tm : Turing.FinTM2) (label : tm.Λ) :
    stmtPushBound (tm.m label) ≤ machinePushBound tm := by
  letI : Fintype tm.Λ := tm.ΛFin
  change stmtPushBound (tm.m label) ≤ ∑ l : tm.Λ, stmtPushBound (tm.m l)
  exact Finset.single_le_sum
    (fun l _ => Nat.zero_le (stmtPushBound (tm.m l))) (Finset.mem_univ label)

private theorem step_stack_length_le (tm : Turing.FinTM2) {a b : tm.Cfg}
    (hstep : tm.step a = some b) (k : tm.K) :
    (b.stk k).length ≤ (a.stk k).length + machinePushBound tm := by
  cases a with
  | mk l state S =>
      cases l with
      | none =>
          simp [Turing.FinTM2.step, Turing.TM2.step] at hstep
      | some label =>
          simp only [Turing.FinTM2.step, Turing.TM2.step] at hstep
          injection hstep with hcfg
          subst b
          exact (stepAux_stack_length_le (tm.m label) state S k).trans
            (Nat.add_le_add_left (stmtPushBound_le_machinePushBound tm label) _)

private def optionStep (tm : Turing.FinTM2) : Option tm.Cfg → Option tm.Cfg
  | none => none
  | some cfg => tm.step cfg

private def optionStackLength (tm : Turing.FinTM2) (k : tm.K) :
    Option tm.Cfg → ℕ
  | none => 0
  | some cfg => (cfg.stk k).length

private theorem optionStackLength_step (tm : Turing.FinTM2) (k : tm.K)
    (cfg : Option tm.Cfg) :
    optionStackLength tm k (optionStep tm cfg) ≤
      optionStackLength tm k cfg + machinePushBound tm := by
  cases cfg with
  | none =>
      simp [optionStep, optionStackLength]
  | some cfg =>
      change optionStackLength tm k (tm.step cfg) ≤
        (cfg.stk k).length + machinePushBound tm
      cases hstep : tm.step cfg with
      | none =>
          simp [optionStackLength, hstep]
      | some next =>
          simpa [optionStackLength, hstep] using
            step_stack_length_le tm hstep k

private theorem optionIterStackLength_le (tm : Turing.FinTM2) (k : tm.K) :
    ∀ n cfg,
      optionStackLength tm k ((optionStep tm)^[n] cfg) ≤
        optionStackLength tm k cfg + machinePushBound tm * n := by
  intro n
  induction n with
  | zero =>
      intro cfg
      simp
  | succ n ih =>
      intro cfg
      rw [Function.iterate_succ_apply']
      calc
        optionStackLength tm k (optionStep tm ((optionStep tm)^[n] cfg)) ≤
            optionStackLength tm k ((optionStep tm)^[n] cfg) + machinePushBound tm :=
          optionStackLength_step tm k _
        _ ≤ (optionStackLength tm k cfg + machinePushBound tm * n) + machinePushBound tm :=
          Nat.add_le_add_right (ih cfg) _
        _ = optionStackLength tm k cfg + machinePushBound tm * (n + 1) := by
          simp [Nat.mul_add, Nat.add_assoc]

/-- Every stack grows by at most a fixed number of symbols per TM2 step. -/
theorem stack_length_le_after_steps (tm : Turing.FinTM2)
    {start final : tm.Cfg} {m : ℕ}
    (h : StateTransition.EvalsToInTime tm.step start (some final) m) (k : tm.K) :
    (final.stk k).length ≤ (start.stk k).length + machinePushBound tm * h.steps := by
  have hiter := optionIterStackLength_le tm k h.steps (some start)
  have hevals :
      (optionStep tm)^[h.steps] (some start) = some final := by
    have hoption : optionStep tm = flip bind tm.step := by
      funext cfg
      cases cfg <;> rfl
    rw [hoption]
    exact h.toEvalsTo.evals_in_steps
  rw [hevals] at hiter
  simpa [optionStackLength] using hiter

/-- A run bounded by `m` steps grows each stack by at most `machinePushBound tm * m`. -/
theorem stack_length_le_of_evalsToInTime (tm : Turing.FinTM2)
    {start final : tm.Cfg} {m : ℕ}
    (h : StateTransition.EvalsToInTime tm.step start (some final) m) (k : tm.K) :
    (final.stk k).length ≤ (start.stk k).length + machinePushBound tm * m :=
  (stack_length_le_after_steps tm h k).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.steps_le_m) _)

/-- Move a word from the temporary stack onto an embedded machine's input stack. -/
def handoffToEmbeddedInput (tm : Turing.FinTM2)
    (inputAlphabet : tm.Γ tm.k₀ ≃ Bool) (word : List Bool) :
    StateTransition.EvalsToInTime (Turing.FinTM2.step (pairTM tm inputAlphabet))
      (pairCfg inputAlphabet .restore tm.initialState none (fun _ => []) [] word.reverse)
      (some (embedCfg (Λ' := PairPhase) (σ' := Option (Bool ⊕ Bool))
        ({ l := some tm.main
           var := tm.initialState
           stk := Function.update (fun _ => []) tm.k₀
             (word.map inputAlphabet.invFun) })
        none (pairExtraStacks [] [])))
      (word.length + 1) := by
  simpa [List.reverse_reverse] using
    (pairRestoreRun tm inputAlphabet word.reverse tm.initialState none (fun _ => []))

end ComplexityClasses
