import LeanBoard.PNP.Reductions

/-!
# Two machines in a row

`F` computes `f` and `G` computes `g`, both in polynomial time. The machine `joinTM` runs `F`, carries the answer of
`F` over to the input stack of `G`, and runs `G`. So `g ∘ f` is computed in polynomial time.

The answer is carried over in two passes: from the output stack of `F` to a spare stack, which turns the order round,
and from there to the input stack of `G`, which turns it back.

Others proved this in Lean 4 before us: `research/lean/composition-prior-art.md`.
-/

namespace ComplexityClasses

open Turing StateTransition

/-- The new stacks: those of `G`, and one spare stack for the word on its way, with the symbols `Δ`. -/
def joinAlphabet (G : FinTM2) (Δ : Type) : G.K ⊕ Unit → Type
  | .inl k => G.Γ k
  | .inr _ => Δ

def joinExtra {G : FinTM2} {Δ : Type} (T : ∀ k, List (G.Γ k)) (t : List Δ) : ∀ k, List (joinAlphabet G Δ k)
  | .inl k => T k
  | .inr _ => t

/-- All stacks of the joined machine: `S` for `F`, `T` for `G`, and `t` on the spare stack. -/
def joinStacks {F G : FinTM2} {Δ : Type} (S : ∀ k, List (F.Γ k)) (T : ∀ k, List (G.Γ k)) (t : List Δ) :
    ∀ k, List (embedAlphabet F (joinAlphabet G Δ) k) :=
  embedStacks S (joinExtra T t)

section Update

variable {F G : FinTM2} {Δ : Type} [DecidableEq F.K] [DecidableEq G.K] [DecidableEq (F.K ⊕ (G.K ⊕ Unit))]

theorem update_joinStacks_F (S : ∀ k, List (F.Γ k)) (T : ∀ k, List (G.Γ k)) (t : List Δ) (k : F.K)
    (xs : List (F.Γ k)) :
    Function.update (joinStacks S T t) (.inl k) xs = joinStacks (Function.update S k xs) T t := by
  funext i
  rcases i with j | j | j
  · by_cases h : j = k
    · subst h
      exact (Function.update_self ..).trans (Function.update_self j xs S).symm
    · refine (Function.update_of_ne (fun e => h (Sum.inl.inj e)) ..).trans ?_
      exact (Function.update_of_ne h xs S : Function.update S k xs j = S j).symm
  · exact Function.update_of_ne (by simp) ..
  · exact Function.update_of_ne (by simp) ..

theorem update_joinStacks_G (S : ∀ k, List (F.Γ k)) (T : ∀ k, List (G.Γ k)) (t : List Δ) (k : G.K)
    (xs : List (G.Γ k)) :
    Function.update (joinStacks S T t) (.inr (.inl k)) xs = joinStacks S (Function.update T k xs) t := by
  funext i
  rcases i with j | j | j
  · exact Function.update_of_ne (by simp) ..
  · by_cases h : j = k
    · subst h
      exact (Function.update_self ..).trans (Function.update_self j xs T).symm
    · refine (Function.update_of_ne (fun e => h (Sum.inl.inj (Sum.inr.inj e))) ..).trans ?_
      exact (Function.update_of_ne h xs T : Function.update T k xs j = T j).symm
  · exact Function.update_of_ne (by simp) ..

theorem update_joinStacks_spare (S : ∀ k, List (F.Γ k)) (T : ∀ k, List (G.Γ k)) (t xs : List Δ) :
    Function.update (joinStacks S T t) (.inr (.inr ())) xs = joinStacks S T xs := by
  funext i
  rcases i with j | j | j
  · exact Function.update_of_ne (by simp) ..
  · exact Function.update_of_ne (by simp) ..
  · exact Function.update_self ..

end Update

/-! ## The program of the second machine and of the handoff -/

/-- The memory of the joined machine: that of `F`, that of `G`, and one symbol in transit. -/
abbrev JoinState (F G : FinTM2) (Δ : Type) : Type := F.σ × (G.σ × Option Δ)

/-- The labels: those of `F`, those of `G`, and two for the handoff (`false`: to the spare stack, `true`: to `G`). -/
abbrev JoinLabel (F G : FinTM2) : Type := F.Λ ⊕ (G.Λ ⊕ Bool)

abbrev JoinStmt (F G : FinTM2) (Δ : Type) : Type :=
  TM2.Stmt (embedAlphabet F (joinAlphabet G Δ)) (JoinLabel F G) (JoinState F G Δ)

/-- A statement of `G`, read on the stacks and the memory of the joined machine. -/
def joinStmt (F : FinTM2) {G : FinTM2} {Δ : Type} : TM2.Stmt G.Γ G.Λ G.σ → JoinStmt F G Δ
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (joinStmt F q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (joinStmt F q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (joinStmt F q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (joinStmt F q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (joinStmt F q₁) (joinStmt F q₂)
  | .goto f => .goto (fun s => .inr (.inl (f s.2.1)))
  | .halt => .halt

/-- The handoff. `false`: take a symbol from the output stack of `F`, put it on the spare stack; when there is
none, go on. `true`: take a symbol from the spare stack, put it on the input stack of `G`; when there is none,
start `G`. -/
def handoffStmt (F G : FinTM2) {Δ : Type} [Inhabited Δ] (eF : F.Γ F.k₁ ≃ Δ) (eG : G.Γ G.k₀ ≃ Δ) : Bool → JoinStmt F G Δ
  | false =>
      .pop (.inl F.k₁) (fun s o => (s.1, s.2.1, Option.map eF o)) <|
        .branch (fun s => s.2.2.isSome)
          (.push (.inr (.inr ())) (fun s => s.2.2.getD default) (.goto fun _ => .inr (.inr false)))
          (.goto fun _ => .inr (.inr true))
  | true =>
      .pop (.inr (.inr ())) (fun s o => (s.1, s.2.1, o)) <|
        .branch (fun s => s.2.2.isSome)
          (.push (.inr (.inl G.k₀)) (fun s => eG.symm (s.2.2.getD default)) (.goto fun _ => .inr (.inr true)))
          (.goto fun _ => .inr (.inl G.main))

/-- Everything that the joined machine does after `F`. -/
def joinProg (F G : FinTM2) {Δ : Type} [Inhabited Δ] (eF : F.Γ F.k₁ ≃ Δ) (eG : G.Γ G.k₀ ≃ Δ) :
    G.Λ ⊕ Bool → JoinStmt F G Δ
  | .inl l => joinStmt F (G.m l)
  | .inr b => handoffStmt F G eF eG b

/-- Run `F`, carry its answer over, run `G`. -/
def joinTM (F G : FinTM2) {Δ : Type} [Fintype Δ] [Inhabited Δ] (eF : F.Γ F.k₁ ≃ Δ) (eG : G.Γ G.k₀ ≃ Δ) : FinTM2 :=
  letI : DecidableEq G.K := G.kDecidableEq
  letI : Fintype G.K := G.kFin
  letI : Fintype G.Λ := G.ΛFin
  letI : Fintype G.σ := G.σFin
  letI : Fintype (embedAlphabet F (joinAlphabet G Δ) (.inl F.k₀)) := F.Γk₀Fin
  embedTMRedirectHalt F (.inl G.k₁) (.inr false) (G.initialState, none) (joinProg F G eF eG)

/-! ## The handoff -/

section Handoff

variable {F G : FinTM2} {Δ : Type} [Fintype Δ] [Inhabited Δ] (eF : F.Γ F.k₁ ≃ Δ) (eG : G.Γ G.k₀ ≃ Δ)

/-- The joined machine at a label `l` after `F`, with the memory of both machines at its start and `o` in transit. -/
def joinCfg (l : G.Λ ⊕ Bool) (o : Option Δ) (S : ∀ k, List (F.Γ k)) (T : ∀ k, List (G.Γ k)) (t : List Δ) :
    (joinTM F G eF eG).Cfg where
  l := some (.inr l)
  var := (F.initialState, G.initialState, o)
  stk := joinStacks S T t

section Lines

variable [DecidableEq F.K] [DecidableEq G.K] [DecidableEq (F.K ⊕ (G.K ⊕ Unit))]
  (v : F.σ) (v' : G.σ) (o : Option Δ) (S : ∀ k, List (F.Γ k)) (T : ∀ k, List (G.Γ k)) (t : List Δ)

/-- What one step of the first pass does, in terms of the word on the output stack of `F`. -/
theorem handoffStmt_away :
    TM2.stepAux (handoffStmt F G eF eG false) (v, v', o) (joinStacks S T t) =
      bif ((S F.k₁).head?.map eF).isSome then
        ⟨some (.inr (.inr false)), (v, v', (S F.k₁).head?.map eF),
          joinStacks (Function.update S F.k₁ (S F.k₁).tail) T (((S F.k₁).head?.map eF).getD default :: t)⟩
      else ⟨some (.inr (.inr true)), (v, v', (S F.k₁).head?.map eF),
          joinStacks (Function.update S F.k₁ (S F.k₁).tail) T t⟩ := by
  have e := update_joinStacks_F S T t F.k₁ (S F.k₁).tail
  refine congrArg₂ (cond _) (congrArg (TM2.Cfg.mk _ _) ?_) (congrArg (TM2.Cfg.mk _ _) e)
  exact (congrArg (fun s : ∀ k, List (embedAlphabet F (joinAlphabet G Δ) k) => Function.update s (.inr (.inr ()))
    (((S F.k₁).head?.map eF).getD default :: s (.inr (.inr ())))) e).trans (update_joinStacks_spare ..)

theorem handoffStmt_away_cons {c : F.Γ F.k₁} {w : List (F.Γ F.k₁)} (h : S F.k₁ = c :: w) :
    TM2.stepAux (handoffStmt F G eF eG false) (v, v', o) (joinStacks S T t) =
      ⟨some (.inr (.inr false)), (v, v', some (eF c)), joinStacks (Function.update S F.k₁ w) T (eF c :: t)⟩ := by
  rw [handoffStmt_away, h]
  rfl

theorem handoffStmt_away_nil (h : S F.k₁ = []) :
    TM2.stepAux (handoffStmt F G eF eG false) (v, v', o) (joinStacks S T t) =
      ⟨some (.inr (.inr true)), (v, v', none), joinStacks (Function.update S F.k₁ []) T t⟩ := by
  rw [handoffStmt_away, h]
  rfl

theorem handoffStmt_back_cons (b : Δ) :
    TM2.stepAux (handoffStmt F G eF eG true) (v, v', o) (joinStacks S T (b :: t)) =
      ⟨some (.inr (.inr true)), (v, v', some b),
        joinStacks S (Function.update T G.k₀ (eG.symm b :: T G.k₀)) t⟩ := by
  have e := update_joinStacks_spare S T (b :: t) t
  refine congrArg (TM2.Cfg.mk _ _) ?_
  exact (congrArg (fun s : ∀ k, List (embedAlphabet F (joinAlphabet G Δ) k) =>
    Function.update s (.inr (.inl G.k₀)) (eG.symm b :: s (.inr (.inl G.k₀)))) e).trans
    (update_joinStacks_G ..)

theorem handoffStmt_back_nil :
    TM2.stepAux (handoffStmt F G eF eG true) (v, v', o) (joinStacks S T []) =
      ⟨some (.inr (.inl G.main)), (v, v', none), joinStacks S T []⟩ :=
  congrArg (TM2.Cfg.mk _ _) (update_joinStacks_spare S T [] [])

/-- One step of `G` is one step of the joined machine. -/
theorem joinStmt_stepAux (q : TM2.Stmt G.Γ G.Λ G.σ) :
    TM2.stepAux (joinStmt F q) (v, v', o) (joinStacks S T t) =
      ⟨(TM2.stepAux q v' T).l.map (fun l => .inr (.inl l)), (v, (TM2.stepAux q v' T).var, o),
        joinStacks S (TM2.stepAux q v' T).stk t⟩ := by
  induction q generalizing v' T with
  | push k f q ih =>
      exact (congrArg (TM2.stepAux (joinStmt F q) (v, v', o))
        (update_joinStacks_G S T t k (f v' :: T k))).trans (ih _ _)
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
      exact (congrArg (TM2.stepAux (joinStmt F q) (v, f v' (T k).head?, o))
        (update_joinStacks_G S T t k (T k).tail)).trans (ih _ _)
  | load f q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [joinStmt, TM2.stepAux]
      cases f v'
      · exact ih₂ _ _
      · exact ih₁ _ _
  | goto f => rfl
  | halt => rfl

end Lines

/-- A run may be given more time. -/
def evalsMono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m n : ℕ} (h : EvalsToInTime f a b m)
  (hmn : m ≤ n) :
    EvalsToInTime f a b n := ⟨h.toEvalsTo, h.steps_le_m.trans hmn⟩

/-- The first pass: the word on the output stack of `F` goes to the spare stack, in reversed order. -/
def awayRun [DecidableEq F.K] (T : ∀ k, List (G.Γ k)) (w : List (F.Γ F.k₁)) (S : ∀ k, List (F.Γ k)) (hw : S F.k₁ = w)
    (o : Option Δ) (t : List Δ) :
    EvalsToInTime (joinTM F G eF eG).step (joinCfg eF eG (.inr false) o S T t)

        (some (joinCfg eF eG (.inr true) none (Function.update S F.k₁ []) T ((w.map eF).reverse ++ t)))
          (w.length + 1) := by
  letI : DecidableEq G.K := G.kDecidableEq
  letI : DecidableEq (F.K ⊕ (G.K ⊕ Unit)) := (joinTM F G eF eG).kDecidableEq
  induction w generalizing S o t with
  | nil =>
      refine evalsToInTimeOneStep _ _ _ ?_
      exact congrArg some (handoffStmt_away_nil eF eG _ _ o S T t hw)
  | cons c w ih =>
      have h1 : EvalsToInTime (joinTM F G eF eG).step (joinCfg eF eG (.inr false) o S T t)
          (some (joinCfg eF eG (.inr false) (some (eF c)) (Function.update S F.k₁ w) T (eF c :: t))) 1 :=
        evalsToInTimeOneStep _ _ _ (congrArg some (handoffStmt_away_cons eF eG _ _ o S T t hw))
      have h2 := ih (Function.update S F.k₁ w) (Function.update_self ..) (some (eF c)) (eF c :: t)
      have h3 := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
      simpa using h3

/-- The second pass: the symbols on the spare stack go to the input stack of `G`, and `G` starts. -/
def backRun [DecidableEq G.K] (S : ∀ k, List (F.Γ k)) (t : List Δ) (T : ∀ k, List (G.Γ k)) (o : Option Δ) :
    EvalsToInTime (joinTM F G eF eG).step (joinCfg eF eG (.inr true) o S T t)
      (some (joinCfg eF eG (.inl G.main) none S (Function.update T G.k₀ ((t.map eG.symm).reverse ++ T G.k₀)) []))
      (t.length + 1) := by
  letI : DecidableEq F.K := F.kDecidableEq
  letI : DecidableEq (F.K ⊕ (G.K ⊕ Unit)) := (joinTM F G eF eG).kDecidableEq
  induction t generalizing T o with
  | nil =>
      refine evalsToInTimeOneStep _ _ _ ?_
      simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
      exact congrArg some (handoffStmt_back_nil eF eG _ _ o S T)
  | cons b t ih =>
      have h1 : EvalsToInTime (joinTM F G eF eG).step (joinCfg eF eG (.inr true) o S T (b :: t))
          (some (joinCfg eF eG (.inr true) (some b) S (Function.update T G.k₀ (eG.symm b :: T G.k₀)) t)) 1 :=
        evalsToInTimeOneStep _ _ _ (congrArg some (handoffStmt_back_cons eF eG _ _ o S T t b))
      have h2 := ih (Function.update T G.k₀ (eG.symm b :: T G.k₀)) (some b)
      have h3 := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
      simpa using h3

/-! ## The run of the second machine -/

/-- A configuration of `G` inside the joined machine: the stacks of `F` and the spare stack are empty. -/
def joinCfgG (c : G.Cfg) : (joinTM F G eF eG).Cfg where
  l := c.l.map (fun l => .inr (.inl l))
  var := (F.initialState, c.var, none)
  stk := joinStacks (fun _ => []) c.stk []

theorem joinCfgG_step (c : G.Cfg) :
    (joinTM F G eF eG).step (joinCfgG eF eG c) = (G.step c).map (joinCfgG eF eG) := by
  letI : DecidableEq F.K := F.kDecidableEq
  letI : DecidableEq G.K := G.kDecidableEq
  letI : DecidableEq (F.K ⊕ (G.K ⊕ Unit)) := (joinTM F G eF eG).kDecidableEq
  rcases c with ⟨_ | l, v', T⟩
  · rfl
  · exact congrArg some (joinStmt_stepAux F.initialState v' none (fun _ => []) T [] (G.m l))

theorem iterate_joinCfgG (n : ℕ) (c : Option G.Cfg) :
    (flip bind (joinTM F G eF eG).step)^[n] (c.map (joinCfgG eF eG)) =
      ((flip bind G.step)^[n] c).map (joinCfgG eF eG) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
      congr 1
      cases c with
      | none => rfl
      | some c => exact joinCfgG_step eF eG c

/-- A run of `G` is a run of the joined machine, with the same number of steps. -/
def secondRun {a b : G.Cfg} {m : ℕ} (h : EvalsToInTime G.step a (some b) m) :
    EvalsToInTime (joinTM F G eF eG).step (joinCfgG eF eG a) (some (joinCfgG eF eG b)) m :=
  ⟨⟨h.steps, by
    have := iterate_joinCfgG eF eG h.steps (some a)
    rw [h.evals_in_steps] at this
    exact this⟩, h.steps_le_m⟩

/-! ## The three runs together -/

theorem initList_stk (tm : FinTM2) [DecidableEq tm.K] (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk = Function.update (fun _ => []) tm.k₀ s := by
  funext k
  by_cases h : k = tm.k₀
  · subst h
    simp [initList]
  · simp [initList, h]

theorem haltList_stk (tm : FinTM2) [DecidableEq tm.K] (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk = Function.update (fun _ => []) tm.k₁ s := by
  funext k
  by_cases h : k = tm.k₁
  · subst h
    simp [haltList]
  · simp [haltList, h]

theorem joinStacks_empty :
    joinStacks (F := F) (G := G) (Δ := Δ) (fun _ => []) (fun _ => []) [] = fun _ => [] := by
  funext i
  rcases i with j | j | j <;> rfl

/-- The start of the joined machine is the start of `F`. -/
theorem join_init (x : List (F.Γ F.k₀)) :
    initList (joinTM F G eF eG) x =
      embedCfgRedirectHalt (tm := F) (Sum.inr false) (initList F x) (G.initialState, none)
        (joinExtra (fun _ => []) []) := by
  letI : DecidableEq F.K := F.kDecidableEq
  letI : DecidableEq G.K := G.kDecidableEq
  letI : DecidableEq (F.K ⊕ (G.K ⊕ Unit)) := (joinTM F G eF eG).kDecidableEq
  refine congrArg (TM2.Cfg.mk _ _) ?_
  refine (initList_stk (joinTM F G eF eG) x).trans ?_
  refine (congrArg (fun s : ∀ k, List (embedAlphabet F (joinAlphabet G Δ) k) => Function.update s (.inl F.k₀) x)
    joinStacks_empty.symm).trans ?_
  rw [update_joinStacks_F, initList_stk F x]
  rfl

/-- When `G` stops as it must, the joined machine stops as it must: all other stacks are empty, the memory is at its
start. -/
theorem join_halt (y : List (G.Γ G.k₁)) :
    joinCfgG eF eG (haltList G y) = haltList (joinTM F G eF eG) y := by
  letI : DecidableEq F.K := F.kDecidableEq
  letI : DecidableEq G.K := G.kDecidableEq
  letI : DecidableEq (F.K ⊕ (G.K ⊕ Unit)) := (joinTM F G eF eG).kDecidableEq
  refine congrArg (TM2.Cfg.mk _ _) ?_
  refine Eq.trans ?_ (haltList_stk (joinTM F G eF eG) y).symm
  refine Eq.trans ?_ (congrArg (fun s : ∀ k, List (embedAlphabet F (joinAlphabet G Δ) k) =>
    Function.update s (.inr (.inl G.k₁)) y) joinStacks_empty)
  rw [update_joinStacks_G, haltList_stk G y]

/-- The whole handoff: from the end of `F` with the word `w` to the start of `G` with the same word, in `2 * |w| + 2`
steps. -/
def handoffRun (w : List (F.Γ F.k₁)) :
    EvalsToInTime (joinTM F G eF eG).step
      (embedCfgRedirectHalt (tm := F) (Sum.inr false) (haltList F w) (G.initialState, none)
        (joinExtra (fun _ => []) []))
      (some (joinCfgG eF eG (initList G (w.map (fun c => eG.symm (eF c)))))) (2 * w.length + 2) := by
  letI : DecidableEq F.K := F.kDecidableEq
  letI : DecidableEq G.K := G.kDecidableEq
  have h1 := awayRun eF eG (fun _ => []) w (Function.update (fun _ => []) F.k₁ w) (Function.update_self ..) none []
  have h2 := backRun eF eG (fun _ => []) ((w.map eF).reverse ++ []) (fun _ => []) none
  have e1 : Function.update (Function.update (fun k : F.K => ([] : List (F.Γ k))) F.k₁ w) F.k₁ [] = fun _ => [] := by
    rw [Function.update_idem]
    exact Function.update_eq_self (f := fun k : F.K => ([] : List (F.Γ k))) F.k₁
  rw [e1] at h1
  have h3 := evalsMono (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) (n := 2 * w.length + 2) (by simp; omega)
  have ea : embedCfgRedirectHalt (tm := F) (Sum.inr false) (haltList F w) (G.initialState, none)

        (joinExtra (fun _ => []) []) = joinCfg eF eG (.inr false) none (Function.update (fun _ => []) F.k₁ w)
          (fun _ => []) [] := by
    refine congrArg (TM2.Cfg.mk _ _) ?_
    rw [haltList_stk F w]
    rfl
  have eb : joinCfgG eF eG (initList G (w.map (fun c => eG.symm (eF c)))) =
      joinCfg eF eG (.inl G.main) none (fun _ => [])
        (Function.update (fun _ => []) G.k₀ (((((w.map eF).reverse ++ []).map eG.symm).reverse) ++ [])) [] := by
    refine congrArg (TM2.Cfg.mk _ _) ?_
    rw [initList_stk G]
    simp [Function.comp_def]
    rfl
  rw [ea, eb]
  exact h3

/-- `F` gives `w` in `m₁` steps, `G` gives `y` for that word in `m₂` steps: the joined machine gives `y`. -/
def join_outputsInTime {x : List (F.Γ F.k₀)} {w : List (F.Γ F.k₁)} {y : List (G.Γ G.k₁)} {m₁ m₂ : ℕ}
    (h₁ : TM2OutputsInTime F x (some w) m₁)
    (h₂ : TM2OutputsInTime G (w.map (fun c => eG.symm (eF c))) (some y) m₂) :
    TM2OutputsInTime (joinTM F G eF eG) x (some y) (m₁ + (2 * w.length + 2) + m₂) := by
  letI : DecidableEq G.K := G.kDecidableEq
  letI : Fintype G.K := G.kFin
  letI : Fintype G.Λ := G.ΛFin
  letI : Fintype G.σ := G.σFin
  letI : Fintype (embedAlphabet F (joinAlphabet G Δ) (.inl F.k₀)) := F.Γk₀Fin
  have r1 : EvalsToInTime (joinTM F G eF eG).step
      (embedCfgRedirectHalt (tm := F) (Sum.inr false) (initList F x) (G.initialState, none)
        (joinExtra (fun _ => []) []))
      (some (embedCfgRedirectHalt (tm := F) (Sum.inr false) (haltList F w) (G.initialState, none)
        (joinExtra (fun _ => []) []))) m₁ :=
    embedTMRedirectHalt_outputsInTime F (Sum.inl G.k₁) (Sum.inr false) (G.initialState, none) (joinProg F G eF eG) h₁
      (G.initialState, none) (joinExtra (fun _ => []) [])
  have r3 := secondRun (F := F) eF eG h₂
  have r := evalsMono (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ r1 (handoffRun eF eG w)) r3)
    (n := m₁ + (2 * w.length + 2) + m₂) (by omega)
  rw [← join_init eF eG x, join_halt eF eG y] at r
  exact r

end Handoff

/-! ## Polynomial time -/

/-- An answer that comes in `m` steps is at most as long as the input plus a constant of the machine for each step. -/
theorem output_length_le (tm : FinTM2) {x : List (tm.Γ tm.k₀)} {w : List (tm.Γ tm.k₁)} {m : ℕ}
    (h : TM2OutputsInTime tm x (some w) m) : w.length ≤ x.length + machinePushBound tm * m := by
  letI : DecidableEq tm.K := tm.kDecidableEq
  have hs := stack_length_le_of_evalsToInTime tm h tm.k₁
  rw [initList_stk, haltList_stk, Function.update_self] at hs
  refine hs.trans (Nat.add_le_add_right ?_ _)
  by_cases hk : tm.k₁ = tm.k₀
  · rw [hk, Function.update_self]
  · rw [Function.update_of_ne hk]
    exact Nat.zero_le _

theorem polynomial_eval_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b hab
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      gcongr

/-- **Composition.** When `f` and `g` are computed in polynomial time, and the word between them has an alphabet with
at least one symbol, `g ∘ f` is computed in polynomial time. -/
noncomputable def compInPolyTime {α β γ αΓ βΓ γΓ : Type} [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ} (F : TM2ComputableInPolyTime ea eb f) (G : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) where
  tm :=
    letI : Fintype βΓ := @Fintype.ofEquiv _ _ G.tm.Γk₀Fin G.inputAlphabet
    joinTM F.tm G.tm F.outputAlphabet G.inputAlphabet
  inputAlphabet := F.inputAlphabet
  outputAlphabet := G.outputAlphabet
  time := F.time + (2 * (Polynomial.X + Polynomial.C (machinePushBound F.tm) * F.time) + 2) +
    G.time.comp (Polynomial.X + Polynomial.C (machinePushBound F.tm) * F.time)
  outputsFun a := by
    letI : Fintype βΓ := @Fintype.ofEquiv _ _ G.tm.Γk₀Fin G.inputAlphabet
    have h₁ := F.outputsFun a
    have h₂ := G.outputsFun (f a)
    have hlen := output_length_le F.tm h₁
    simp only [List.length_map] at hlen
    have hw : ((eb (f a)).map F.outputAlphabet.invFun).map (fun c => G.inputAlphabet.symm (F.outputAlphabet c)) =
        (eb (f a)).map G.inputAlphabet.invFun := by
      simp [Function.comp_def]
    rw [← hw] at h₂
    refine evalsMono (join_outputsInTime F.outputAlphabet G.inputAlphabet h₁ h₂) ?_
    have hm : G.time.eval _ ≤ G.time.eval _ := polynomial_eval_mono G.time hlen
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_ofNat, List.length_map]
    omega

/-- Polynomial-time functions on words of bits compose. -/
theorem IsPolyTimeStringFunction.comp {f g : List Bool → List Bool} (hg : IsPolyTimeStringFunction g)
    (hf : IsPolyTimeStringFunction f) : IsPolyTimeStringFunction (g ∘ f) :=
  ⟨compInPolyTime hf.some hg.some⟩

/-- **A reduces to B in polynomial time, and B is in P. Then A is in P.** -/
theorem P_of_reduces_to_P {A B : DecisionProblem} (hAB : PolyTimeManyOneReduces A B) (hB : B ∈ P) : A ∈ P := by
  obtain ⟨f, ⟨F⟩, h⟩ := hAB
  obtain ⟨G⟩ := hB
  have e : A = B ∘ f := funext fun x => Bool.eq_iff_iff.mpr (h x)
  rw [e]
  exact ⟨compInPolyTime F G⟩

/-- Every problem reduces to itself. -/
theorem PolyTimeManyOneReduces.refl (A : DecisionProblem) : PolyTimeManyOneReduces A A :=
  ⟨id, ⟨idComputableInPolyTime _⟩, fun _ => Iff.rfl⟩

/-- Two reductions in a row are a reduction. -/
theorem PolyTimeManyOneReduces.trans {A B C : DecisionProblem} (hAB : PolyTimeManyOneReduces A B)
    (hBC : PolyTimeManyOneReduces B C) : PolyTimeManyOneReduces A C := by
  obtain ⟨f, hf, h⟩ := hAB
  obtain ⟨g, hg, h'⟩ := hBC
  exact ⟨g ∘ f, hg.comp hf, fun x => (h x).trans (h' (f x))⟩

end ComplexityClasses
