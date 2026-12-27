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

/-- The new stacks: those of `G`, and one spare stack of bits. -/
def joinAlphabet (G : FinTM2) : G.K ⊕ Unit → Type
  | .inl k => G.Γ k
  | .inr _ => Bool

def joinExtra {G : FinTM2} (T : ∀ k, List (G.Γ k)) (t : List Bool) : ∀ k, List (joinAlphabet G k)
  | .inl k => T k
  | .inr _ => t

/-- All stacks of the joined machine: `S` for `F`, `T` for `G`, and `t` on the spare stack. -/
def joinStacks {F G : FinTM2} (S : ∀ k, List (F.Γ k)) (T : ∀ k, List (G.Γ k)) (t : List Bool) :
    ∀ k, List (embedAlphabet F (joinAlphabet G) k) :=
  embedStacks S (joinExtra T t)

section Update

variable {F G : FinTM2} [DecidableEq F.K] [DecidableEq G.K] [DecidableEq (F.K ⊕ (G.K ⊕ Unit))]

theorem update_joinStacks_F (S : ∀ k, List (F.Γ k)) (T : ∀ k, List (G.Γ k)) (t : List Bool) (k : F.K)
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

theorem update_joinStacks_G (S : ∀ k, List (F.Γ k)) (T : ∀ k, List (G.Γ k)) (t : List Bool) (k : G.K)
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

theorem update_joinStacks_spare (S : ∀ k, List (F.Γ k)) (T : ∀ k, List (G.Γ k)) (t xs : List Bool) :
    Function.update (joinStacks S T t) (.inr (.inr ())) xs = joinStacks S T xs := by
  funext i
  rcases i with j | j | j
  · exact Function.update_of_ne (by simp) ..
  · exact Function.update_of_ne (by simp) ..
  · exact Function.update_self ..

end Update

/-! ## The program of the second machine and of the handoff -/

/-- The memory of the joined machine: that of `F`, that of `G`, and one bit in transit. -/
abbrev JoinState (F G : FinTM2) : Type := F.σ × (G.σ × Option Bool)

/-- The labels: those of `F`, those of `G`, and two for the handoff (`false`: to the spare stack, `true`: to `G`). -/
abbrev JoinLabel (F G : FinTM2) : Type := F.Λ ⊕ (G.Λ ⊕ Bool)

abbrev JoinStmt (F G : FinTM2) : Type := TM2.Stmt (embedAlphabet F (joinAlphabet G)) (JoinLabel F G) (JoinState F G)

/-- A statement of `G`, read on the stacks and the memory of the joined machine. -/
def joinStmt (F : FinTM2) {G : FinTM2} : TM2.Stmt G.Γ G.Λ G.σ → JoinStmt F G
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (joinStmt F q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (joinStmt F q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (joinStmt F q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (joinStmt F q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (joinStmt F q₁) (joinStmt F q₂)
  | .goto f => .goto (fun s => .inr (.inl (f s.2.1)))
  | .halt => .halt

/-- The handoff. `false`: take a symbol from the output stack of `F`, put its bit on the spare stack; when there is
none, go on. `true`: take a bit from the spare stack, put its symbol on the input stack of `G`; when there is none,
start `G`. -/
def handoffStmt (F G : FinTM2) (eF : F.Γ F.k₁ ≃ Bool) (eG : G.Γ G.k₀ ≃ Bool) : Bool → JoinStmt F G
  | false =>
      .pop (.inl F.k₁) (fun s o => (s.1, s.2.1, Option.map eF o)) <|
        .branch (fun s => s.2.2.isSome)
          (.push (.inr (.inr ())) (fun s => s.2.2.getD false) (.goto fun _ => .inr (.inr false)))
          (.goto fun _ => .inr (.inr true))
  | true =>
      .pop (.inr (.inr ())) (fun s o => (s.1, s.2.1, o)) <|
        .branch (fun s => s.2.2.isSome)
          (.push (.inr (.inl G.k₀)) (fun s => eG.symm (s.2.2.getD false)) (.goto fun _ => .inr (.inr true)))
          (.goto fun _ => .inr (.inl G.main))

/-- Everything that the joined machine does after `F`. -/
def joinProg (F G : FinTM2) (eF : F.Γ F.k₁ ≃ Bool) (eG : G.Γ G.k₀ ≃ Bool) : G.Λ ⊕ Bool → JoinStmt F G
  | .inl l => joinStmt F (G.m l)
  | .inr b => handoffStmt F G eF eG b

/-- Run `F`, carry its answer over, run `G`. -/
def joinTM (F G : FinTM2) (eF : F.Γ F.k₁ ≃ Bool) (eG : G.Γ G.k₀ ≃ Bool) : FinTM2 :=
  letI : DecidableEq G.K := G.kDecidableEq
  letI : Fintype G.K := G.kFin
  letI : Fintype G.Λ := G.ΛFin
  letI : Fintype G.σ := G.σFin
  letI : Fintype (embedAlphabet F (joinAlphabet G) (.inl F.k₀)) := F.Γk₀Fin
  embedTMRedirectHalt F (.inl G.k₁) (.inr false) (G.initialState, none) (joinProg F G eF eG)

/-! ## The handoff -/

section Handoff

variable {F G : FinTM2} (eF : F.Γ F.k₁ ≃ Bool) (eG : G.Γ G.k₀ ≃ Bool)

/-- The joined machine at a label `l` after `F`, with the memory of both machines at its start and `o` in transit. -/
def joinCfg (l : G.Λ ⊕ Bool) (o : Option Bool) (S : ∀ k, List (F.Γ k)) (T : ∀ k, List (G.Γ k)) (t : List Bool) :
    (joinTM F G eF eG).Cfg where
  l := some (.inr l)
  var := (F.initialState, G.initialState, o)
  stk := joinStacks S T t

section Lines

variable [DecidableEq F.K] [DecidableEq G.K] [DecidableEq (F.K ⊕ (G.K ⊕ Unit))]
  (v : F.σ) (v' : G.σ) (o : Option Bool) (S : ∀ k, List (F.Γ k)) (T : ∀ k, List (G.Γ k)) (t : List Bool)

/-- What one step of the first pass does, in terms of the word on the output stack of `F`. -/
theorem handoffStmt_away :
    TM2.stepAux (handoffStmt F G eF eG false) (v, v', o) (joinStacks S T t) =
      bif ((S F.k₁).head?.map eF).isSome then
        ⟨some (.inr (.inr false)), (v, v', (S F.k₁).head?.map eF),
          joinStacks (Function.update S F.k₁ (S F.k₁).tail) T (((S F.k₁).head?.map eF).getD false :: t)⟩
      else ⟨some (.inr (.inr true)), (v, v', (S F.k₁).head?.map eF),
          joinStacks (Function.update S F.k₁ (S F.k₁).tail) T t⟩ := by
  have e := update_joinStacks_F S T t F.k₁ (S F.k₁).tail
  refine congrArg₂ (cond _) (congrArg (TM2.Cfg.mk _ _) ?_) (congrArg (TM2.Cfg.mk _ _) e)
  exact (congrArg (fun s : ∀ k, List (embedAlphabet F (joinAlphabet G) k) => Function.update s (.inr (.inr ()))
    (((S F.k₁).head?.map eF).getD false :: s (.inr (.inr ())))) e).trans (update_joinStacks_spare ..)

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

theorem handoffStmt_back_cons (b : Bool) :
    TM2.stepAux (handoffStmt F G eF eG true) (v, v', o) (joinStacks S T (b :: t)) =
      ⟨some (.inr (.inr true)), (v, v', some b),
        joinStacks S (Function.update T G.k₀ (eG.symm b :: T G.k₀)) t⟩ := by
  have e := update_joinStacks_spare S T (b :: t) t
  refine congrArg (TM2.Cfg.mk _ _) ?_
  exact (congrArg (fun s : ∀ k, List (embedAlphabet F (joinAlphabet G) k) => Function.update s (.inr (.inl G.k₀)) (eG.symm b :: s (.inr (.inl G.k₀)))) e).trans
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
      exact (congrArg (TM2.stepAux (joinStmt F q) (v, v', o)) (update_joinStacks_G S T t k (f v' :: T k))).trans (ih _ _)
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
def evalsMono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m n : ℕ} (h : EvalsToInTime f a b m) (hmn : m ≤ n) :
    EvalsToInTime f a b n := ⟨h.toEvalsTo, h.steps_le_m.trans hmn⟩

/-- The first pass: the word on the output stack of `F` goes to the spare stack, in reversed order. -/
def awayRun [DecidableEq F.K] (T : ∀ k, List (G.Γ k)) (w : List (F.Γ F.k₁)) (S : ∀ k, List (F.Γ k)) (hw : S F.k₁ = w)
    (o : Option Bool) (t : List Bool) :
    EvalsToInTime (joinTM F G eF eG).step (joinCfg eF eG (.inr false) o S T t)
      (some (joinCfg eF eG (.inr true) none (Function.update S F.k₁ []) T ((w.map eF).reverse ++ t))) (w.length + 1) := by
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

/-- The second pass: the bits on the spare stack go to the input stack of `G`, and `G` starts. -/
def backRun [DecidableEq G.K] (S : ∀ k, List (F.Γ k)) (t : List Bool) (T : ∀ k, List (G.Γ k)) (o : Option Bool) :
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

end Handoff

end ComplexityClasses
