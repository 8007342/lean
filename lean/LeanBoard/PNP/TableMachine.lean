import LeanBoard.PNP.Composition

/-!
# Machines written as tables

A line of the table says: at this label take the top symbol from that stack, and for each symbol (or for the empty
stack) push these symbols and go to that label. `tableStmt` turns one line into a program of Mathlib's machine, and
`tableStmt_stepAux` says that one step does what the line says. `loopRun` counts the steps of a loop.
-/

namespace ComplexityClasses

open Turing StateTransition

section Table

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ ρ : Type} [DecidableEq ρ]

/-- Push these symbols, the first of the list first. -/
def pushAll : List (Σ k, Γ k) → (∀ k, List (Γ k)) → ∀ k, List (Γ k)
  | [], S => S
  | ⟨k, c⟩ :: L, S => pushAll L (Function.update S k (c :: S k))

def pushStmt : List (Σ k, Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | ⟨k, c⟩ :: L, q => .push k (fun _ => c) (pushStmt L q)

omit [DecidableEq ρ] in
theorem pushStmt_stepAux (L : List (Σ k, Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (pushStmt L q) v S = TM2.stepAux q v (pushAll L S) := by
  induction L generalizing S with
  | nil => rfl
  | cons a L ih => exact ih _

def jumpStmt : Option Λ → TM2.Stmt Γ Λ σ
  | none => .halt
  | some l => .goto fun _ => l

/-- Compare the remembered symbol with each one in the list, and do what the table says for it. -/
def dispatch (r₀ : ρ) (act : ρ → List (Σ k, Γ k) × Option Λ) : List ρ → TM2.Stmt Γ Λ (σ × ρ)
  | [] => .halt
  | r :: rs => .branch (fun s => decide (s.2 = r))
      (.load (fun s => (s.1, r₀)) (pushStmt (act r).1 (jumpStmt (act r).2))) (dispatch r₀ act rs)

theorem dispatch_stepAux (r₀ : ρ) (act : ρ → List (Σ k, Γ k) × Option Λ) (rs : List ρ) (v : σ) (r : ρ) (hr : r ∈ rs)
    (S : ∀ k, List (Γ k)) :
    TM2.stepAux (dispatch r₀ act rs) (v, r) S = ⟨(act r).2, (v, r₀), pushAll (act r).1 S⟩ := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
      by_cases h : r = a
      · subst h
        simp only [dispatch, TM2.stepAux, decide_true, cond_true, pushStmt_stepAux]
        cases (act r).2 <;> rfl
      · simp only [dispatch, TM2.stepAux, h, decide_false, cond_false]
        exact ih ((List.mem_cons.mp hr).resolve_left h)

/-- One line of the table: take a symbol from the stack `src`, remember what `read` makes of it, and act on that. -/
noncomputable def tableStmt [Fintype ρ] (r₀ : ρ) (src : K) (read : Option (Γ src) → ρ)
    (act : ρ → List (Σ k, Γ k) × Option Λ) : TM2.Stmt Γ Λ (σ × ρ) :=
  .pop src (fun s o => (s.1, read o)) (dispatch r₀ act Finset.univ.toList)

theorem tableStmt_stepAux [Fintype ρ] (r₀ : ρ) (src : K) (read : Option (Γ src) → ρ)
    (act : ρ → List (Σ k, Γ k) × Option Λ) (v : σ) (r : ρ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (tableStmt r₀ src read act) (v, r) S =
      ⟨(act (read (S src).head?)).2, (v, r₀),
        pushAll (act (read (S src).head?)).1 (Function.update S src (S src).tail)⟩ :=
  dispatch_stepAux r₀ act _ v _ (by simp) _

end Table

/-- When the alphabet of a machine is the wanted one already, no symbol has to be translated. -/
def outputsRefl {tm : FinTM2} {x : List (tm.Γ tm.k₀)} {y : List (tm.Γ tm.k₁)} {m : ℕ}
    (h : TM2OutputsInTime tm x (some y) m) :
    TM2OutputsInTime tm (x.map (Equiv.refl _).invFun) (some (y.map (Equiv.refl _).invFun)) m := by
  rw [show x.map (Equiv.refl _).invFun = x from List.map_id _, show y.map (Equiv.refl _).invFun = y from List.map_id _]
  exact h

section TableTM

variable {K Λ ρ : Type} [DecidableEq K] [Fintype K] [Fintype Λ] [DecidableEq ρ] [Fintype ρ]
  {Γ : K → Type} (k₀ k₁ : K) [Fintype (Γ k₀)] (main : Λ) (r₀ : ρ) (src : Λ → K)
  (read : ∀ l, Option (Γ (src l)) → ρ) (act : Λ → ρ → List (Σ k, Γ k) × Option Λ)

/-- The machine of a table. It halts where the table names no next label. -/
noncomputable def tableTM : FinTM2 where
  K := K
  k₀ := k₀
  k₁ := k₁
  Γ := Γ
  Λ := Λ
  main := main
  σ := Unit × ρ
  initialState := ((), r₀)
  m l := tableStmt r₀ (src l) (read l) (act l)

/-- The table machine at a label, with these stacks. -/
noncomputable def tableCfg (l : Option Λ) (S : ∀ k, List (Γ k)) : (tableTM k₀ k₁ main r₀ src read act).Cfg :=
  ⟨l, ((), r₀), S⟩

theorem tableTM_step (l : Λ) (S : ∀ k, List (Γ k)) :
    (tableTM k₀ k₁ main r₀ src read act).step (tableCfg k₀ k₁ main r₀ src read act (some l) S) =
      some (tableCfg k₀ k₁ main r₀ src read act (act l (read l (S (src l)).head?)).2
        (pushAll (act l (read l (S (src l)).head?)).1 (Function.update S (src l) (S (src l)).tail))) :=
  congrArg some (tableStmt_stepAux r₀ (src l) (read l) (act l) () r₀ S)

/-- One step of the table machine, when the table says where it goes. -/
noncomputable def tableStep {l : Λ} {S : ∀ k, List (Γ k)} {l' : Option Λ} {S' : ∀ k, List (Γ k)}
    (hl : (act l (read l (S (src l)).head?)).2 = l')
    (hS : ∀ k, pushAll (act l (read l (S (src l)).head?)).1 (Function.update S (src l) (S (src l)).tail) k = S' k) :
    EvalsToInTime (tableTM k₀ k₁ main r₀ src read act).step (tableCfg k₀ k₁ main r₀ src read act (some l) S)
      (some (tableCfg k₀ k₁ main r₀ src read act l' S')) 1 :=
  evalsToInTimeOneStep _ _ _ (by rw [tableTM_step, hl, funext hS])

/-- A run between the right stacks at the start and at the end is a computation. -/
noncomputable def tableOutputs {x : List (Γ k₀)} {y : List (Γ k₁)} {S S' : ∀ k, List (Γ k)} {m : ℕ}
    (h : EvalsToInTime (tableTM k₀ k₁ main r₀ src read act).step (tableCfg k₀ k₁ main r₀ src read act (some main) S)
      (some (tableCfg k₀ k₁ main r₀ src read act none S')) m)
    (hS : ∀ k, Function.update (fun _ => []) k₀ x k = S k) (hS' : ∀ k, Function.update (fun _ => []) k₁ y k = S' k) :
    TM2OutputsInTime (tableTM k₀ k₁ main r₀ src read act) x (some y) m := by
  have e : initList (tableTM k₀ k₁ main r₀ src read act) x = tableCfg k₀ k₁ main r₀ src read act (some main) S :=
    congrArg (TM2.Cfg.mk _ _) ((initList_stk (tableTM k₀ k₁ main r₀ src read act) x).trans (funext hS))
  have e' : haltList (tableTM k₀ k₁ main r₀ src read act) y = tableCfg k₀ k₁ main r₀ src read act none S' :=
    congrArg (TM2.Cfg.mk _ _) ((haltList_stk (tableTM k₀ k₁ main r₀ src read act) y).trans (funext hS'))
  rw [← e, ← e'] at h
  exact h

end TableTM

/-- A loop: each round takes one symbol from the word that is left, puts it on the word that is done, and needs at most
`m` steps. -/
def loopRun {C α : Type} {f : C → Option C} (T : List α → List α → C) (m : ℕ)
    (h : ∀ c r d, EvalsToInTime f (T (c :: r) d) (some (T r (c :: d))) m) (w d : List α) :
    EvalsToInTime f (T w d) (some (T [] (w.reverse ++ d))) (w.length * m) := by
  induction w generalizing d with
  | nil => exact evalsMono (EvalsToInTime.refl f _) (Nat.zero_le _)
  | cons c w ih =>
      have := EvalsToInTime.trans _ _ _ _ _ _ (h c w d) (ih (c :: d))
      rw [List.reverse_cons, List.append_assoc]
      exact evalsMono this (by rw [List.length_cons, Nat.succ_mul])

/-! ## The words between the machines -/

/-- The symbols of the words between the machines: a counting mark, a bit of the first word, a bit of the second. -/
inductive Sym
  | mark
  | fst (b : Bool)
  | snd (b : Bool)
  deriving DecidableEq, Fintype, Inhabited

/-- Two words and a number: first the number, as that many marks, then the first word, then the second. -/
abbrev Counted : Type := List Bool × List Bool × ℕ

def Counted.encode (a : Counted) : List Sym :=
  List.replicate a.2.2 .mark ++ (a.1.map .fst ++ a.2.1.map .snd)

theorem Counted.encode_length (a : Counted) : a.encode.length = a.2.2 + (a.1.length + a.2.1.length) := by
  simp [Counted.encode]

end ComplexityClasses
