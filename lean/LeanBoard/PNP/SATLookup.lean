import LeanBoard.Defs.SAT
import LeanBoard.PNP.TableMachine
import Mathlib.Tactic.Linarith

/-!
# The machine that puts values into a formula

The machine `lookTM` reads the signs of a formula and a list of names. For each literal it walks once through the list
and compares each entry with the name of the literal. A variable is true when its name is in the list. The machine
writes whether the literal is true, and a mark (`none`) for each end of a clause. It works on every row of signs, also
on one that is no formula. Its time is quadratic: `lookInPolyTime`.

The functions `walk` and `values` say what the machine does, step by step. What this means for a formula is in
`SATCheck.lean`.
-/

namespace ComplexityClasses

open Turing StateTransition

/-! ## What the machine computes -/

/-- One walk through the list. An entry is a row of `some b` and then `none`. `n` is the part of the name that is still
to be compared, `r` the part that has been (back to front), `ok` says whether this entry agrees so far, and `f` whether
the name was found before. -/
def walk : List (Option Bool) → List Bool → List Bool → Bool → Bool → Bool
  | [], _, _, _, f => f
  | some b :: L, c :: n, r, ok, f => walk L n (c :: r) (ok && c == b) f
  | some _ :: L, [], r, _, f => walk L [] r false f
  | none :: L, [], r, ok, f => walk L r.reverse [] true (f || ok)
  | none :: L, c :: n, r, _, f => walk L (r.reverse ++ c :: n) [] true f

/-- The value of a literal. `N` are its bits back to front, so the first one says whether it is a variable or its
opposite. -/
def litValue (L : List (Option Bool)) (N : List Bool) : Bool := walk L N.tail [] true false == N.headD false

/-- The values of all literals and a mark for each end of a clause, the last one in front of `O`. -/
def values (L : List (Option Bool)) : List Token → List Bool → List (Option Bool) → List (Option Bool)
  | [], _, O => O
  | .bit b :: X, N, O => values L X (b :: N) O
  | .endLiteral :: X, N, O => values L X [] (some (litValue L N) :: O)
  | .endClause :: X, N, O => values L X N (none :: O)

/-! ## The table -/

/-- The stacks: the input; the formula back to front, and in order; the list, and the part of it that was walked
through; the name, and the part of it that was compared; the answer. -/
inductive LookStack
  | inp | formBack | form | list | listDone | name | nameDone | out
  deriving DecidableEq, Fintype

/-- The labels. `s` is the last bit of the literal, `f` says whether the name was found, `ok` whether this entry agrees
so far, and `b` is a bit of the entry. -/
inductive LookLabel
  | split | turn | read | sign
  | entry (s f ok : Bool)
  | compare (s f ok b : Bool)
  | entryEnd (s f ok : Bool)
  | nameBack (s f : Bool)
  | clearName (s f : Bool)
  | clearDone (s f : Bool)
  | listBack | clearList | clearRest
  deriving DecidableEq, Fintype

def LookAlphabet : LookStack → Type
  | .inp => Token ⊕ Option Bool
  | .formBack | .form => Token
  | .list | .listDone | .out => Option Bool
  | .name | .nameDone => Bool

/-- What the machine can remember from one stack. -/
inductive LookSym
  | sign (t : Token)
  | item (o : Option Bool)
  | bit (b : Bool)
  deriving DecidableEq, Fintype

def lookSrc : LookLabel → LookStack
  | .split => .inp
  | .turn => .formBack
  | .read => .form
  | .sign => .name
  | .entry _ _ _ => .list
  | .compare _ _ _ _ => .name
  | .entryEnd _ _ _ => .name
  | .nameBack _ _ => .nameDone
  | .clearName _ _ => .name
  | .clearDone _ _ => .nameDone
  | .listBack => .listDone
  | .clearList => .list
  | .clearRest => .name

def lookRead : ∀ l, Option (LookAlphabet (lookSrc l)) → Option LookSym
  | .split, o => Option.map (Sum.elim LookSym.sign LookSym.item) o
  | .turn, o | .read, o => Option.map LookSym.sign o
  | .entry _ _ _, o | .listBack, o | .clearList, o => Option.map LookSym.item o
  | .sign, o | .compare _ _ _ _, o | .entryEnd _ _ _, o | .nameBack _ _, o | .clearName _ _, o | .clearDone _ _, o
  | .clearRest, o => Option.map LookSym.bit o

def lookAct : LookLabel → Option LookSym → List (Σ k, LookAlphabet k) × Option LookLabel
  | .split, some (.sign t) => ([⟨.formBack, t⟩], some .split)
  | .split, some (.item o) => ([⟨.list, o⟩], some .split)
  | .split, _ => ([], some .turn)
  | .turn, some (.sign t) => ([⟨.form, t⟩], some .turn)
  | .turn, _ => ([], some .read)
  | .read, some (.sign (.bit b)) => ([⟨.name, b⟩], some .read)
  | .read, some (.sign .endLiteral) => ([], some .sign)
  | .read, some (.sign .endClause) => ([⟨.out, (none : Option Bool)⟩], some .read)
  | .read, _ => ([], some .clearList)
  | .sign, some (.bit s) => ([], some (.entry s false true))
  | .sign, _ => ([], some (.entry false false true))
  | .entry s f ok, some (.item (some b)) => ([⟨.listDone, some b⟩], some (.compare s f ok b))
  | .entry s f ok, some (.item none) => ([⟨.listDone, (none : Option Bool)⟩], some (.entryEnd s f ok))
  | .entry s f _, _ => ([], some (.clearName s f))
  | .compare s f ok b, some (.bit c) => ([⟨.nameDone, c⟩], some (.entry s f (ok && c == b)))
  | .compare s f _ _, _ => ([], some (.entry s f false))
  | .entryEnd s f _, some (.bit c) => ([⟨.name, c⟩], some (.nameBack s f))
  | .entryEnd s f ok, _ => ([], some (.nameBack s (f || ok)))
  | .nameBack s f, some (.bit c) => ([⟨.name, c⟩], some (.nameBack s f))
  | .nameBack s f, _ => ([], some (.entry s f true))
  | .clearName s f, some _ => ([], some (.clearName s f))
  | .clearName s f, none => ([], some (.clearDone s f))
  | .clearDone s f, some _ => ([], some (.clearDone s f))
  | .clearDone s f, none => ([⟨.out, some (f == s)⟩], some .listBack)
  | .listBack, some (.item o) => ([⟨.list, o⟩], some .listBack)
  | .listBack, _ => ([], some .read)
  | .clearList, some _ => ([], some .clearList)
  | .clearList, none => ([], some .clearRest)
  | .clearRest, some _ => ([], some .clearRest)
  | .clearRest, none => ([], none)

instance : Fintype (LookAlphabet .inp) := inferInstanceAs (Fintype (Token ⊕ Option Bool))

noncomputable def lookTM : FinTM2 :=
  tableTM .inp .out LookLabel.split (none : Option LookSym) lookSrc lookRead lookAct

def lookStacks (inp : List (Token ⊕ Option Bool)) (formBack form : List Token) (list listDone : List (Option Bool))
    (name nameDone : List Bool) (out : List (Option Bool)) : ∀ k, List (LookAlphabet k)
  | .inp => inp
  | .formBack => formBack
  | .form => form
  | .list => list
  | .listDone => listDone
  | .name => name
  | .nameDone => nameDone
  | .out => out

noncomputable def lookCfg (l : Option LookLabel) (inp : List (Token ⊕ Option Bool)) (formBack form : List Token)
    (list listDone : List (Option Bool)) (name nameDone : List Bool) (out : List (Option Bool)) : lookTM.Cfg :=
  tableCfg .inp .out LookLabel.split (none : Option LookSym) lookSrc lookRead lookAct l
    (lookStacks inp formBack form list listDone name nameDone out)

/-- One step of `lookTM`, read off the table. -/
macro "look_step" : tactic =>
  `(tactic| exact tableStep _ _ _ _ _ _ _ rfl (by rintro (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl))

/-! ## The runs -/

/-- The input is taken apart, and the formula is turned round. -/
noncomputable def lookSplit (X : List Token) (w : List (Option Bool)) :
    EvalsToInTime lookTM.step (lookCfg (some .split) (X.map .inl ++ w.map .inr) [] [] [] [] [] [] [])
      (some (lookCfg (some .read) [] [] X w.reverse [] [] [] [])) (2 * X.length + w.length + 2) := by
  have h1 := loopRun (f := lookTM.step) (fun (r d : List Token) =>
    lookCfg (some .split) (r.map .inl ++ w.map .inr) d [] [] [] [] [] []) 1 (fun c r d => by look_step) X []
  have h2 := loopRun (f := lookTM.step) (fun (r d : List (Option Bool)) =>
    lookCfg (some .split) (r.map .inr) (X.reverse ++ []) [] d [] [] [] []) 1 (fun c r d => by look_step) w []
  have h3 : EvalsToInTime lookTM.step
      (lookCfg (some .split) [] (X.reverse ++ []) [] (w.reverse ++ []) [] [] [] [])
      (some (lookCfg (some .turn) [] (X.reverse ++ []) [] (w.reverse ++ []) [] [] [] [])) 1 := by look_step
  have h4 := loopRun (f := lookTM.step) (fun (r d : List Token) =>
    lookCfg (some .turn) [] r d (w.reverse ++ []) [] [] [] []) 1 (fun c r d => by look_step) (X.reverse ++ []) []
  have h5 : EvalsToInTime lookTM.step
      (lookCfg (some .turn) [] [] ((X.reverse ++ []).reverse ++ []) (w.reverse ++ []) [] [] [] [])
      (some (lookCfg (some .read) [] [] ((X.reverse ++ []).reverse ++ []) (w.reverse ++ []) [] [] [] [])) 1 := by
    look_step
  have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3) h4) h5
  simp only [List.append_nil, List.reverse_reverse] at h
  exact evalsMono h (by simp only [List.length_reverse]; omega)

/-- The compared part of the name goes back, and the next entry begins. -/
noncomputable def lookNameBack (X : List Token) (L D : List (Option Bool)) (n r : List Bool) (O : List (Option Bool))
    (s f : Bool) :
    EvalsToInTime lookTM.step (lookCfg (some (.nameBack s f)) [] [] X L D n r O)
      (some (lookCfg (some (.entry s f true)) [] [] X L D (r.reverse ++ n) [] O)) (r.length + 1) := by
  have h1 := loopRun (f := lookTM.step) (fun (r d : List Bool) =>
    lookCfg (some (.nameBack s f)) [] [] X L D (d ++ n) r O) 1 (fun c r d => by look_step) r []
  have h2 : EvalsToInTime lookTM.step (lookCfg (some (.nameBack s f)) [] [] X L D (r.reverse ++ [] ++ n) [] O)
      (some (lookCfg (some (.entry s f true)) [] [] X L D (r.reverse ++ [] ++ n) [] O)) 1 := by look_step
  have h := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
  rw [List.append_nil] at h
  exact evalsMono h (by omega)

/-- One walk through the list. What is left of the name lies on two stacks. -/
theorem lookWalk (X : List Token) (O : List (Option Bool)) (s : Bool) (L : List (Option Bool)) :
    ∀ (D : List (Option Bool)) (n r : List Bool) (ok f : Bool), ∃ n' r' : List Bool,
      n'.length + r'.length = n.length + r.length ∧
      Nonempty (EvalsToInTime lookTM.step (lookCfg (some (.entry s f ok)) [] [] X L D n r O)
        (some (lookCfg (some (.clearName s (walk L n r ok f))) [] [] X [] (L.reverse ++ D) n' r' O))
        (4 * L.length + r.length + 1)) := by
  induction L with
  | nil =>
      intro D n r ok f
      refine ⟨n, r, rfl, ⟨evalsMono (m := 1) ?_ (by omega)⟩⟩
      look_step
  | cons o L ih =>
      intro D n r ok f
      rcases o with _ | b
      · rcases n with _ | ⟨c, n⟩
        · obtain ⟨n', r', hl, ⟨h⟩⟩ := ih (none :: D) (r.reverse ++ []) [] true (f || ok)
          refine ⟨n', r', by simpa using hl, ⟨?_⟩⟩
          have h1 : EvalsToInTime lookTM.step (lookCfg (some (.entry s f ok)) [] [] X (none :: L) D [] r O)
              (some (lookCfg (some (.entryEnd s f ok)) [] [] X L (none :: D) [] r O)) 1 := by look_step
          have h2 : EvalsToInTime lookTM.step (lookCfg (some (.entryEnd s f ok)) [] [] X L (none :: D) [] r O)
              (some (lookCfg (some (.nameBack s (f || ok))) [] [] X L (none :: D) [] r O)) 1 := by look_step
          have h3 := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
            h1 h2) (lookNameBack X L (none :: D) [] r O s (f || ok))) h
          rw [List.append_nil] at h3
          rw [walk, List.reverse_cons, List.append_assoc]
          exact evalsMono h3 (by simp only [List.length_cons, List.length_nil]; omega)
        · obtain ⟨n', r', hl, ⟨h⟩⟩ := ih (none :: D) (r.reverse ++ c :: n) [] true f
          refine ⟨n', r', by simp only [List.length_append, List.length_reverse, List.length_nil] at hl; omega, ⟨?_⟩⟩
          have h1 : EvalsToInTime lookTM.step (lookCfg (some (.entry s f ok)) [] [] X (none :: L) D (c :: n) r O)
              (some (lookCfg (some (.entryEnd s f ok)) [] [] X L (none :: D) (c :: n) r O)) 1 := by look_step
          have h2 : EvalsToInTime lookTM.step (lookCfg (some (.entryEnd s f ok)) [] [] X L (none :: D) (c :: n) r O)
              (some (lookCfg (some (.nameBack s f)) [] [] X L (none :: D) (c :: n) r O)) 1 := by look_step
          have h3 := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
            h1 h2) (lookNameBack X L (none :: D) (c :: n) r O s f)) h
          rw [walk, List.reverse_cons, List.append_assoc]
          exact evalsMono h3 (by simp only [List.length_cons, List.length_nil]; omega)
      · have h1 : EvalsToInTime lookTM.step (lookCfg (some (.entry s f ok)) [] [] X (some b :: L) D n r O)
            (some (lookCfg (some (.compare s f ok b)) [] [] X L (some b :: D) n r O)) 1 := by look_step
        rcases n with _ | ⟨c, n⟩
        · obtain ⟨n', r', hl, ⟨h⟩⟩ := ih (some b :: D) [] r false f
          refine ⟨n', r', hl, ⟨?_⟩⟩
          have h2 : EvalsToInTime lookTM.step (lookCfg (some (.compare s f ok b)) [] [] X L (some b :: D) [] r O)
              (some (lookCfg (some (.entry s f false)) [] [] X L (some b :: D) [] r O)) 1 := by look_step
          have h3 := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h
          rw [walk, List.reverse_cons, List.append_assoc]
          exact evalsMono h3 (by simp only [List.length_cons]; omega)
        · obtain ⟨n', r', hl, ⟨h⟩⟩ := ih (some b :: D) n (c :: r) (ok && c == b) f
          refine ⟨n', r', by simp only [List.length_cons] at hl ⊢; omega, ⟨?_⟩⟩
          have h2 : EvalsToInTime lookTM.step (lookCfg (some (.compare s f ok b)) [] [] X L (some b :: D) (c :: n) r O)
              (some (lookCfg (some (.entry s f (ok && c == b))) [] [] X L (some b :: D) n (c :: r) O)) 1 := by
            look_step
          have h3 := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h
          rw [walk, List.reverse_cons, List.append_assoc]
          exact evalsMono h3 (by simp only [List.length_cons]; omega)

/-- After the walk: the name is thrown away, the value is written, and the list is put back. -/
noncomputable def lookWrite (X : List Token) (D : List (Option Bool)) (n r : List Bool) (O : List (Option Bool))
    (s f : Bool) :
    EvalsToInTime lookTM.step (lookCfg (some (.clearName s f)) [] [] X [] D n r O)
      (some (lookCfg (some .read) [] [] X D.reverse [] [] [] (some (f == s) :: O)))
      (n.length + r.length + D.length + 3) := by
  have h1 := loopRun (f := lookTM.step) (fun (n _ : List Bool) =>
    lookCfg (some (.clearName s f)) [] [] X [] D n r O) 1 (fun c r d => by look_step) n []
  have h2 : EvalsToInTime lookTM.step (lookCfg (some (.clearName s f)) [] [] X [] D [] r O)
      (some (lookCfg (some (.clearDone s f)) [] [] X [] D [] r O)) 1 := by look_step
  have h3 := loopRun (f := lookTM.step) (fun (r _ : List Bool) =>
    lookCfg (some (.clearDone s f)) [] [] X [] D [] r O) 1 (fun c r d => by look_step) r []
  have h4 : EvalsToInTime lookTM.step (lookCfg (some (.clearDone s f)) [] [] X [] D [] [] O)
      (some (lookCfg (some .listBack) [] [] X [] D [] [] (some (f == s) :: O))) 1 := by look_step
  have h5 := loopRun (f := lookTM.step) (fun (r d : List (Option Bool)) =>
    lookCfg (some .listBack) [] [] X d r [] [] (some (f == s) :: O)) 1 (fun c r d => by look_step) D []
  have h6 : EvalsToInTime lookTM.step
      (lookCfg (some .listBack) [] [] X (D.reverse ++ []) [] [] [] (some (f == s) :: O))
      (some (lookCfg (some .read) [] [] X (D.reverse ++ []) [] [] [] (some (f == s) :: O))) 1 := by look_step
  have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3) h4) h5) h6
  rw [List.append_nil] at h
  exact evalsMono h (by omega)

/-- One literal: from its end sign to the written value. -/
theorem lookLiteral (X : List Token) (L : List (Option Bool)) (N : List Bool) (O : List (Option Bool)) :
    Nonempty (EvalsToInTime lookTM.step (lookCfg (some .read) [] [] (.endLiteral :: X) L [] N [] O)
      (some (lookCfg (some .read) [] [] X L [] [] [] (some (litValue L N) :: O))) (5 * L.length + N.length + 6)) := by
  have h1 : EvalsToInTime lookTM.step (lookCfg (some .read) [] [] (.endLiteral :: X) L [] N [] O)
      (some (lookCfg (some .sign) [] [] X L [] N [] O)) 1 := by look_step
  have h2 : EvalsToInTime lookTM.step (lookCfg (some .sign) [] [] X L [] N [] O)
      (some (lookCfg (some (.entry (N.headD false) false true)) [] [] X L [] N.tail [] O)) 1 := by
    cases N with
    | nil => look_step
    | cons s n => look_step
  obtain ⟨n', r', hl, ⟨h3⟩⟩ := lookWalk X O (N.headD false) L [] N.tail [] true false
  have h4 := lookWrite X (L.reverse ++ []) n' r' O (N.headD false) (walk L N.tail [] true false)
  have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    h1 h2) h3) h4
  rw [List.append_nil, List.reverse_reverse] at h
  exact ⟨evalsMono h (by
    simp only [List.length_reverse, List.length_tail, List.length_nil] at hl ⊢
    omega)⟩

/-- The whole formula is read, and then all other stacks are cleared. -/
theorem lookFormula (L : List (Option Bool)) (M : ℕ) (X : List Token) : ∀ (N : List Bool) (O : List (Option Bool)),
    N.length + X.length ≤ M →
    Nonempty (EvalsToInTime lookTM.step (lookCfg (some .read) [] [] X L [] N [] O)
      (some (lookCfg none [] [] [] [] [] [] [] (values L X N O)))
      (X.length * (5 * L.length + M + 6) + (L.length + M + 3))) := by
  induction X with
  | nil =>
      intro N O hM
      have h1 : EvalsToInTime lookTM.step (lookCfg (some .read) [] [] [] L [] N [] O)
          (some (lookCfg (some .clearList) [] [] [] L [] N [] O)) 1 := by look_step
      have h2 := loopRun (f := lookTM.step) (fun (r _ : List (Option Bool)) =>
        lookCfg (some .clearList) [] [] [] r [] N [] O) 1 (fun c r d => by look_step) L []
      have h3 : EvalsToInTime lookTM.step (lookCfg (some .clearList) [] [] [] [] [] N [] O)
          (some (lookCfg (some .clearRest) [] [] [] [] [] N [] O)) 1 := by look_step
      have h4 := loopRun (f := lookTM.step) (fun (r _ : List Bool) =>
        lookCfg (some .clearRest) [] [] [] [] [] r [] O) 1 (fun c r d => by look_step) N []
      have h5 : EvalsToInTime lookTM.step (lookCfg (some .clearRest) [] [] [] [] [] [] [] O)
          (some (lookCfg none [] [] [] [] [] [] [] O)) 1 := by look_step
      have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
        (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3) h4) h5
      exact ⟨evalsMono h (by simp only [List.length_nil] at hM ⊢; omega)⟩
  | cons a X ih =>
      intro N O hM
      rw [List.length_cons] at hM
      rcases a with b | _ | _
      · obtain ⟨h⟩ := ih (b :: N) O (by rw [List.length_cons]; omega)
        have h1 : EvalsToInTime lookTM.step (lookCfg (some .read) [] [] (.bit b :: X) L [] N [] O)
            (some (lookCfg (some .read) [] [] X L [] (b :: N) [] O)) 1 := by look_step
        exact ⟨evalsMono (EvalsToInTime.trans _ _ _ _ _ _ h1 h) (by
          rw [List.length_cons, Nat.add_one_mul X.length]; omega)⟩
      · obtain ⟨h⟩ := ih [] (some (litValue L N) :: O) (by rw [List.length_nil]; omega)
        obtain ⟨h1⟩ := lookLiteral X L N O
        exact ⟨evalsMono (EvalsToInTime.trans _ _ _ _ _ _ h1 h) (by
          rw [List.length_cons, Nat.add_one_mul X.length]; omega)⟩
      · obtain ⟨h⟩ := ih N (none :: O) (by omega)
        have h1 : EvalsToInTime lookTM.step (lookCfg (some .read) [] [] (.endClause :: X) L [] N [] O)
            (some (lookCfg (some .read) [] [] X L [] N [] (none :: O))) 1 := by look_step
        exact ⟨evalsMono (EvalsToInTime.trans _ _ _ _ _ _ h1 h) (by
          rw [List.length_cons, Nat.add_one_mul X.length]; omega)⟩

/-- **The values of a formula are found in polynomial time**, in at most `5 n² + 10 n + 5` steps for `n` symbols. -/
theorem lookInPolyTime : Nonempty (TM2ComputableInPolyTime
    (fun a : List Token × List (Option Bool) => a.1.map Sum.inl ++ a.2.map Sum.inr) (fun O : List (Option Bool) => O)
    (fun a => values a.2.reverse a.1 [] [])) := by
  have key : ∀ a : List Token × List (Option Bool), Nonempty (TM2OutputsInTime lookTM
      (a.1.map Sum.inl ++ a.2.map Sum.inr)
      (some (values a.2.reverse a.1 [] []))
      ((5 * Polynomial.X ^ 2 + 10 * Polynomial.X + 5 : Polynomial ℕ).eval
        (a.1.map Sum.inl ++ a.2.map Sum.inr : List (Token ⊕ Option Bool)).length)) := by
    rintro ⟨X, w⟩
    obtain ⟨h2⟩ := lookFormula w.reverse X.length X [] [] (by simp)
    have h := EvalsToInTime.trans _ _ _ _ _ _ (lookSplit X w) h2
    refine ⟨tableOutputs _ _ _ _ _ _ _ (evalsMono h ?_) (by rintro (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl)
      (by rintro (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl)⟩
    simp only [List.length_append, List.length_map, List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    nlinarith [Nat.zero_le (X.length * w.length), Nat.zero_le (X.length * X.length),
      Nat.zero_le (w.length * w.length)]
  exact ⟨{
    tm := lookTM
    inputAlphabet := Equiv.refl (Token ⊕ Option Bool)
    outputAlphabet := Equiv.refl (Option Bool)
    time := 5 * Polynomial.X ^ 2 + 10 * Polynomial.X + 5
    outputsFun := fun a => outputsRefl (key a).some }⟩

end ComplexityClasses
