import LeanBoard.PNP.TableMachine
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Linarith

/-!
# Counting up to a polynomial

A word in the alphabet `Sym` holds two words `y`, `w` and a number `n`. Two small machines work on it: `succTM` adds one
to the number, `mulTM` multiplies it by the length of `y`. In a row they reach the value of any polynomial with natural
coefficients at the length of `y`: `exists_count`.
-/

namespace ComplexityClasses

open Turing StateTransition

/-! ## Add one -/

/-- Two stacks: the word, and one that stays empty, so that the step takes nothing away. -/
noncomputable def succTM : FinTM2 :=
  tableTM (K := Bool) (Λ := Unit) (Γ := fun _ => Sym) false false () (none : Option Sym) (fun _ => true)
    (fun _ o => o) (fun _ _ => ([⟨false, .mark⟩], none))

noncomputable def succRun (a : List Sym) : TM2OutputsInTime succTM a (some (.mark :: a)) 1 :=
  tableOutputs _ _ _ _ _ _ _ (S := fun k => bif k then [] else a) (S' := fun k => bif k then [] else .mark :: a)
    (tableStep _ _ _ _ _ _ _ rfl (by rintro (_ | _) <;> rfl)) (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)

noncomputable def succInPolyTime :
    TM2ComputableInPolyTime Counted.encode Counted.encode (fun a : Counted => (a.1, a.2.1, a.2.2 + 1)) where
  tm := succTM
  inputAlphabet := Equiv.refl Sym
  outputAlphabet := Equiv.refl Sym
  time := 1
  outputsFun a := by
    have h := succRun a.encode
    have e : Counted.encode (a.1, a.2.1, a.2.2 + 1) = .mark :: a.encode := by
      simp [Counted.encode, List.replicate_succ]
    rw [e, Polynomial.eval_one]
    exact outputsRefl h

/-! ## Multiply by the length of the first word -/

/-- The stacks: the word, the old marks, the first word (twice, to walk over it to and fro), the new marks. -/
inductive MulStack
  | io | old | here | there | new
  deriving DecidableEq, Fintype

/-- The labels: take the word apart; for each old mark walk over the first word and back; put the word together. -/
inductive MulLabel
  | split | outer | forth | back | putWord | putMarks
  deriving DecidableEq, Fintype

def mulSrc : MulLabel → MulStack
  | .split => .io
  | .outer => .old
  | .forth => .here
  | .back => .there
  | .putWord => .here
  | .putMarks => .new

def mulAct : MulLabel → Option Sym → List (Σ _ : MulStack, Sym) × Option MulLabel
  | .split, some .mark => ([⟨.old, .mark⟩], some .split)
  | .split, some (.fst b) => ([⟨.here, .fst b⟩], some .split)
  | .split, some (.snd b) => ([⟨.io, .snd b⟩], some .outer)
  | .split, none => ([], some .outer)
  | .outer, some _ => ([], some .forth)
  | .outer, none => ([], some .putWord)
  | .forth, some c => ([⟨.there, c⟩, ⟨.new, .mark⟩], some .forth)
  | .forth, none => ([], some .back)
  | .back, some c => ([⟨.here, c⟩], some .back)
  | .back, none => ([], some .outer)
  | .putWord, some c => ([⟨.io, c⟩], some .putWord)
  | .putWord, none => ([], some .putMarks)
  | .putMarks, some c => ([⟨.io, c⟩], some .putMarks)
  | .putMarks, none => ([], none)

noncomputable def mulTM : FinTM2 :=
  tableTM (Γ := fun _ : MulStack => Sym) .io .io MulLabel.split (none : Option Sym) mulSrc (fun _ o => o) mulAct

def mulStacks (io old here there new : List Sym) : MulStack → List Sym
  | .io => io
  | .old => old
  | .here => here
  | .there => there
  | .new => new

noncomputable def mulCfg (l : Option MulLabel) (io old here there new : List Sym) : mulTM.Cfg :=
  tableCfg (Γ := fun _ : MulStack => Sym) .io .io MulLabel.split (none : Option Sym) mulSrc (fun _ o => o) mulAct l
    (mulStacks io old here there new)

/-- As many marks as the word has symbols. -/
def marks {α : Type} (d : List α) : List Sym := d.map fun _ => .mark

theorem marks_length {α : Type} (d : List α) : (marks d).length = d.length := List.length_map _

theorem marks_replicate (n : ℕ) : marks (List.replicate n ()) = List.replicate n Sym.mark := by simp [marks]

/-- One step of `mulTM`, read off the table. -/
macro "mul_step" : tactic =>
  `(tactic| exact tableStep _ _ _ _ _ _ _ rfl (by rintro (_ | _ | _ | _ | _) <;> rfl))

/-- Take the word apart. -/
noncomputable def mulSplit (y w : List Bool) (u : List Unit) :
    EvalsToInTime mulTM.step (mulCfg (some .split) (marks u ++ (y.map .fst ++ w.map .snd)) [] [] [] [])
      (some (mulCfg (some .outer) (w.map .snd) (marks u) (y.reverse.map .fst) [] [])) (u.length + y.length + 1) := by
  have h1 := loopRun (f := mulTM.step)
    (fun (r d : List Unit) => mulCfg (some .split) (marks r ++ (y.map .fst ++ w.map .snd)) (marks d) [] [] []) 1
    (fun c r d => by mul_step) u []
  have h2 := loopRun (f := mulTM.step)
    (fun (r d : List Bool) =>
      mulCfg (some .split) (r.map .fst ++ w.map .snd) (marks (u.reverse ++ [])) (d.map .fst) [] [])
    1 (fun c r d => by mul_step) y []
  have h3 : EvalsToInTime mulTM.step
      (mulCfg (some .split) (w.map .snd) (marks (u.reverse ++ [])) ((y.reverse ++ []).map .fst) [] [])
      (some (mulCfg (some .outer) (w.map .snd) (marks (u.reverse ++ [])) ((y.reverse ++ []).map .fst) [] [])) 1 := by
    cases w with
    | nil => mul_step
    | cons b w => mul_step
  have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3
  have e : marks (u.reverse ++ []) = marks u := by
    simp only [marks, List.append_nil, List.map_reverse, List.map_const']
    simp
  rw [e, List.append_nil] at h
  exact evalsMono h (by omega)

/-- One round: walk over the first word and back, with a new mark for each symbol. -/
noncomputable def mulRound (io old new : List Sym) (z : List Sym) :
    EvalsToInTime mulTM.step (mulCfg (some .outer) io (.mark :: old) z [] new)
      (some (mulCfg (some .outer) io old z [] (marks z ++ new))) (2 * z.length + 3) := by
  have h0 : EvalsToInTime mulTM.step (mulCfg (some .outer) io (.mark :: old) z [] new)
      (some (mulCfg (some .forth) io old z [] new)) 1 := by mul_step
  have h1 := loopRun (f := mulTM.step)
    (fun (r d : List Sym) => mulCfg (some .forth) io old r d (marks d ++ new)) 1 (fun c r d => by mul_step) z []
  have h2 : EvalsToInTime mulTM.step (mulCfg (some .forth) io old [] (z.reverse ++ []) (marks (z.reverse ++ []) ++ new))
      (some (mulCfg (some .back) io old [] (z.reverse ++ []) (marks (z.reverse ++ []) ++ new))) 1 := by mul_step
  have h3 := loopRun (f := mulTM.step)
    (fun (r d : List Sym) => mulCfg (some .back) io old d r (marks (z.reverse ++ []) ++ new)) 1
    (fun c r d => by mul_step) (z.reverse ++ []) []
  have h4 : EvalsToInTime mulTM.step
      (mulCfg (some .back) io old ((z.reverse ++ []).reverse ++ []) [] (marks (z.reverse ++ []) ++ new))
      (some (mulCfg (some .outer) io old ((z.reverse ++ []).reverse ++ []) [] (marks (z.reverse ++ []) ++ new))) 1 := by
    mul_step
  have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ h0 h1) h2) h3) h4
  have e : marks (z.reverse ++ []) = marks z := by
    simp only [marks, List.append_nil, List.map_reverse, List.map_const']
    simp
  rw [e] at h
  simp only [List.append_nil, List.reverse_reverse] at h
  exact evalsMono h (by simp only [List.length_reverse]; omega)

/-- All rounds: the new marks are as many as the old ones times the length of the first word. -/
noncomputable def mulRounds (io z : List Sym) (u : List Unit) :
    EvalsToInTime mulTM.step (mulCfg (some .outer) io (marks u) z [] [])
      (some (mulCfg (some .outer) io [] z [] (List.replicate (u.length * z.length) .mark)))
      (u.length * (2 * z.length + 3)) := by
  have h := loopRun (f := mulTM.step)
    (fun (r d : List Unit) => mulCfg (some .outer) io (marks r) z [] (List.replicate (d.length * z.length) .mark))
    (2 * z.length + 3) (fun c r d => by
      have := mulRound io (marks r) (List.replicate (d.length * z.length) .mark) z
      have e : marks z ++ List.replicate (d.length * z.length) Sym.mark =
          List.replicate ((c :: d).length * z.length) .mark := by
        rw [List.length_cons, Nat.succ_mul, Nat.add_comm, List.replicate_add]
        simp [marks]
      rw [e] at this
      exact this) u []
  simpa [show marks ([] : List Unit) = [] from rfl] using h

/-- Put the word together again. -/
noncomputable def mulPut (io z : List Sym) (n : ℕ) :
    EvalsToInTime mulTM.step (mulCfg (some .outer) io [] z [] (List.replicate n .mark))
      (some (mulCfg none (List.replicate n .mark ++ (z.reverse ++ io)) [] [] [] [])) (z.length + n + 3) := by
  have h0 : EvalsToInTime mulTM.step (mulCfg (some .outer) io [] z [] (List.replicate n .mark))
      (some (mulCfg (some .putWord) io [] z [] (List.replicate n .mark))) 1 := by mul_step
  have h1 := loopRun (f := mulTM.step)
    (fun (r d : List Sym) => mulCfg (some .putWord) (d ++ io) [] r [] (List.replicate n .mark)) 1
    (fun c r d => by mul_step) z []
  have h2 : EvalsToInTime mulTM.step
      (mulCfg (some .putWord) (z.reverse ++ [] ++ io) [] [] [] (List.replicate n .mark))
      (some (mulCfg (some .putMarks) (z.reverse ++ [] ++ io) [] [] [] (List.replicate n .mark))) 1 := by mul_step
  have h3 := loopRun (f := mulTM.step)
    (fun (r d : List Sym) => mulCfg (some .putMarks) (d ++ (z.reverse ++ [] ++ io)) [] [] [] r) 1
    (fun c r d => by mul_step) (List.replicate n .mark) []
  have h4 : EvalsToInTime mulTM.step
      (mulCfg (some .putMarks) ((List.replicate n .mark).reverse ++ [] ++ (z.reverse ++ [] ++ io)) [] [] [] [])
      (some (mulCfg none ((List.replicate n .mark).reverse ++ [] ++ (z.reverse ++ [] ++ io)) [] [] [] [])) 1 := by
    mul_step
  have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ h0 h1) h2) h3) h4
  simp only [List.append_nil, List.reverse_replicate] at h
  exact evalsMono h (by simp only [List.length_replicate]; omega)

noncomputable def mulInPolyTime :
    TM2ComputableInPolyTime Counted.encode Counted.encode (fun a : Counted => (a.1, a.2.1, a.2.2 * a.1.length)) where
  tm := mulTM
  inputAlphabet := Equiv.refl Sym
  outputAlphabet := Equiv.refl Sym
  time := 3 * Polynomial.X ^ 2 + 4 * Polynomial.X + 4
  outputsFun a := by
    obtain ⟨y, w, n⟩ := a
    have h1 := mulSplit y w (List.replicate n ())
    have h2 := mulRounds (w.map .snd) (y.reverse.map .fst) (List.replicate n ())
    have h3 := mulPut (w.map .snd) (y.reverse.map .fst) ((List.replicate n ()).length * (y.reverse.map Sym.fst).length)
    have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3
    have hr : (y.reverse.map Sym.fst).reverse = y.map .fst := by simp
    rw [marks_replicate, hr] at h
    simp only [List.length_replicate, List.length_map, List.length_reverse] at h
    have h' : TM2OutputsInTime mulTM (Counted.encode (y, w, n)) (some (Counted.encode (y, w, n * y.length))) _ :=
      tableOutputs _ _ _ _ _ _ _ h (by rintro (_ | _ | _ | _ | _) <;> rfl) (by rintro (_ | _ | _ | _ | _) <;> rfl)
    have h'' := evalsMono h' (n := (3 * Polynomial.X ^ 2 + 4 * Polynomial.X + 4 : Polynomial ℕ).eval
      (Counted.encode (y, w, n)).length) (by
        simp only [Counted.encode_length, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_ofNat]
        nlinarith [Nat.zero_le (n * y.length), Nat.zero_le (n * w.length), Nat.zero_le (y.length * w.length),
          Nat.zero_le (n * n), Nat.zero_le (y.length * y.length), Nat.zero_le (w.length * w.length)])
    exact outputsRefl h''

/-! ## Any polynomial -/

/-- For every polynomial `p` with natural coefficients one machine turns `(y, w, 0)` into `(y, w, p |y|)`, in polynomial
time. -/
theorem exists_count (p : Polynomial ℕ) :
    ∃ h : Counted → Counted, Nonempty (TM2ComputableInPolyTime Counted.encode Counted.encode h) ∧
      ∀ y w, h (y, w, 0) = (y, w, p.eval y.length) := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact ⟨id, ⟨idComputableInPolyTime _⟩, fun y w => by simp⟩
  | MC p a _ _ ih =>
      obtain ⟨h, ⟨M⟩, hh⟩ := ih
      suffices hs : ∀ a : ℕ, ∃ h : Counted → Counted,
          Nonempty (TM2ComputableInPolyTime Counted.encode Counted.encode h) ∧
            ∀ y w, h (y, w, 0) = (y, w, p.eval y.length + a) by
        obtain ⟨h, hM, hh⟩ := hs a
        exact ⟨h, hM, fun y w => by simp [hh]⟩
      intro a
      induction a with
      | zero => exact ⟨h, ⟨M⟩, hh⟩
      | succ a ih =>
          obtain ⟨h, ⟨M⟩, hh⟩ := ih
          exact ⟨_, ⟨compInPolyTime M succInPolyTime⟩, fun y w => by simp [hh, Nat.add_assoc]⟩
  | MX p _ ih =>
      obtain ⟨h, ⟨M⟩, hh⟩ := ih
      exact ⟨_, ⟨compInPolyTime M mulInPolyTime⟩, fun y w => by simp [hh]⟩

end ComplexityClasses
