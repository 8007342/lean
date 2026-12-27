import LeanBoard.PNP.TableMachine

/-!
# Cut a word to a given length

The machine `trimTM` gets two words `y`, `w` and a number `n`. It gives back `y` and the first `n` symbols of `w`. With
`n` as the longest length that a certificate may have, this is the test of its length: a certificate that is too long
is not seen by the checker as it stands.
-/

namespace ComplexityClasses

open Turing StateTransition

/-- The stacks: the word, the marks, the first word, the part of the second word that is kept, and the answer. -/
inductive TrimStack
  | io | marks | word | kept | out
  deriving DecidableEq, Fintype

/-- The labels: take the marks and the first word off; take a mark and then a symbol, in turn; throw the rest away;
write the answer. -/
inductive TrimLabel
  | split | take | get | clearWord | clearMarks | putKept | putWord
  deriving DecidableEq, Fintype

def TrimAlphabet : TrimStack → Type
  | .out => Bool ⊕ Bool
  | _ => Sym

def trimSrc : TrimLabel → TrimStack
  | .split => .io
  | .take => .marks
  | .get => .io
  | .clearWord => .io
  | .clearMarks => .marks
  | .putKept => .kept
  | .putWord => .word

def trimRead : ∀ l, Option (TrimAlphabet (trimSrc l)) → Option Sym
  | .split, o | .take, o | .get, o | .clearWord, o | .clearMarks, o | .putKept, o | .putWord, o => o

def Sym.toPair : Sym → Bool ⊕ Bool
  | .fst b => .inl b
  | .snd b => .inr b
  | .mark => .inl false

def trimAct : TrimLabel → Option Sym → List (Σ k, TrimAlphabet k) × Option TrimLabel
  | .split, some .mark => ([⟨.marks, Sym.mark⟩], some .split)
  | .split, some (.fst b) => ([⟨.word, Sym.fst b⟩], some .split)
  | .split, some (.snd b) => ([⟨.io, Sym.snd b⟩], some .take)
  | .split, none => ([], some .take)
  | .take, some _ => ([], some .get)
  | .take, none => ([], some .clearWord)
  | .get, some c => ([⟨.kept, c⟩], some .take)
  | .get, none => ([], some .clearWord)
  | .clearWord, some _ => ([], some .clearWord)
  | .clearWord, none => ([], some .clearMarks)
  | .clearMarks, some _ => ([], some .clearMarks)
  | .clearMarks, none => ([], some .putKept)
  | .putKept, some c => ([⟨.out, c.toPair⟩], some .putKept)
  | .putKept, none => ([], some .putWord)
  | .putWord, some c => ([⟨.out, c.toPair⟩], some .putWord)
  | .putWord, none => ([], none)

instance : Fintype (TrimAlphabet .io) := inferInstanceAs (Fintype Sym)

noncomputable def trimTM : FinTM2 :=
  tableTM .io .out TrimLabel.split (none : Option Sym) trimSrc trimRead trimAct

def trimStacks (io ms word kept : List Sym) (out : List (Bool ⊕ Bool)) : ∀ k, List (TrimAlphabet k)
  | .io => io
  | .marks => ms
  | .word => word
  | .kept => kept
  | .out => out

noncomputable def trimCfg (l : Option TrimLabel) (io ms word kept : List Sym) (out : List (Bool ⊕ Bool)) : trimTM.Cfg :=
  tableCfg .io .out TrimLabel.split (none : Option Sym) trimSrc trimRead trimAct l (trimStacks io ms word kept out)

macro "trim_step" : tactic =>
  `(tactic| exact tableStep _ _ _ _ _ _ _ rfl (by rintro (_ | _ | _ | _ | _) <;> rfl))

/-- Take the marks and the first word off. -/
noncomputable def trimSplit (y w : List Bool) (u : List Unit) :
    EvalsToInTime trimTM.step
      (trimCfg (some .split) (u.map (fun _ => .mark) ++ (y.map .fst ++ w.map .snd)) [] [] [] [])
      (some (trimCfg (some .take) (w.map .snd) (u.reverse.map fun _ => .mark) (y.reverse.map .fst) [] []))
      (u.length + y.length + 1) := by
  have h1 := loopRun (f := trimTM.step) (fun (r d : List Unit) =>
    trimCfg (some .split) (r.map (fun _ => .mark) ++ (y.map .fst ++ w.map .snd)) (d.map fun _ => .mark) [] [] []) 1
    (fun c r d => by trim_step) u []
  have h2 := loopRun (f := trimTM.step) (fun (r d : List Bool) =>
    trimCfg (some .split) (r.map .fst ++ w.map .snd) ((u.reverse ++ []).map fun _ => .mark) (d.map .fst) [] []) 1
    (fun c r d => by trim_step) y []
  have h3 : EvalsToInTime trimTM.step
      (trimCfg (some .split) (w.map .snd) ((u.reverse ++ []).map fun _ => .mark) ((y.reverse ++ []).map .fst) [] [])
      (some (trimCfg (some .take) (w.map .snd) ((u.reverse ++ []).map fun _ => .mark) ((y.reverse ++ []).map .fst)
        [] [])) 1 := by
    cases w with
    | nil => trim_step
    | cons b w => trim_step
  have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3
  simp only [List.append_nil] at h
  exact evalsMono h (by omega)

/-- Take a mark and a symbol in turn, until one of the two runs out. Something may be left over, on one stack only. -/
theorem trimTake (word w : List Sym) (n : ℕ) (kept : List Sym) :
    ∃ io ms, io.length ≤ w.length ∧ ms.length ≤ n ∧ Nonempty (EvalsToInTime trimTM.step
      (trimCfg (some .take) w (List.replicate n .mark) word kept [])
      (some (trimCfg (some .clearWord) io ms word ((w.take n).reverse ++ kept) [])) (2 * w.length + 2)) := by
  induction w generalizing n kept with
  | nil =>
      cases n with
      | zero =>
          refine ⟨[], [], le_rfl, le_rfl, ⟨evalsMono (m := 1) ?_ (by simp)⟩⟩
          trim_step
      | succ n =>
          refine ⟨[], List.replicate n .mark, le_rfl, by simp, ⟨?_⟩⟩
          have h1 : EvalsToInTime trimTM.step (trimCfg (some .take) [] (List.replicate (n + 1) .mark) word kept [])
              (some (trimCfg (some .get) [] (List.replicate n .mark) word kept [])) 1 := by trim_step
          have h2 : EvalsToInTime trimTM.step (trimCfg (some .get) [] (List.replicate n .mark) word kept [])
              (some (trimCfg (some .clearWord) [] (List.replicate n .mark) word kept [])) 1 := by trim_step
          exact evalsMono (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) (by simp)
  | cons c w ih =>
      cases n with
      | zero =>
          refine ⟨c :: w, [], le_rfl, le_rfl, ⟨evalsMono (m := 1) ?_ (by omega)⟩⟩
          trim_step
      | succ n =>
          obtain ⟨io, ms, hio, hms, ⟨h⟩⟩ := ih n (c :: kept)
          refine ⟨io, ms, hio.trans (by simp), hms.trans (by simp), ⟨?_⟩⟩
          have h1 : EvalsToInTime trimTM.step
              (trimCfg (some .take) (c :: w) (List.replicate (n + 1) .mark) word kept [])
              (some (trimCfg (some .get) (c :: w) (List.replicate n .mark) word kept [])) 1 := by trim_step
          have h2 : EvalsToInTime trimTM.step
              (trimCfg (some .get) (c :: w) (List.replicate n .mark) word kept [])
              (some (trimCfg (some .take) w (List.replicate n .mark) word (c :: kept) [])) 1 := by trim_step
          have h3 := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h
          rw [List.take_succ_cons, List.reverse_cons, List.append_assoc]
          exact evalsMono h3 (by simp only [List.length_cons]; omega)

/-- Throw the rest away and write the answer. -/
noncomputable def trimPut (io ms word kept : List Sym) :
    EvalsToInTime trimTM.step (trimCfg (some .clearWord) io ms word kept [])
      (some (trimCfg none [] [] [] [] (word.reverse.map Sym.toPair ++ kept.reverse.map Sym.toPair)))
      (io.length + ms.length + kept.length + word.length + 4) := by
  have h1 := loopRun (f := trimTM.step) (fun (r _ : List Sym) => trimCfg (some .clearWord) r ms word kept []) 1
    (fun c r d => by trim_step) io []
  have h2 : EvalsToInTime trimTM.step (trimCfg (some .clearWord) [] ms word kept [])
      (some (trimCfg (some .clearMarks) [] ms word kept [])) 1 := by trim_step
  have h3 := loopRun (f := trimTM.step) (fun (r _ : List Sym) => trimCfg (some .clearMarks) [] r word kept []) 1
    (fun c r d => by trim_step) ms []
  have h4 : EvalsToInTime trimTM.step (trimCfg (some .clearMarks) [] [] word kept [])
      (some (trimCfg (some .putKept) [] [] word kept [])) 1 := by trim_step
  have h5 := loopRun (f := trimTM.step) (fun (r d : List Sym) =>
    trimCfg (some .putKept) [] [] word r (d.map Sym.toPair)) 1 (fun c r d => by trim_step) kept []
  have h6 : EvalsToInTime trimTM.step (trimCfg (some .putKept) [] [] word [] ((kept.reverse ++ []).map Sym.toPair))
      (some (trimCfg (some .putWord) [] [] word [] ((kept.reverse ++ []).map Sym.toPair))) 1 := by trim_step
  have h7 := loopRun (f := trimTM.step) (fun (r d : List Sym) =>
    trimCfg (some .putWord) [] [] r [] (d.map Sym.toPair ++ (kept.reverse ++ []).map Sym.toPair)) 1
    (fun c r d => by trim_step) word []
  have h8 : EvalsToInTime trimTM.step
      (trimCfg (some .putWord) [] [] [] [] ((word.reverse ++ []).map Sym.toPair ++ (kept.reverse ++ []).map Sym.toPair))
      (some (trimCfg none [] [] [] []
        ((word.reverse ++ []).map Sym.toPair ++ (kept.reverse ++ []).map Sym.toPair))) 1 := by trim_step
  have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3) h4) h5) h6) h7) h8
  simp only [List.append_nil] at h
  exact evalsMono h (by omega)

/-- **Cutting to length** takes a number of steps that is linear in the length of the word. -/
noncomputable def trimInPolyTime :
    TM2ComputableInPolyTime Counted.encode
      (Computability.encodingProd (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
      (fun a : Counted => (a.1, a.2.1.take a.2.2)) where
  tm := trimTM
  inputAlphabet := Equiv.refl Sym
  outputAlphabet := Equiv.refl (Bool ⊕ Bool)
  time := 6 * Polynomial.X + 7
  outputsFun a := by
    refine Classical.choice ?_
    obtain ⟨y, w, n⟩ := a
    have h1 := trimSplit y w (List.replicate n ())
    obtain ⟨io, ms, hio, hms, ⟨h2⟩⟩ := trimTake (y.reverse.map .fst) (w.map .snd) n []
    have h3 := trimPut io ms (y.reverse.map .fst) (((w.map Sym.snd).take n).reverse ++ [])
    have hm : ((List.replicate n ()).reverse.map fun _ => Sym.mark) = List.replicate n .mark := by simp
    rw [hm] at h1
    have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3
    have ho : (y.reverse.map Sym.fst).reverse.map Sym.toPair ++
        (((w.map Sym.snd).take n).reverse ++ []).reverse.map Sym.toPair = y.map .inl ++ (w.take n).map .inr := by
      simp [Function.comp_def, Sym.toPair, List.map_take]
    have hm' : ((List.replicate n ()).map fun _ => Sym.mark) = List.replicate n .mark := by simp
    rw [ho, hm'] at h
    have hk : (((w.map Sym.snd).take n).reverse ++ []).length ≤ w.length := by simp
    have h' : TM2OutputsInTime trimTM (Counted.encode (y, w, n)) (some (y.map .inl ++ (w.take n).map .inr)) _ :=
      tableOutputs _ _ _ _ _ _ _ h (by rintro (_ | _ | _ | _ | _) <;> rfl) (by rintro (_ | _ | _ | _ | _) <;> rfl)
    refine ⟨outputsRefl (evalsMono h' ?_)⟩
    simp only [Counted.encode_length, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, List.length_map, List.length_replicate, List.length_reverse] at hio hk ⊢
    omega

end ComplexityClasses
