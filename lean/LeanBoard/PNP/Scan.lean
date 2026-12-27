import LeanBoard.PNP.TableMachine

/-!
# Rules that read a word once, and a machine that copies

A *scan* reads a word from left to right. It remembers one of finitely many states. For each symbol it writes a few
symbols and goes to the next state, and at the end it writes a few more. `scanInPolyTime`: every such rule is computed
by one machine in polynomial time. So a small translation between two encodings needs no machine of its own.

`copyInPolyTime`: one machine turns a word `x` into the pair `(x, x)`. A scan cannot do that.
-/

namespace ComplexityClasses

open Turing StateTransition

/-- The same machine for other names of the inputs and of the outputs, when the words on the stacks are the same. -/
def transportPolyTime {α α' β β' Γ₀ Γ₁ : Type} {ea : α → List Γ₀} {eb : β → List Γ₁} {f : α → β}
    (F : TM2ComputableInPolyTime ea eb f) {ea' : α' → List Γ₀} {eb' : β' → List Γ₁} {f' : α' → β'} (g : α' → α)
    (hi : ∀ a, ea' a = ea (g a)) (ho : ∀ a, eb' (f' a) = eb (f (g a))) : TM2ComputableInPolyTime ea' eb' f' where
  tm := F.tm
  inputAlphabet := F.inputAlphabet
  outputAlphabet := F.outputAlphabet
  time := F.time
  outputsFun a := by
    rw [hi, ho]
    exact F.outputsFun (g a)

/-! ## The scan -/

section Scan

variable {Q α β : Type} (emit : Q → α → List β) (next : Q → α → Q) (fin : Q → List β)

/-- What the scan writes for a word, when it begins in the state `q`. -/
def scan : Q → List α → List β
  | q, [] => fin q
  | q, a :: x => emit q a ++ scan (next q a) x

/-- The stacks: the word, the answer in reversed order, the answer. -/
inductive ScanStack
  | inp | buf | out
  deriving DecidableEq, Fintype

def ScanAlphabet (α β : Type) : ScanStack → Type
  | .inp => α
  | .buf => β
  | .out => β

/-- The labels: `some q` reads in the state `q`; `none` turns the answer round. -/
def scanSrc : Option Q → ScanStack
  | some _ => .inp
  | none => .buf

def scanRead : ∀ l : Option Q, Option (ScanAlphabet α β (scanSrc l)) → Option (α ⊕ β)
  | some _, o => Option.map Sum.inl o
  | none, o => Option.map Sum.inr o

/-- Push these symbols on the stack for the reversed answer. -/
def toBuf (l : List β) : List (Σ k, ScanAlphabet α β k) := l.map fun b => ⟨.buf, b⟩

def scanAct : Option Q → Option (α ⊕ β) → List (Σ k, ScanAlphabet α β k) × Option (Option Q)
  | some q, some (.inl a) => (toBuf (emit q a), some (some (next q a)))
  | some q, _ => (toBuf (fin q), some none)
  | none, some (.inr b) => ([⟨.out, b⟩], some none)
  | none, _ => ([], none)

def scanStacks (inp : List α) (buf out : List β) : ∀ k, List (ScanAlphabet α β k)
  | .inp => inp
  | .buf => buf
  | .out => out

theorem pushAll_toBuf (l : List β) (inp : List α) (buf out : List β) :
    pushAll (toBuf l) (scanStacks inp buf out) = scanStacks inp (l.reverse ++ buf) out := by
  induction l generalizing buf with
  | nil => rfl
  | cons b l ih =>
      have e : Function.update (scanStacks inp buf out) .buf (b :: buf) = scanStacks inp (b :: buf) out := by
        funext k
        rcases k with _ | _ | _ <;> rfl
      change pushAll (toBuf l) (Function.update (scanStacks inp buf out) .buf (b :: buf)) = _
      rw [e, ih, List.reverse_cons, List.append_assoc]
      rfl

variable [Fintype Q] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

instance : Fintype (ScanAlphabet α β .inp) := inferInstanceAs (Fintype α)

noncomputable def scanTM (q₀ : Q) : FinTM2 :=
  tableTM .inp .out (some q₀) (none : Option (α ⊕ β)) scanSrc scanRead (scanAct emit next fin)

noncomputable def scanCfg (q₀ : Q) (l : Option (Option Q)) (inp : List α) (buf out : List β) :
    (scanTM emit next fin q₀).Cfg :=
  tableCfg .inp .out (some q₀) (none : Option (α ⊕ β)) scanSrc scanRead (scanAct emit next fin) l
    (scanStacks inp buf out)

/-- The word is read once. -/
theorem scanForth (q₀ q : Q) (x : List α) (buf : List β) :
    Nonempty (EvalsToInTime (scanTM emit next fin q₀).step (scanCfg emit next fin q₀ (some (some q)) x buf [])
      (some (scanCfg emit next fin q₀ (some none) [] ((scan emit next fin q x).reverse ++ buf) []))
      (x.length + 1)) := by
  induction x generalizing q buf with
  | nil =>
      refine ⟨evalsMono (tableStep _ _ _ _ _ _ _ rfl fun k => ?_) (Nat.le_add_left 1 _)⟩
      have e : Function.update (scanStacks ([] : List α) buf []) .inp [] = scanStacks [] buf [] := by
        funext k
        rcases k with _ | _ | _ <;> rfl
      change pushAll (toBuf (fin q)) (Function.update (scanStacks ([] : List α) buf []) .inp []) k = _
      rw [e, pushAll_toBuf]
      rfl
  | cons a x ih =>
      obtain ⟨h⟩ := ih (next q a) ((emit q a).reverse ++ buf)
      have h1 : EvalsToInTime (scanTM emit next fin q₀).step (scanCfg emit next fin q₀ (some (some q)) (a :: x) buf [])
          (some (scanCfg emit next fin q₀ (some (some (next q a))) x ((emit q a).reverse ++ buf) [])) 1 := by
        refine tableStep _ _ _ _ _ _ _ rfl fun k => ?_
        have e : Function.update (scanStacks (a :: x) buf []) .inp x = scanStacks x buf [] := by
          funext k
          rcases k with _ | _ | _ <;> rfl
        change pushAll (toBuf (emit q a)) (Function.update (scanStacks (a :: x) buf []) .inp x) k = _
        rw [e, pushAll_toBuf]
      rw [scan, List.reverse_append, List.append_assoc]
      exact ⟨evalsMono (EvalsToInTime.trans _ _ _ _ _ _ h1 h) (by simp only [List.length_cons]; omega)⟩

/-- The answer is turned round. -/
noncomputable def scanBack (q₀ : Q) (y : List β) :
    EvalsToInTime (scanTM emit next fin q₀).step (scanCfg emit next fin q₀ (some none) [] y [])
      (some (scanCfg emit next fin q₀ none [] [] y.reverse)) (y.length + 1) := by
  have h1 := loopRun (f := (scanTM emit next fin q₀).step)
    (fun (r d : List β) => scanCfg emit next fin q₀ (some none) [] r d) 1
    (fun c r d => tableStep _ _ _ _ _ _ _ rfl (by rintro (_ | _ | _) <;> rfl)) y []
  have h2 : EvalsToInTime (scanTM emit next fin q₀).step
      (scanCfg emit next fin q₀ (some none) [] [] (y.reverse ++ []))
      (some (scanCfg emit next fin q₀ none [] [] (y.reverse ++ []))) 1 :=
    tableStep _ _ _ _ _ _ _ rfl (by rintro (_ | _ | _) <;> rfl)
  have h := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
  rw [List.append_nil] at h
  exact evalsMono h (by omega)

/-- The most symbols that the scan writes at one time, or more. -/
def scanBound : ℕ := (∑ q, (fin q).length) + ∑ q, ∑ a, (emit q a).length

omit [DecidableEq α] [DecidableEq β] [Fintype β] in
theorem scan_length_le (q : Q) (x : List α) :
    (scan emit next fin q x).length ≤ scanBound emit fin * (x.length + 1) := by
  have hf : ∀ q, (fin q).length ≤ scanBound emit fin := fun q =>
    (Finset.single_le_sum (f := fun q => (fin q).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)).trans
      (Nat.le_add_right _ _)
  have he : ∀ q a, (emit q a).length ≤ scanBound emit fin := fun q a =>
    ((Finset.single_le_sum (f := fun a => (emit q a).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun q => ∑ a, (emit q a).length) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ q))).trans (Nat.le_add_left _ _)
  induction x generalizing q with
  | nil => simpa [scan] using hf q
  | cons a x ih =>
      rw [scan, List.length_append, List.length_cons, Nat.mul_succ, Nat.add_comm]
      exact Nat.add_le_add (ih _) (he q a)

/-- **A scan runs in polynomial time**, whatever the inputs `A` and the outputs `B` are, when it does the right thing
with the words for them. -/
theorem scanInPolyTime {A B : Type} {ea : A → List α} {eb : B → List β} {f : A → B} (q₀ : Q)
    (h : ∀ a, eb (f a) = scan emit next fin q₀ (ea a)) : Nonempty (TM2ComputableInPolyTime ea eb f) := by
  have key : ∀ a, Nonempty (TM2OutputsInTime (scanTM emit next fin q₀) (ea a) (some (eb (f a)))
      ((ea a).length + 1 + (scanBound emit fin * ((ea a).length + 1) + 1))) := fun a => by
    obtain ⟨h1⟩ := scanForth emit next fin q₀ q₀ (ea a) []
    have h2 := scanBack emit next fin q₀ ((scan emit next fin q₀ (ea a)).reverse ++ [])
    have h3 := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
    have hl := scan_length_le emit next fin q₀ (ea a)
    rw [List.append_nil, List.reverse_reverse, ← h a] at h3
    exact ⟨tableOutputs _ _ _ _ _ _ _ (evalsMono h3 (by rw [List.length_reverse, h a]; omega))
      (by rintro (_ | _ | _) <;> rfl) (by rintro (_ | _ | _) <;> rfl)⟩
  exact ⟨{
    tm := scanTM emit next fin q₀
    inputAlphabet := Equiv.refl α
    outputAlphabet := Equiv.refl β
    time := Polynomial.X + 1 + (Polynomial.C (scanBound emit fin) * (Polynomial.X + 1) + 1)
    outputsFun := fun a => outputsRefl (evalsMono (key a).some (by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
      exact le_rfl)) }⟩

end Scan

/-! ## The copy -/

/-- The stacks: the word, two reversed copies, the pair. -/
inductive CopyStack
  | inp | one | two | out
  deriving DecidableEq, Fintype

/-- The labels: read the word; write the second copy; write the first copy. -/
inductive CopyLabel
  | read | putTwo | putOne
  deriving DecidableEq, Fintype

def CopyAlphabet : CopyStack → Type
  | .out => Bool ⊕ Bool
  | _ => Bool

def copySrc : CopyLabel → CopyStack
  | .read => .inp
  | .putTwo => .two
  | .putOne => .one

def copyRead : ∀ l, Option (CopyAlphabet (copySrc l)) → Option Bool
  | .read, o | .putTwo, o | .putOne, o => o

def copyAct : CopyLabel → Option Bool → List (Σ k, CopyAlphabet k) × Option CopyLabel
  | .read, some b => ([⟨.one, b⟩, ⟨.two, b⟩], some .read)
  | .read, none => ([], some .putTwo)
  | .putTwo, some b => ([⟨.out, Sum.inr b⟩], some .putTwo)
  | .putTwo, none => ([], some .putOne)
  | .putOne, some b => ([⟨.out, Sum.inl b⟩], some .putOne)
  | .putOne, none => ([], none)

instance : Fintype (CopyAlphabet .inp) := inferInstanceAs (Fintype Bool)

noncomputable def copyTM : FinTM2 :=
  tableTM .inp .out CopyLabel.read (none : Option Bool) copySrc copyRead copyAct

def copyStacks (inp one two : List Bool) (out : List (Bool ⊕ Bool)) : ∀ k, List (CopyAlphabet k)
  | .inp => inp
  | .one => one
  | .two => two
  | .out => out

noncomputable def copyCfg (l : Option CopyLabel) (inp one two : List Bool) (out : List (Bool ⊕ Bool)) : copyTM.Cfg :=
  tableCfg .inp .out CopyLabel.read (none : Option Bool) copySrc copyRead copyAct l (copyStacks inp one two out)

macro "copy_step" : tactic =>
  `(tactic| exact tableStep _ _ _ _ _ _ _ rfl (by rintro (_ | _ | _ | _) <;> rfl))

noncomputable def copyRun (x : List Bool) :
    TM2OutputsInTime copyTM x (some (x.map .inl ++ x.map .inr)) (3 * x.length + 3) := by
  have h1 := loopRun (f := copyTM.step) (fun (r d : List Bool) => copyCfg (some .read) r d d []) 1
    (fun c r d => by copy_step) x []
  have h2 : EvalsToInTime copyTM.step (copyCfg (some .read) [] (x.reverse ++ []) (x.reverse ++ []) [])
      (some (copyCfg (some .putTwo) [] (x.reverse ++ []) (x.reverse ++ []) [])) 1 := by copy_step
  have h3 := loopRun (f := copyTM.step) (fun (r d : List Bool) =>
    copyCfg (some .putTwo) [] (x.reverse ++ []) r (d.map .inr)) 1 (fun c r d => by copy_step) (x.reverse ++ []) []
  have h4 : EvalsToInTime copyTM.step
      (copyCfg (some .putTwo) [] (x.reverse ++ []) [] (((x.reverse ++ []).reverse ++ []).map .inr))
      (some (copyCfg (some .putOne) [] (x.reverse ++ []) [] (((x.reverse ++ []).reverse ++ []).map .inr))) 1 := by
    copy_step
  have h5 := loopRun (f := copyTM.step) (fun (r d : List Bool) =>
    copyCfg (some .putOne) [] r [] (d.map .inl ++ ((x.reverse ++ []).reverse ++ []).map .inr)) 1
    (fun c r d => by copy_step) (x.reverse ++ []) []
  have h6 : EvalsToInTime copyTM.step (copyCfg (some .putOne) [] [] []
        (((x.reverse ++ []).reverse ++ []).map .inl ++ ((x.reverse ++ []).reverse ++ []).map .inr))
      (some (copyCfg none [] [] []
        (((x.reverse ++ []).reverse ++ []).map .inl ++ ((x.reverse ++ []).reverse ++ []).map .inr))) 1 := by copy_step
  have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3) h4) h5) h6
  simp only [List.append_nil, List.reverse_reverse] at h
  exact tableOutputs _ _ _ _ _ _ _ (evalsMono h (by simp only [List.length_reverse]; omega))
    (by rintro (_ | _ | _ | _) <;> rfl) (by rintro (_ | _ | _ | _) <;> rfl)

/-- **One machine copies a word**, in a number of steps that is linear in its length. -/
noncomputable def copyInPolyTime :
    TM2ComputableInPolyTime (Computability.encodingList Bool).encode
      (Computability.encodingProd (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
      (fun x : List Bool => (x, x)) where
  tm := copyTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl (Bool ⊕ Bool)
  time := 3 * Polynomial.X + 3
  outputsFun x := outputsRefl (evalsMono (copyRun x) (by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    exact le_rfl))

end ComplexityClasses
