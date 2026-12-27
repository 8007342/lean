import LeanBoard.PNP.TableMachine

/-!
# Use a machine on the first of two words

`F` computes `f`. The machine `firstTM` gets two words `x`, `w` and gives back `f x` and `w`. It puts `w` aside, runs
`F` on `x`, and writes the answer of `F` and then `w`.
-/

namespace ComplexityClasses

open Turing StateTransition

/-- The new stacks: the two words, the second word, the first word on its way, and the answer. -/
inductive FirstStack
  | inp | second | first | out
  deriving DecidableEq, Fintype

/-- The new labels: take the words apart; give the first to `F`; after `F` write the second; turn the answer of `F`
round; write it. -/
inductive FirstLabel
  | split | load | putSecond | turn | putFirst
  deriving DecidableEq, Fintype

def FirstAlphabet : FirstStack → Type
  | .inp => Bool ⊕ Bool
  | .second => Bool
  | .first => Bool
  | .out => Sym

section

variable (F : FinTM2) (e₀ : F.Γ F.k₀ ≃ Bool) (e₁ : F.Γ F.k₁ ≃ Bool)

def firstSrc : FirstLabel → F.K ⊕ FirstStack
  | .split => .inr .inp
  | .load => .inr .first
  | .putSecond => .inr .second
  | .turn => .inl F.k₁
  | .putFirst => .inr .first

def pairSym : Bool ⊕ Bool → Sym
  | .inl b => .fst b
  | .inr b => .snd b

def firstRead : ∀ l, Option (embedAlphabet F FirstAlphabet (firstSrc F l)) → Option Sym
  | .split, o => Option.map pairSym o
  | .load, o => Option.map Sym.fst o
  | .putSecond, o => Option.map Sym.snd o
  | .turn, o => Option.map (fun c => Sym.fst (e₁ c)) o
  | .putFirst, o => Option.map Sym.fst o

def Sym.bit : Sym → Bool
  | .fst b => b
  | .snd b => b
  | .mark => false

def firstAct : FirstLabel → Option Sym → List (Σ k, embedAlphabet F FirstAlphabet k) × Option (F.Λ ⊕ FirstLabel)
  | .split, some (.snd b) => ([⟨.inr .second, b⟩], some (.inr .split))
  | .split, some c => ([⟨.inr .first, c.bit⟩], some (.inr .split))
  | .split, none => ([], some (.inr .load))
  | .load, some c => ([⟨.inl F.k₀, e₀.symm c.bit⟩], some (.inr .load))
  | .load, none => ([], some (.inl F.main))
  | .putSecond, some c => ([⟨.inr .out, c⟩], some (.inr .putSecond))
  | .putSecond, none => ([], some (.inr .turn))
  | .turn, some c => ([⟨.inr .first, c.bit⟩], some (.inr .turn))
  | .turn, none => ([], some (.inr .putFirst))
  | .putFirst, some c => ([⟨.inr .out, c⟩], some (.inr .putFirst))
  | .putFirst, none => ([], none)

noncomputable def firstProg (l : FirstLabel) :
    TM2.Stmt (embedAlphabet F FirstAlphabet) (F.Λ ⊕ FirstLabel) (F.σ × Option Sym) :=
  letI : DecidableEq F.K := F.kDecidableEq
  tableStmt none (firstSrc F l) (firstRead F e₁ l) (firstAct F e₀ l)

instance : Fintype (FirstAlphabet .inp) := inferInstanceAs (Fintype (Bool ⊕ Bool))

/-- `F` with the new stacks and labels, as in `Reductions.lean`. Its input stack is still that of `F`. -/
noncomputable def firstBase : FinTM2 :=
  letI : Fintype (embedAlphabet F FirstAlphabet (.inl F.k₀)) := F.Γk₀Fin
  embedTMRedirectHalt F FirstStack.out FirstLabel.putSecond (none : Option Sym) (firstProg F e₀ e₁)

/-- The same program, but it starts with the two words on the stack `inp`. -/
noncomputable def firstTM : FinTM2 :=
  { firstBase F e₀ e₁ with
    k₀ := .inr .inp
    k₁ := .inr .out
    main := .inr .split
    Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool)) }

def firstStacks (inp : List (Bool ⊕ Bool)) (second first : List Bool) (out : List Sym) : ∀ k, List (FirstAlphabet k)
  | .inp => inp
  | .second => second
  | .first => first
  | .out => out

variable {F}

noncomputable def firstCfg (l : Option (F.Λ ⊕ FirstLabel)) (S : ∀ k, List (F.Γ k)) (inp : List (Bool ⊕ Bool))
    (second first : List Bool) (out : List Sym) : (firstTM F e₀ e₁).Cfg :=
  ⟨l, (F.initialState, none), embedStacks S (firstStacks inp second first out)⟩

/-- One step at a new label, when the table says where it goes. -/
noncomputable def firstStep [inst : DecidableEq (F.K ⊕ FirstStack)] {l : FirstLabel} {S S' : ∀ k, List (F.Γ k)}
    {i i' : List (Bool ⊕ Bool)} {s s' t t' : List Bool} {o o' : List Sym} {l' : Option (F.Λ ⊕ FirstLabel)}
    (hl : (firstAct F e₀ l (firstRead F e₁ l
      (embedStacks S (firstStacks i s t o) (firstSrc F l)).head?)).2 = l')
    (hS : pushAll (firstAct F e₀ l (firstRead F e₁ l (embedStacks S (firstStacks i s t o) (firstSrc F l)).head?)).1
      (Function.update (embedStacks S (firstStacks i s t o)) (firstSrc F l)
        (embedStacks S (firstStacks i s t o) (firstSrc F l)).tail) = embedStacks S' (firstStacks i' s' t' o')) :
    EvalsToInTime (firstTM F e₀ e₁).step (firstCfg e₀ e₁ (some (.inr l)) S i s t o)
      (some (firstCfg e₀ e₁ l' S' i' s' t' o')) 1 :=
  evalsToInTimeOneStep _ _ _ (by
    obtain rfl : inst = (firstTM F e₀ e₁).kDecidableEq := Subsingleton.elim _ _
    have h := tableStmt_stepAux (none : Option Sym) (firstSrc F l) (firstRead F e₁ l) (firstAct F e₀ l) F.initialState
      none (embedStacks S (firstStacks i s t o))
    rw [hl] at h
    exact congrArg some (h.trans (congrArg (TM2.Cfg.mk _ _) hS)))

theorem update_inl_apply [DecidableEq F.K] [DecidableEq (F.K ⊕ FirstStack)] {S : ∀ k, List (F.Γ k)}
    {V : ∀ k, List (embedAlphabet F FirstAlphabet k)} (hV : ∀ j, V (.inl j) = S j) (k : F.K)
    (xs : List (F.Γ k)) (j : F.K) :
    Function.update V (.inl k) xs (.inl j) = Function.update S k xs j := by
  by_cases h : j = k
  · subst h
    exact (Function.update_self ..).trans (Function.update_self j xs S).symm
  · refine (Function.update_of_ne (fun e => h (Sum.inl.inj e)) ..).trans ?_
    exact (hV j).trans (Function.update_of_ne h xs S : Function.update S k xs j = S j).symm

macro "first_step" : tactic =>
  `(tactic| exact firstStep _ _ rfl (by funext k; rcases k with j | (_ | _ | _ | _) <;> rfl))

/-- Only the stack `k` of `F` is not empty; it holds `xs`. -/
def only [DecidableEq F.K] (k : F.K) (xs : List (F.Γ k)) : ∀ k, List (F.Γ k) := Function.update (fun _ => []) k xs

theorem only_nil [DecidableEq F.K] (k : F.K) : only k ([] : List (F.Γ k)) = fun _ => [] :=
  Function.update_eq_self (f := fun k : F.K => ([] : List (F.Γ k))) k

theorem update_only [DecidableEq F.K] (k : F.K) (xs ys : List (F.Γ k)) :
    Function.update (only k xs) k ys = only k ys := Function.update_idem ..

theorem only_self [DecidableEq F.K] (k : F.K) (xs : List (F.Γ k)) : only k xs k = xs := Function.update_self ..

/-- Before `F`: the second word is put aside and the first one is given to `F`. -/
noncomputable def firstBefore [DecidableEq F.K] (x w : List Bool) :
    EvalsToInTime (firstTM F e₀ e₁).step
      (firstCfg e₀ e₁ (some (.inr .split)) (fun _ => []) (x.map .inl ++ w.map .inr) [] [] [])
      (some (firstCfg e₀ e₁ (some (.inl F.main)) (only F.k₀ (x.map e₀.symm)) [] w.reverse [] []))
      (2 * x.length + w.length + 2) := by
  letI : DecidableEq (F.K ⊕ FirstStack) := (firstTM F e₀ e₁).kDecidableEq
  have h1 := loopRun (f := (firstTM F e₀ e₁).step) (fun (r d : List Bool) =>
    firstCfg e₀ e₁ (some (.inr .split)) (fun _ => []) (r.map .inl ++ w.map .inr) [] d []) 1
    (fun c r d => by first_step) x []
  have h2 := loopRun (f := (firstTM F e₀ e₁).step) (fun (r d : List Bool) =>
    firstCfg e₀ e₁ (some (.inr .split)) (fun _ => []) (r.map .inr) d (x.reverse ++ []) []) 1
    (fun c r d => by first_step) w []
  have h3 : EvalsToInTime (firstTM F e₀ e₁).step
      (firstCfg e₀ e₁ (some (.inr .split)) (fun _ => []) [] (w.reverse ++ []) (x.reverse ++ []) [])
      (some (firstCfg e₀ e₁ (some (.inr .load)) (fun _ => []) [] (w.reverse ++ []) (x.reverse ++ []) [])) 1 := by
    first_step
  have h4 := loopRun (f := (firstTM F e₀ e₁).step) (fun (r d : List Bool) =>
    firstCfg e₀ e₁ (some (.inr .load)) (only F.k₀ (d.map e₀.symm)) [] (w.reverse ++ []) r []) 1
    (fun c r d => firstStep _ _ rfl (by

      funext k
      rcases k with j | (_ | _ | _ | _)
      · refine (update_inl_apply (S := only F.k₀ (d.map e₀.symm)) (fun _ => rfl) F.k₀ _ j).trans ?_
        exact (congrArg (fun l => Function.update (only F.k₀ (d.map e₀.symm)) F.k₀ (e₀.symm c :: l) j)
          (only_self F.k₀ (d.map e₀.symm))).trans (congrFun (update_only F.k₀ _ _) j)
      all_goals rfl)) (x.reverse ++ []) []
  have h5 : EvalsToInTime (firstTM F e₀ e₁).step
      (firstCfg e₀ e₁ (some (.inr .load)) (only F.k₀ (((x.reverse ++ []).reverse ++ []).map e₀.symm)) []
        (w.reverse ++ []) [] [])
      (some (firstCfg e₀ e₁ (some (.inl F.main)) (only F.k₀ (((x.reverse ++ []).reverse ++ []).map e₀.symm)) []
        (w.reverse ++ []) [] [])) 1 := by first_step
  rw [List.map_nil, only_nil] at h4
  have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3) h4) h5
  simp only [List.append_nil, List.reverse_reverse] at h
  exact evalsMono h (by simp only [List.length_reverse]; omega)

/-- After `F`: the second word is written, then the answer of `F` on top of it. -/
noncomputable def firstAfter [DecidableEq F.K] (y w : List Bool) :
    EvalsToInTime (firstTM F e₀ e₁).step
      (firstCfg e₀ e₁ (some (.inr .putSecond)) (only F.k₁ (y.map e₁.symm)) [] w.reverse [] [])
      (some (firstCfg e₀ e₁ none (fun _ => []) [] [] [] (y.map .fst ++ w.map .snd))) (w.length + 2 * y.length + 3) := by
  letI : DecidableEq (F.K ⊕ FirstStack) := (firstTM F e₀ e₁).kDecidableEq
  have h1 := loopRun (f := (firstTM F e₀ e₁).step) (fun (r d : List Bool) =>
    firstCfg e₀ e₁ (some (.inr .putSecond)) (only F.k₁ (y.map e₁.symm)) [] r [] (d.map .snd)) 1
    (fun c r d => by first_step) w.reverse []
  have h2 : EvalsToInTime (firstTM F e₀ e₁).step
      (firstCfg e₀ e₁ (some (.inr .putSecond)) (only F.k₁ (y.map e₁.symm)) [] [] []
        ((w.reverse.reverse ++ []).map .snd))
      (some (firstCfg e₀ e₁ (some (.inr .turn)) (only F.k₁ (y.map e₁.symm)) [] [] []
        ((w.reverse.reverse ++ []).map .snd))) 1 := by first_step
  have h3 := loopRun (f := (firstTM F e₀ e₁).step) (fun (r d : List Bool) =>
    firstCfg e₀ e₁ (some (.inr .turn)) (only F.k₁ (r.map e₁.symm)) [] [] d ((w.reverse.reverse ++ []).map .snd)) 1
    (fun c r d => by
      have hh : embedStacks (only F.k₁ ((c :: r).map e₁.symm))
          (firstStacks [] [] d ((w.reverse.reverse ++ []).map .snd)) (.inl F.k₁) = e₁.symm c :: r.map e₁.symm :=
        only_self F.k₁ _
      refine firstStep _ _ ?_ ?_
      · refine (congrArg (fun l => (firstAct F e₀ .turn (firstRead F e₁ .turn (List.head? l))).2) hh).trans rfl
      · refine (congrArg (fun l => pushAll (firstAct F e₀ .turn (firstRead F e₁ .turn (List.head? l))).1
          (Function.update (embedStacks (only F.k₁ ((c :: r).map e₁.symm))
            (firstStacks [] [] d ((w.reverse.reverse ++ []).map .snd))) (.inl F.k₁) l.tail)) hh).trans ?_
        funext k
        rcases k with j | (_ | _ | _ | _)
        · refine (update_inl_apply (S := only F.k₁ ((c :: r).map e₁.symm)) (fun _ => rfl) F.k₁
            (r.map e₁.symm) j).trans ?_
          exact congrFun (update_only F.k₁ _ _) j
        · rfl
        · rfl
        · exact congrArg (· :: d) (e₁.apply_symm_apply c)
        · rfl) y []
  rw [List.map_nil, only_nil] at h3
  have h4 : EvalsToInTime (firstTM F e₀ e₁).step
      (firstCfg e₀ e₁ (some (.inr .turn)) (fun _ => []) [] [] (y.reverse ++ []) ((w.reverse.reverse ++ []).map .snd))
      (some (firstCfg e₀ e₁ (some (.inr .putFirst)) (fun _ => []) [] [] (y.reverse ++ [])
        ((w.reverse.reverse ++ []).map .snd))) 1 := by
    refine firstStep _ _ rfl ?_
    funext k
    rcases k with j | (_ | _ | _ | _)
    · exact (update_inl_apply (S := fun _ => []) (fun _ => rfl) F.k₁ [] j).trans (congrFun (only_nil F.k₁) j)
    all_goals rfl
  have h5 := loopRun (f := (firstTM F e₀ e₁).step) (fun (r d : List Bool) =>
    firstCfg e₀ e₁ (some (.inr .putFirst)) (fun _ => []) [] [] r
      (d.map .fst ++ (w.reverse.reverse ++ []).map .snd)) 1 (fun c r d => by first_step) (y.reverse ++ []) []
  have h6 : EvalsToInTime (firstTM F e₀ e₁).step
      (firstCfg e₀ e₁ (some (.inr .putFirst)) (fun _ => []) [] [] []
        (((y.reverse ++ []).reverse ++ []).map .fst ++ (w.reverse.reverse ++ []).map .snd))
      (some (firstCfg e₀ e₁ none (fun _ => []) [] [] []
        (((y.reverse ++ []).reverse ++ []).map .fst ++ (w.reverse.reverse ++ []).map .snd))) 1 := by first_step
  have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3) h4) h5) h6
  simp only [List.append_nil, List.reverse_reverse] at h
  exact evalsMono h (by simp only [List.length_reverse]; omega)

/-- If `F` gives `y` for `x` in `m` steps, the new machine gives `y` and `w` for `x` and `w`. -/
noncomputable def firstTM_outputs {x y : List Bool} {m : ℕ} (w : List Bool)
    (h : TM2OutputsInTime F (x.map e₀.symm) (some (y.map e₁.symm)) m) :
    TM2OutputsInTime (firstTM F e₀ e₁) (x.map .inl ++ w.map .inr) (some (Counted.encode (y, w, 0)))
      (2 * x.length + 2 * w.length + 2 * y.length + 5 + m) := by
  letI : DecidableEq F.K := F.kDecidableEq
  letI : DecidableEq (F.K ⊕ FirstStack) := (firstTM F e₀ e₁).kDecidableEq
  letI : Fintype (embedAlphabet F FirstAlphabet (.inl F.k₀)) := F.Γk₀Fin
  have r1 := firstBefore (F := F) e₀ e₁ x w
  have r2 : EvalsToInTime (firstTM F e₀ e₁).step
      (firstCfg e₀ e₁ (some (.inl F.main)) (initList F (x.map e₀.symm)).stk [] w.reverse [] [])
      (some (firstCfg e₀ e₁ (some (.inr .putSecond)) (haltList F (y.map e₁.symm)).stk [] w.reverse [] [])) m :=
    embedTMRedirectHalt_outputsInTime F FirstStack.out FirstLabel.putSecond (none : Option Sym) (firstProg F e₀ e₁) h
      none (firstStacks [] w.reverse [] [])
  rw [initList_stk, haltList_stk] at r2
  have r3 := firstAfter (F := F) e₀ e₁ y w
  have r := evalsMono (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ r1 r2) r3)
    (n := 2 * x.length + 2 * w.length + 2 * y.length + 5 + m) (by omega)
  have ha : initList (firstTM F e₀ e₁) (x.map .inl ++ w.map .inr) =
      firstCfg e₀ e₁ (some (.inr .split)) (fun _ => []) (x.map .inl ++ w.map .inr) [] [] [] := by
    refine congrArg (TM2.Cfg.mk _ _) ((initList_stk (firstTM F e₀ e₁) _).trans ?_)
    funext k
    rcases k with j | (_ | _ | _ | _) <;> rfl
  have hb : haltList (firstTM F e₀ e₁) (Counted.encode (y, w, 0)) =
      firstCfg e₀ e₁ none (fun _ => []) [] [] [] (y.map .fst ++ w.map .snd) := by
    refine congrArg (TM2.Cfg.mk _ _) ((haltList_stk (firstTM F e₀ e₁) _).trans ?_)
    funext k
    rcases k with j | (_ | _ | _ | _) <;> rfl
  rw [← ha, ← hb] at r
  exact r

end

/-- **A polynomial-time function on the first of two words.** -/
noncomputable def firstInPolyTime {f : List Bool → List Bool}
    (F : TM2ComputableInPolyTime (Computability.encodingList Bool).encode (Computability.encodingList Bool).encode f) :
    TM2ComputableInPolyTime
      (Computability.encodingProd (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
      Counted.encode (fun a : List Bool × List Bool => ((f a.1, a.2, 0) : Counted)) where
  tm := firstTM F.tm F.inputAlphabet F.outputAlphabet
  inputAlphabet := Equiv.refl (Bool ⊕ Bool)
  outputAlphabet := Equiv.refl Sym
  time := 2 * Polynomial.X + 2 * (Polynomial.X + Polynomial.C (machinePushBound F.tm) * F.time) + 5 + F.time
  outputsFun a := by
    obtain ⟨x, w⟩ := a
    have h : TM2OutputsInTime F.tm (x.map F.inputAlphabet.symm) (some ((f x).map F.outputAlphabet.symm))
      (F.time.eval x.length) := F.outputsFun x
    have hlen := output_length_le F.tm h
    simp only [List.length_map] at hlen
    refine outputsRefl (evalsMono (firstTM_outputs F.inputAlphabet F.outputAlphabet w h) ?_)
    have hx : ((Computability.encodingList Bool).encode x).length = x.length := rfl
    have hl : ((Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode (x, w)).length = x.length + w.length := by
      change (x.map Sum.inl ++ w.map Sum.inr).length = _
      simp
    have hm : F.time.eval x.length ≤ F.time.eval (x.length + w.length) :=
      polynomial_eval_mono F.time (Nat.le_add_right _ _)
    have hc := Nat.mul_le_mul_left (machinePushBound F.tm) hm
    simp only [hl, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_ofNat]
    omega

end ComplexityClasses
