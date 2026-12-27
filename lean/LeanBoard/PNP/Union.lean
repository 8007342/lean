import LeanBoard.PNP.ClosureNP
import LeanBoard.PNP.FirstWord

/-!
# NP is closed under union

If `A` and `B` are in `NP`, then so is the problem `fun x => A x || B x`: given `x`, is at least one of `A x` and
`B x` true?

The checker expects a one-bit tag at the front of the certificate:
* `[]` is rejected;
* `false :: w` asks the trimmed checker for `A` on `(x, w)`;
* `true :: w` asks the trimmed checker for `B` on `(x, w)`.

Trimming `w` to `pA |x|` (for `A`) or `pB |x|` (for `B`) reuses `cutChecker` from `LeanBoard/PNP/ClosureNP.lean` so
that a certificate longer than the chosen problem's own bound cannot trick its checker.

Prior art note (27 December 2026): see `research/lean/orchard-anning-prior-art.md` (`work/4170-osrc`). This exact
closure theorem was not found in Mathlib v4.37.1, Tau Ceti (`0866f4ca4`), open-math-agents (`c0dcfb3`, including all
462 complexity files), Isabelle AFP (26 Dec 2026), or the checked Lean complexity repositories. It is a standard
textbook exercise.
-/

namespace ComplexityClasses

open Turing StateTransition

/-- Route a tagged certificate `b :: w` to `R₁` (when `b = false`) or `R₂` (when `b = true`), rejecting `[]`. -/
def branchVerifier (R₁ R₂ : List Bool × List Bool → Bool) (a : List Bool × List Bool) : Bool :=
  match a.2 with
  | [] => false
  | false :: w => R₁ (a.1, w)
  | true :: w => R₂ (a.1, w)

/-- The checker for the union of two problems in `NP`: dispatch on the leading tag bit and trim the remaining
certificate to the bound of the chosen checker. -/
def unionChecker (pA : Polynomial ℕ) (RA : List Bool × List Bool → Bool) (pB : Polynomial ℕ)
    (RB : List Bool × List Bool → Bool) : List Bool × List Bool → Bool :=
  branchVerifier (cutChecker id pA RA) (cutChecker id pB RB)

/-! ## A branching polynomial-time verifier machine -/

/-- Auxiliary stacks for the branching machine: input, buffered `x`, buffered tail of `w`, and 1-bit output. -/
inductive BranchStack
  | inp | xbuf | wbuf | out
  deriving DecidableEq, Fintype

/-- Auxiliary labels for splitting `(x, w)`, routing on the first bit of `w`, clearing buffers, and finishing. -/
inductive BranchLabel
  | split | clearX | moveWF | loadFW | loadFX | moveWG | loadGW | loadGX | doneF | doneG
  deriving DecidableEq, Fintype

def BranchAlphabet : BranchStack → Type
  | .inp => Bool ⊕ Bool
  | .xbuf => Bool
  | .wbuf => Bool
  | .out => Bool

section BranchMachine

variable (F G : FinTM2)
variable (eF₀ : F.Γ F.k₀ ≃ Bool ⊕ Bool) (eF₁ : F.Γ F.k₁ ≃ Bool)
variable (eG₀ : G.Γ G.k₀ ≃ Bool ⊕ Bool) (eG₁ : G.Γ G.k₁ ≃ Bool)

abbrev BranchK (F G : FinTM2) := F.K ⊕ (G.K ⊕ BranchStack)
abbrev BranchΛ (F G : FinTM2) := F.Λ ⊕ (G.Λ ⊕ BranchLabel)
abbrev Branchσ (F G : FinTM2) := (F.σ × G.σ) × Option (Bool ⊕ Bool)

def branchΓ (F G : FinTM2) : BranchK F G → Type
  | .inl k => F.Γ k
  | .inr (.inl k) => G.Γ k
  | .inr (.inr k) => BranchAlphabet k

def branchStacks {F G : FinTM2} (S : ∀ k, List (F.Γ k)) (T : ∀ k, List (G.Γ k))
    (inp : List (Bool ⊕ Bool)) (xbuf wbuf out : List Bool) : ∀ k, List (branchΓ F G k)
  | .inl k => S k
  | .inr (.inl k) => T k
  | .inr (.inr .inp) => inp
  | .inr (.inr .xbuf) => xbuf
  | .inr (.inr .wbuf) => wbuf
  | .inr (.inr .out) => out

/-- Lift a statement of `F` into `branchTM`, redirecting `.halt` to `.inr (.inr .doneF)`. -/
def embedFStmt : TM2.Stmt F.Γ F.Λ F.σ → TM2.Stmt (branchΓ F G) (BranchΛ F G) (Branchσ F G)
  | .push k f q => .push (.inl k) (fun s => f s.1.1) (embedFStmt q)
  | .peek k f q => .peek (.inl k) (fun s o => ((f s.1.1 o, s.1.2), s.2)) (embedFStmt q)
  | .pop k f q => .pop (.inl k) (fun s o => ((f s.1.1 o, s.1.2), s.2)) (embedFStmt q)
  | .load f q => .load (fun s => ((f s.1.1, s.1.2), s.2)) (embedFStmt q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1.1) (embedFStmt q₁) (embedFStmt q₂)
  | .goto f => .goto (fun s => .inl (f s.1.1))
  | .halt => .goto (fun _ => .inr (.inr .doneF))

/-- Lift a statement of `G` into `branchTM`, redirecting `.halt` to `.inr (.inr .doneG)`. -/
def embedGStmt : TM2.Stmt G.Γ G.Λ G.σ → TM2.Stmt (branchΓ F G) (BranchΛ F G) (Branchσ F G)
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.1.2) (embedGStmt q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => ((s.1.1, f s.1.2 o), s.2)) (embedGStmt q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => ((s.1.1, f s.1.2 o), s.2)) (embedGStmt q)
  | .load f q => .load (fun s => ((s.1.1, f s.1.2), s.2)) (embedGStmt q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1.2) (embedGStmt q₁) (embedGStmt q₂)
  | .goto f => .goto (fun s => .inr (.inl (f s.1.2)))
  | .halt => .goto (fun _ => .inr (.inr .doneG))

def branchSrc : BranchLabel → BranchK F G
  | .split => .inr (.inr .inp)
  | .clearX => .inr (.inr .xbuf)
  | .moveWF => .inr (.inr .inp)
  | .loadFW => .inr (.inr .wbuf)
  | .loadFX => .inr (.inr .xbuf)
  | .moveWG => .inr (.inr .inp)
  | .loadGW => .inr (.inr .wbuf)
  | .loadGX => .inr (.inr .xbuf)
  | .doneF => .inl F.k₁
  | .doneG => .inr (.inl G.k₁)

def branchRead : ∀ l, Option (branchΓ F G (branchSrc F G l)) → Option (Bool ⊕ Bool)
  | .split, o => o
  | .clearX, o => Option.map Sum.inl o
  | .moveWF, o => o
  | .loadFW, o => Option.map Sum.inr o
  | .loadFX, o => Option.map Sum.inl o
  | .moveWG, o => o
  | .loadGW, o => Option.map Sum.inr o
  | .loadGX, o => Option.map Sum.inl o
  | .doneF, o => Option.map (fun c => Sum.inl (eF₁ c)) o
  | .doneG, o => Option.map (fun c => Sum.inl (eG₁ c)) o

def branchAct : BranchLabel → Option (Bool ⊕ Bool) →
    List (Σ k, branchΓ F G k) × Option (BranchΛ F G)
  | .split, some (.inl b) => ([⟨.inr (.inr .xbuf), b⟩], some (.inr (.inr .split)))
  | .split, some (.inr false) => ([], some (.inr (.inr .moveWF)))
  | .split, some (.inr true) => ([], some (.inr (.inr .moveWG)))
  | .split, none => ([], some (.inr (.inr .clearX)))
  | .clearX, some _ => ([], some (.inr (.inr .clearX)))
  | .clearX, none => ([⟨.inr (.inr .out), false⟩], none)
  | .moveWF, some (.inr b) => ([⟨.inr (.inr .wbuf), b⟩], some (.inr (.inr .moveWF)))
  | .moveWF, some (.inl _) => ([], some (.inr (.inr .moveWF)))
  | .moveWF, none => ([], some (.inr (.inr .loadFW)))
  | .loadFW, some (.inr b) => ([⟨.inl F.k₀, eF₀.symm (.inr b)⟩], some (.inr (.inr .loadFW)))
  | .loadFW, some (.inl _) => ([], some (.inr (.inr .loadFW)))
  | .loadFW, none => ([], some (.inr (.inr .loadFX)))
  | .loadFX, some (.inl b) => ([⟨.inl F.k₀, eF₀.symm (.inl b)⟩], some (.inr (.inr .loadFX)))
  | .loadFX, some (.inr _) => ([], some (.inr (.inr .loadFX)))
  | .loadFX, none => ([], some (.inl F.main))
  | .moveWG, some (.inr b) => ([⟨.inr (.inr .wbuf), b⟩], some (.inr (.inr .moveWG)))
  | .moveWG, some (.inl _) => ([], some (.inr (.inr .moveWG)))
  | .moveWG, none => ([], some (.inr (.inr .loadGW)))
  | .loadGW, some (.inr b) => ([⟨.inr (.inl G.k₀), eG₀.symm (.inr b)⟩], some (.inr (.inr .loadGW)))
  | .loadGW, some (.inl _) => ([], some (.inr (.inr .loadGW)))
  | .loadGW, none => ([], some (.inr (.inr .loadGX)))
  | .loadGX, some (.inl b) => ([⟨.inr (.inl G.k₀), eG₀.symm (.inl b)⟩], some (.inr (.inr .loadGX)))
  | .loadGX, some (.inr _) => ([], some (.inr (.inr .loadGX)))
  | .loadGX, none => ([], some (.inr (.inl G.main)))
  | .doneF, some (.inl b) => ([⟨.inr (.inr .out), b⟩], none)
  | .doneF, _ => ([], none)
  | .doneG, some (.inl b) => ([⟨.inr (.inr .out), b⟩], none)
  | .doneG, _ => ([], none)

noncomputable def branchProg (l : BranchLabel) :
    TM2.Stmt (branchΓ F G) (BranchΛ F G) (Branchσ F G) :=
  letI : DecidableEq F.K := F.kDecidableEq
  letI : DecidableEq G.K := G.kDecidableEq
  tableStmt (none : Option (Bool ⊕ Bool)) (branchSrc F G l) (branchRead F G eF₁ eG₁ l)
    (branchAct F G eF₀ eG₀ l)

noncomputable def branchTM : FinTM2 := by
  letI : DecidableEq F.K := F.kDecidableEq
  letI : DecidableEq G.K := G.kDecidableEq
  letI : Fintype F.K := F.kFin
  letI : Fintype G.K := G.kFin
  letI : Fintype F.Λ := F.ΛFin
  letI : Fintype G.Λ := G.ΛFin
  letI : Fintype F.σ := F.σFin
  letI : Fintype G.σ := G.σFin
  exact {
    K := BranchK F G
    k₀ := .inr (.inr .inp)
    k₁ := .inr (.inr .out)
    Γ := branchΓ F G
    Λ := BranchΛ F G
    main := .inr (.inr .split)
    σ := Branchσ F G
    initialState := ((F.initialState, G.initialState), none)
    Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
    m
      | .inl l => embedFStmt F G (F.m l)
      | .inr (.inl l) => embedGStmt F G (G.m l)
      | .inr (.inr l) => branchProg F G eF₀ eF₁ eG₀ eG₁ l
  }

variable {F G}

noncomputable def branchCfg (l : Option (BranchΛ F G)) (S : ∀ k, List (F.Γ k)) (T : ∀ k, List (G.Γ k))
    (inp : List (Bool ⊕ Bool)) (xbuf wbuf out : List Bool) : (branchTM F G eF₀ eF₁ eG₀ eG₁).Cfg :=
  ⟨l, ((F.initialState, G.initialState), none), branchStacks S T inp xbuf wbuf out⟩

section Updates

variable [DecidableEq F.K] [DecidableEq G.K] [DecidableEq (BranchK F G)]

omit [DecidableEq G.K] in
private theorem update_branchStacks_F (S : ∀ k, List (F.Γ k)) (T : ∀ k, List (G.Γ k))
    (inp : List (Bool ⊕ Bool)) (xbuf wbuf out : List Bool) (k : F.K) (xs : List (F.Γ k)) :
    Function.update (branchStacks S T inp xbuf wbuf out) (.inl k) xs =
      branchStacks (Function.update S k xs) T inp xbuf wbuf out := by
  funext i
  rcases i with j | j | j
  · by_cases h : j = k
    · subst h
      exact (Function.update_self ..).trans (Function.update_self j xs S).symm
    · refine (Function.update_of_ne (fun e => h (Sum.inl.inj e)) ..).trans ?_
      exact (Function.update_of_ne h xs S : Function.update S k xs j = S j).symm
  · simp [Function.update, branchStacks]; rfl
  · cases j <;> (simp [Function.update, branchStacks]; rfl)

omit [DecidableEq F.K] in
private theorem update_branchStacks_G (S : ∀ k, List (F.Γ k)) (T : ∀ k, List (G.Γ k))
    (inp : List (Bool ⊕ Bool)) (xbuf wbuf out : List Bool) (k : G.K) (xs : List (G.Γ k)) :
    Function.update (branchStacks S T inp xbuf wbuf out) (.inr (.inl k)) xs =
      branchStacks S (Function.update T k xs) inp xbuf wbuf out := by
  funext i
  rcases i with j | j | j
  · simp [Function.update, branchStacks]; rfl
  · by_cases h : j = k
    · subst h
      exact (Function.update_self ..).trans (Function.update_self j xs T).symm
    · refine (Function.update_of_ne (fun e => h (Sum.inl.inj (Sum.inr.inj e))) ..).trans ?_
      exact (Function.update_of_ne h xs T : Function.update T k xs j = T j).symm
  · cases j <;> (simp [Function.update, branchStacks]; rfl)

end Updates

section Sim

private theorem embedFStmt_stepAux [DecidableEq F.K] [DecidableEq G.K] [DecidableEq (BranchK F G)]
    (q : TM2.Stmt F.Γ F.Λ F.σ) (v : F.σ) (v' : G.σ) (o : Option (Bool ⊕ Bool))
    (S : ∀ k, List (F.Γ k)) (T : ∀ k, List (G.Γ k))
    (inp : List (Bool ⊕ Bool)) (xbuf wbuf out : List Bool) :
    TM2.stepAux (embedFStmt F G q) ((v, v'), o) (branchStacks S T inp xbuf wbuf out) =
      ⟨(TM2.stepAux q v S).l.elim (some (.inr (.inr .doneF))) (fun l => some (.inl l)),
        (((TM2.stepAux q v S).var, v'), o),
        branchStacks (TM2.stepAux q v S).stk T inp xbuf wbuf out⟩ := by
  induction q generalizing v S with
  | push k f q ih =>
      exact (congrArg (TM2.stepAux (embedFStmt F G q) ((v, v'), o))
        (update_branchStacks_F S T inp xbuf wbuf out k (f v :: S k))).trans (ih _ _)
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
      exact (congrArg (TM2.stepAux (embedFStmt F G q) ((f v (S k).head?, v'), o))
        (update_branchStacks_F S T inp xbuf wbuf out k (S k).tail)).trans (ih _ _)
  | load f q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedFStmt, TM2.stepAux]
      cases f v
      · exact ih₂ _ _
      · exact ih₁ _ _
  | goto f => rfl
  | halt => rfl

private theorem embedGStmt_stepAux [DecidableEq F.K] [DecidableEq G.K] [DecidableEq (BranchK F G)]
    (q : TM2.Stmt G.Γ G.Λ G.σ) (v : F.σ) (v' : G.σ) (o : Option (Bool ⊕ Bool))
    (S : ∀ k, List (F.Γ k)) (T : ∀ k, List (G.Γ k))
    (inp : List (Bool ⊕ Bool)) (xbuf wbuf out : List Bool) :
    TM2.stepAux (embedGStmt F G q) ((v, v'), o) (branchStacks S T inp xbuf wbuf out) =
      ⟨(TM2.stepAux q v' T).l.elim (some (.inr (.inr .doneG))) (fun l => some (.inr (.inl l))),
        ((v, (TM2.stepAux q v' T).var), o),
        branchStacks S (TM2.stepAux q v' T).stk inp xbuf wbuf out⟩ := by
  induction q generalizing v' T with
  | push k f q ih =>
      exact (congrArg (TM2.stepAux (embedGStmt F G q) ((v, v'), o))
        (update_branchStacks_G S T inp xbuf wbuf out k (f v' :: T k))).trans (ih _ _)
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
      exact (congrArg (TM2.stepAux (embedGStmt F G q) ((v, f v' (T k).head?), o))
        (update_branchStacks_G S T inp xbuf wbuf out k (T k).tail)).trans (ih _ _)
  | load f q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedGStmt, TM2.stepAux]
      cases f v'
      · exact ih₂ _ _
      · exact ih₁ _ _
  | goto f => rfl
  | halt => rfl

private def embedFCfg (c : F.Cfg) : (branchTM F G eF₀ eF₁ eG₀ eG₁).Cfg where
  l := c.l.elim (some (.inr (.inr .doneF))) (fun l => some (.inl l))
  var := ((c.var, G.initialState), none)
  stk := branchStacks c.stk (fun _ => []) [] [] [] []

private def embedGCfg (c : G.Cfg) : (branchTM F G eF₀ eF₁ eG₀ eG₁).Cfg where
  l := c.l.elim (some (.inr (.inr .doneG))) (fun l => some (.inr (.inl l)))
  var := ((F.initialState, c.var), none)
  stk := branchStacks (fun _ => []) c.stk [] [] [] []

private theorem embedFCfg_step {a b : F.Cfg} (hab : F.step a = some b) :
    (branchTM F G eF₀ eF₁ eG₀ eG₁).step (embedFCfg eF₀ eF₁ eG₀ eG₁ a) =
      some (embedFCfg eF₀ eF₁ eG₀ eG₁ b) := by
  let _ : DecidableEq F.K := F.kDecidableEq
  let _ : DecidableEq G.K := G.kDecidableEq
  let _ : DecidableEq (BranchK F G) := (branchTM F G eF₀ eF₁ eG₀ eG₁).kDecidableEq
  cases a with
  | mk l v S =>
    cases l with
    | none => cases hab
    | some l =>
      change some (TM2.stepAux (F.m l) v S) = some b at hab
      injection hab with hab
      subst hab
      change some (TM2.stepAux (embedFStmt F G (F.m l)) ((v, G.initialState), none)
        (branchStacks S (fun _ => []) [] [] [] [])) = some (embedFCfg eF₀ eF₁ eG₀ eG₁ (TM2.stepAux (F.m l) v S))
      exact congrArg some (embedFStmt_stepAux (F := F) (G := G) (F.m l) v G.initialState none S (fun _ => []) [] [] [] [])

private theorem embedGCfg_step {a b : G.Cfg} (hab : G.step a = some b) :
    (branchTM F G eF₀ eF₁ eG₀ eG₁).step (embedGCfg eF₀ eF₁ eG₀ eG₁ a) =
      some (embedGCfg eF₀ eF₁ eG₀ eG₁ b) := by
  let _ : DecidableEq F.K := F.kDecidableEq
  let _ : DecidableEq G.K := G.kDecidableEq
  let _ : DecidableEq (BranchK F G) := (branchTM F G eF₀ eF₁ eG₀ eG₁).kDecidableEq
  cases a with
  | mk l v T =>
    cases l with
    | none => cases hab
    | some l =>
      change some (TM2.stepAux (G.m l) v T) = some b at hab
      injection hab with hab
      subst hab
      change some (TM2.stepAux (embedGStmt F G (G.m l)) ((F.initialState, v), none)
        (branchStacks (fun _ => []) T [] [] [] [])) = some (embedGCfg eF₀ eF₁ eG₀ eG₁ (TM2.stepAux (G.m l) v T))
      exact congrArg some (embedGStmt_stepAux (F := F) (G := G) (G.m l) F.initialState v none (fun _ => []) T [] [] [] [])

private theorem iterate_bind_map {α β : Type} (f : α → Option α) (g : β → Option β) (h : α → β)
    (hfg : ∀ a b, f a = some b → g (h a) = some (h b)) :
    ∀ k a c, (flip bind f)^[k] (some a) = some c → (flip bind g)^[k] (some (h a)) = some (h c) := by
  intro k
  induction k with
  | zero => intro a c heq; exact congrArg (some ∘ h) (Option.some.inj heq)
  | succ k ih =>
    intro a c heq
    rw [Function.iterate_succ_apply] at heq ⊢
    cases hs : f a with
    | none =>
      have : (flip bind f) (some a) = none := hs
      rw [this] at heq
      have hnone : ∀ n, (flip bind f)^[n] none = none := fun n => by
        induction n with
        | zero => rfl
        | succ n ihn => rw [Function.iterate_succ_apply]; exact ihn
      rw [hnone] at heq
      cases heq
    | some b =>
      have h1 : (flip bind f) (some a) = some b := hs
      have h2 : (flip bind g) (some (h a)) = some (h b) := hfg a b hs
      rw [h1] at heq
      rw [h2]
      exact ih b c heq

private noncomputable def liftRunF {c c' : F.Cfg} {m : ℕ} (h : EvalsToInTime F.step c (some c') m) :
    EvalsToInTime (branchTM F G eF₀ eF₁ eG₀ eG₁).step
      (embedFCfg eF₀ eF₁ eG₀ eG₁ c) (some (embedFCfg eF₀ eF₁ eG₀ eG₁ c')) m where
  steps := h.steps
  evals_in_steps := iterate_bind_map F.step (branchTM F G eF₀ eF₁ eG₀ eG₁).step
    (embedFCfg eF₀ eF₁ eG₀ eG₁) (fun _ _ => embedFCfg_step eF₀ eF₁ eG₀ eG₁) h.steps c c' h.evals_in_steps
  steps_le_m := h.steps_le_m

private noncomputable def liftRunG {c c' : G.Cfg} {m : ℕ} (h : EvalsToInTime G.step c (some c') m) :
    EvalsToInTime (branchTM F G eF₀ eF₁ eG₀ eG₁).step
      (embedGCfg eF₀ eF₁ eG₀ eG₁ c) (some (embedGCfg eF₀ eF₁ eG₀ eG₁ c')) m where
  steps := h.steps
  evals_in_steps := iterate_bind_map G.step (branchTM F G eF₀ eF₁ eG₀ eG₁).step
    (embedGCfg eF₀ eF₁ eG₀ eG₁) (fun _ _ => embedGCfg_step eF₀ eF₁ eG₀ eG₁) h.steps c c' h.evals_in_steps
  steps_le_m := h.steps_le_m

private noncomputable def branchStep [inst : DecidableEq (BranchK F G)] {l : BranchLabel}
    {S S' : ∀ k, List (F.Γ k)} {T T' : ∀ k, List (G.Γ k)}
    {inp inp' : List (Bool ⊕ Bool)} {x x' w w' o o' : List Bool} {l' : Option (BranchΛ F G)}
    (hl : (branchAct F G eF₀ eG₀ l (branchRead F G eF₁ eG₁ l
      (branchStacks S T inp x w o (branchSrc F G l)).head?)).2 = l')
    (hS : pushAll (branchAct F G eF₀ eG₀ l (branchRead F G eF₁ eG₁ l
      (branchStacks S T inp x w o (branchSrc F G l)).head?)).1
      (Function.update (branchStacks S T inp x w o) (branchSrc F G l)
        (branchStacks S T inp x w o (branchSrc F G l)).tail) =
      branchStacks S' T' inp' x' w' o') :
    EvalsToInTime (branchTM F G eF₀ eF₁ eG₀ eG₁).step
      (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr l))) S T inp x w o)
      (some (branchCfg eF₀ eF₁ eG₀ eG₁ l' S' T' inp' x' w' o')) 1 :=
  evalsToInTimeOneStep _ _ _ (by
    letI : DecidableEq F.K := F.kDecidableEq
    letI : DecidableEq G.K := G.kDecidableEq
    obtain rfl : inst = (branchTM F G eF₀ eF₁ eG₀ eG₁).kDecidableEq := Subsingleton.elim _ _
    have h := tableStmt_stepAux (none : Option (Bool ⊕ Bool)) (branchSrc F G l)
      (branchRead F G eF₁ eG₁ l) (branchAct F G eF₀ eG₀ l)
      (F.initialState, G.initialState) none (branchStacks S T inp x w o)
    rw [hl] at h
    exact congrArg some (h.trans (congrArg (TM2.Cfg.mk _ _) hS)))

macro "b_step" : tactic =>
  `(tactic| exact branchStep _ _ _ _ rfl (by funext k; rcases k with j | j | (_ | _ | _ | _) <;> rfl))

private noncomputable def branchSplitX [DecidableEq F.K] [DecidableEq G.K]
    (x : List Bool) (rest : List (Bool ⊕ Bool)) :
    EvalsToInTime (branchTM F G eF₀ eF₁ eG₀ eG₁).step
      (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .split))) (fun _ => []) (fun _ => [])
        (x.map .inl ++ rest) [] [] [])
      (some (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .split))) (fun _ => []) (fun _ => [])
        rest x.reverse [] [])) x.length := by
  letI : DecidableEq (BranchK F G) := (branchTM F G eF₀ eF₁ eG₀ eG₁).kDecidableEq
  have h := loopRun (f := (branchTM F G eF₀ eF₁ eG₀ eG₁).step)
    (fun (r d : List Bool) => branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .split)))
      (fun _ => []) (fun _ => []) (r.map .inl ++ rest) d [] []) 1
    (fun c r d => by b_step) x []
  simpa using h

private noncomputable def branchOutputsNil [DecidableEq F.K] [DecidableEq G.K] (x : List Bool) :
    TM2OutputsInTime (branchTM F G eF₀ eF₁ eG₀ eG₁) (x.map .inl) (some [false]) (2 * x.length + 2) := by
  letI : DecidableEq (BranchK F G) := (branchTM F G eF₀ eF₁ eG₀ eG₁).kDecidableEq
  have h1 := branchSplitX (F := F) (G := G) eF₀ eF₁ eG₀ eG₁ x []
  rw [List.append_nil] at h1
  have h2 : EvalsToInTime (branchTM F G eF₀ eF₁ eG₀ eG₁).step
      (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .split))) (fun _ => []) (fun _ => []) [] x.reverse [] [])
      (some (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .clearX))) (fun _ => []) (fun _ => []) [] x.reverse [] [])) 1 := by
    b_step
  have h3 := loopRun (f := (branchTM F G eF₀ eF₁ eG₀ eG₁).step)
    (fun (r _ : List Bool) => branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .clearX)))
      (fun _ => []) (fun _ => []) [] r [] []) 1
    (fun c r d => by b_step) x.reverse []
  have h4 : EvalsToInTime (branchTM F G eF₀ eF₁ eG₀ eG₁).step
      (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .clearX))) (fun _ => []) (fun _ => []) [] [] [] [])
      (some (branchCfg eF₀ eF₁ eG₀ eG₁ none (fun _ => []) (fun _ => []) [] [] [] [false])) 1 := by
    b_step
  have h := evalsMono
    (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
      (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3) h4)
    (n := 2 * x.length + 2) (by simp only [List.length_reverse]; omega)
  have ha : initList (branchTM F G eF₀ eF₁ eG₀ eG₁) (x.map .inl) =
      branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .split))) (fun _ => []) (fun _ => []) (x.map .inl) [] [] [] := by
    refine congrArg (TM2.Cfg.mk _ _) ((initList_stk (branchTM F G eF₀ eF₁ eG₀ eG₁) _).trans ?_)
    funext k; rcases k with j | j | (_ | _ | _ | _) <;> rfl
  have hb : haltList (branchTM F G eF₀ eF₁ eG₀ eG₁) [false] =
      branchCfg eF₀ eF₁ eG₀ eG₁ none (fun _ => []) (fun _ => []) [] [] [] [false] := by
    refine congrArg (TM2.Cfg.mk _ _) ((haltList_stk (branchTM F G eF₀ eF₁ eG₀ eG₁) _).trans ?_)
    funext k; rcases k with j | j | (_ | _ | _ | _) <;> rfl
  rw [← ha, ← hb] at h
  exact h

private noncomputable def branchOutputsFalse [DecidableEq F.K] [DecidableEq G.K]
    (x w : List Bool) (out : Bool) {m : ℕ}
    (hF : TM2OutputsInTime F ((x.map Sum.inl ++ w.map Sum.inr).map eF₀.symm) (some [eF₁.symm out]) m) :
    TM2OutputsInTime (branchTM F G eF₀ eF₁ eG₀ eG₁) (x.map Sum.inl ++ (false :: w).map Sum.inr)
      (some [out]) (2 * x.length + 2 * w.length + 5 + m) := by
  letI : DecidableEq (BranchK F G) := (branchTM F G eF₀ eF₁ eG₀ eG₁).kDecidableEq
  have h1 := branchSplitX (F := F) (G := G) eF₀ eF₁ eG₀ eG₁ x (Sum.inr false :: w.map Sum.inr)
  have h2 : EvalsToInTime (branchTM F G eF₀ eF₁ eG₀ eG₁).step
      (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .split))) (fun _ => []) (fun _ => [])
        (Sum.inr false :: w.map Sum.inr) x.reverse [] [])
      (some (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .moveWF))) (fun _ => []) (fun _ => [])
        (w.map Sum.inr) x.reverse [] [])) 1 := by b_step
  have h3 := loopRun (f := (branchTM F G eF₀ eF₁ eG₀ eG₁).step)
    (fun (r d : List Bool) => branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .moveWF)))
      (fun _ => []) (fun _ => []) (r.map Sum.inr) x.reverse d []) 1
    (fun c r d => by b_step) w []
  simp only [List.map_nil, List.append_nil] at h3
  have h4 : EvalsToInTime (branchTM F G eF₀ eF₁ eG₀ eG₁).step
      (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .moveWF))) (fun _ => []) (fun _ => [])
        [] x.reverse w.reverse [])
      (some (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .loadFW))) (fun _ => []) (fun _ => [])
        [] x.reverse w.reverse [])) 1 := by b_step
  have h5 := loopRun (f := (branchTM F G eF₀ eF₁ eG₀ eG₁).step)
    (fun (r d : List Bool) => branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .loadFW)))
      (only F.k₀ ((d.map Sum.inr).map eF₀.symm)) (fun _ => []) [] x.reverse r []) 1
    (fun c r d => branchStep _ _ _ _ rfl (by
      funext k
      rcases k with j | j | (_ | _ | _ | _)
      · have hupd := update_branchStacks_F (G := G) (only F.k₀ ((d.map Sum.inr).map eF₀.symm)) (fun _ => [])
          [] x.reverse r [] F.k₀ (eF₀.symm (.inr c) :: (only F.k₀ ((d.map Sum.inr).map eF₀.symm)) F.k₀)
        refine (congrFun hupd (.inl j)).trans ?_
        simp only [branchStacks, only_self, List.map_cons]
        exact congrFun (update_only F.k₀ _ _) j
      all_goals rfl)) w.reverse []
  simp only [List.map_nil, only_nil, List.append_nil, List.reverse_reverse] at h5
  have h6 : EvalsToInTime (branchTM F G eF₀ eF₁ eG₀ eG₁).step
      (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .loadFW)))
        (only F.k₀ ((w.map Sum.inr).map eF₀.symm)) (fun _ => []) [] x.reverse [] [])
      (some (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .loadFX)))
        (only F.k₀ ((w.map Sum.inr).map eF₀.symm)) (fun _ => []) [] x.reverse [] [])) 1 := by b_step
  have h7 := loopRun (f := (branchTM F G eF₀ eF₁ eG₀ eG₁).step)
    (fun (r d : List Bool) => branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .loadFX)))
      (only F.k₀ ((d.map Sum.inl ++ w.map Sum.inr).map eF₀.symm)) (fun _ => []) [] r [] []) 1
    (fun c r d => branchStep _ _ _ _ rfl (by
      funext k
      rcases k with j | j | (_ | _ | _ | _)
      · have hupd := update_branchStacks_F (G := G) (only F.k₀ ((d.map Sum.inl ++ w.map Sum.inr).map eF₀.symm)) (fun _ => [])
          [] r [] [] F.k₀ (eF₀.symm (.inl c) :: (only F.k₀ ((d.map Sum.inl ++ w.map Sum.inr).map eF₀.symm)) F.k₀)
        refine (congrFun hupd (.inl j)).trans ?_
        simp only [branchStacks, only_self, List.map_cons, List.cons_append]
        exact congrFun (update_only F.k₀ _ _) j
      all_goals rfl)) x.reverse []
  simp only [List.map_nil, List.nil_append, List.append_nil, List.reverse_reverse] at h7
  have h8 : EvalsToInTime (branchTM F G eF₀ eF₁ eG₀ eG₁).step
      (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .loadFX)))
        (only F.k₀ ((x.map Sum.inl ++ w.map Sum.inr).map eF₀.symm)) (fun _ => []) [] [] [] [])
      (some (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inl F.main))
        (only F.k₀ ((x.map Sum.inl ++ w.map Sum.inr).map eF₀.symm)) (fun _ => []) [] [] [] [])) 1 := by b_step
  have h9 := liftRunF (F := F) (G := G) eF₀ eF₁ eG₀ eG₁ hF
  have h9' : EvalsToInTime (branchTM F G eF₀ eF₁ eG₀ eG₁).step
      (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inl F.main))
        (only F.k₀ ((x.map Sum.inl ++ w.map Sum.inr).map eF₀.symm)) (fun _ => []) [] [] [] [])
      (some (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .doneF)))
        (only F.k₁ [eF₁.symm out]) (fun _ => []) [] [] [] [])) m := by
    have ei : branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inl F.main))
        (only F.k₀ ((x.map Sum.inl ++ w.map Sum.inr).map eF₀.symm)) (fun _ => []) [] [] [] [] =
        embedFCfg eF₀ eF₁ eG₀ eG₁ (initList F ((x.map Sum.inl ++ w.map Sum.inr).map eF₀.symm)) :=
      congrArg (TM2.Cfg.mk _ _) (congrArg (fun s => branchStacks s (fun _ => []) [] [] [] [])
        (initList_stk F _).symm)
    have eh : branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .doneF)))
        (only F.k₁ [eF₁.symm out]) (fun _ => []) [] [] [] [] =
        embedFCfg eF₀ eF₁ eG₀ eG₁ (haltList F [eF₁.symm out]) :=
      congrArg (TM2.Cfg.mk _ _) (congrArg (fun s => branchStacks s (fun _ => []) [] [] [] [])
        (haltList_stk F _).symm)
    rw [ei, eh]
    exact h9
  have h10 : EvalsToInTime (branchTM F G eF₀ eF₁ eG₀ eG₁).step
      (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .doneF)))
        (only F.k₁ [eF₁.symm out]) (fun _ => []) [] [] [] [])
      (some (branchCfg eF₀ eF₁ eG₀ eG₁ none (fun _ => []) (fun _ => []) [] [] [] [out])) 1 := by
    have hh : branchStacks (G := G) (only F.k₁ [eF₁.symm out]) (fun _ => []) [] [] [] []
        (.inl F.k₁ : BranchK F G) = [eF₁.symm out] :=
      only_self F.k₁ _
    have hres : (branchAct F G eF₀ eG₀ .doneF
        (branchRead F G eF₁ eG₁ .doneF (branchStacks (G := G) (only F.k₁ [eF₁.symm out]) (fun _ => []) [] [] [] []
          (.inl F.k₁ : BranchK F G)).head?)) = ([⟨.inr (.inr .out), out⟩], none) := by
      rw [hh]
      dsimp only [branchRead, List.head?, Option.map]
      rw [eF₁.apply_symm_apply]
      rfl
    have htail : (branchStacks (G := G) (only F.k₁ [eF₁.symm out]) (fun _ => []) [] [] [] []
        (.inl F.k₁ : BranchK F G)).tail = [] := by
      rw [hh]; rfl
    refine branchStep _ _ _ _ ?_ ?_
    · dsimp only [branchSrc]; rw [hres]
    · dsimp only [branchSrc]
      rw [hres, htail]
      dsimp only [pushAll]
      funext k
      rcases k with j | j | (_ | _ | _ | _)
      · by_cases hjk : j = F.k₁
        · subst hjk; simp [Function.update, branchStacks]; rfl
        · simp [Function.update, branchStacks, only, hjk]; rfl
      all_goals (simp [Function.update, branchStacks]; rfl)
  have hall :=
    EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3) h4) h5) h6) h7) h8) h9') h10
  have hfin := evalsMono hall (n := 2 * x.length + 2 * w.length + 5 + m) (by
    simp only [List.length_reverse]; omega)
  have ha : initList (branchTM F G eF₀ eF₁ eG₀ eG₁) (x.map Sum.inl ++ (false :: w).map Sum.inr) =
      branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .split))) (fun _ => []) (fun _ => [])
        (x.map Sum.inl ++ (Sum.inr false :: w.map Sum.inr)) [] [] [] := by
    refine congrArg (TM2.Cfg.mk _ _) ((initList_stk (branchTM F G eF₀ eF₁ eG₀ eG₁) _).trans ?_)
    funext k; rcases k with j | j | (_ | _ | _ | _) <;> rfl
  have hb : haltList (branchTM F G eF₀ eF₁ eG₀ eG₁) [out] =
      branchCfg eF₀ eF₁ eG₀ eG₁ none (fun _ => []) (fun _ => []) [] [] [] [out] := by
    refine congrArg (TM2.Cfg.mk _ _) ((haltList_stk (branchTM F G eF₀ eF₁ eG₀ eG₁) _).trans ?_)
    funext k; rcases k with j | j | (_ | _ | _ | _) <;> rfl
  rw [← ha, ← hb] at hfin
  exact hfin

private noncomputable def branchOutputsTrue [DecidableEq F.K] [DecidableEq G.K]
    (x w : List Bool) (out : Bool) {m : ℕ}
    (hG : TM2OutputsInTime G ((x.map Sum.inl ++ w.map Sum.inr).map eG₀.symm) (some [eG₁.symm out]) m) :
    TM2OutputsInTime (branchTM F G eF₀ eF₁ eG₀ eG₁) (x.map Sum.inl ++ (true :: w).map Sum.inr)
      (some [out]) (2 * x.length + 2 * w.length + 5 + m) := by
  letI : DecidableEq (BranchK F G) := (branchTM F G eF₀ eF₁ eG₀ eG₁).kDecidableEq
  have h1 := branchSplitX (F := F) (G := G) eF₀ eF₁ eG₀ eG₁ x (Sum.inr true :: w.map Sum.inr)
  have h2 : EvalsToInTime (branchTM F G eF₀ eF₁ eG₀ eG₁).step
      (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .split))) (fun _ => []) (fun _ => [])
        (Sum.inr true :: w.map Sum.inr) x.reverse [] [])
      (some (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .moveWG))) (fun _ => []) (fun _ => [])
        (w.map Sum.inr) x.reverse [] [])) 1 := by b_step
  have h3 := loopRun (f := (branchTM F G eF₀ eF₁ eG₀ eG₁).step)
    (fun (r d : List Bool) => branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .moveWG)))
      (fun _ => []) (fun _ => []) (r.map Sum.inr) x.reverse d []) 1
    (fun c r d => by b_step) w []
  simp only [List.map_nil, List.append_nil] at h3
  have h4 : EvalsToInTime (branchTM F G eF₀ eF₁ eG₀ eG₁).step
      (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .moveWG))) (fun _ => []) (fun _ => [])
        [] x.reverse w.reverse [])
      (some (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .loadGW))) (fun _ => []) (fun _ => [])
        [] x.reverse w.reverse [])) 1 := by b_step
  have h5 := loopRun (f := (branchTM F G eF₀ eF₁ eG₀ eG₁).step)
    (fun (r d : List Bool) => branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .loadGW)))
      (fun _ => []) (only G.k₀ ((d.map Sum.inr).map eG₀.symm)) [] x.reverse r []) 1
    (fun c r d => branchStep _ _ _ _ rfl (by
      funext k
      rcases k with j | j | (_ | _ | _ | _)
      · rfl
      · have hupd := update_branchStacks_G (F := F) (fun _ => []) (only G.k₀ ((d.map Sum.inr).map eG₀.symm))
          [] x.reverse r [] G.k₀ (eG₀.symm (.inr c) :: (only G.k₀ ((d.map Sum.inr).map eG₀.symm)) G.k₀)
        refine (congrFun hupd (.inr (.inl j))).trans ?_
        simp only [branchStacks, only_self, List.map_cons]
        exact congrFun (update_only G.k₀ _ _) j
      all_goals rfl)) w.reverse []
  simp only [List.map_nil, only_nil, List.append_nil, List.reverse_reverse] at h5
  have h6 : EvalsToInTime (branchTM F G eF₀ eF₁ eG₀ eG₁).step
      (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .loadGW)))
        (fun _ => []) (only G.k₀ ((w.map Sum.inr).map eG₀.symm)) [] x.reverse [] [])
      (some (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .loadGX)))
        (fun _ => []) (only G.k₀ ((w.map Sum.inr).map eG₀.symm)) [] x.reverse [] [])) 1 := by b_step
  have h7 := loopRun (f := (branchTM F G eF₀ eF₁ eG₀ eG₁).step)
    (fun (r d : List Bool) => branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .loadGX)))
      (fun _ => []) (only G.k₀ ((d.map Sum.inl ++ w.map Sum.inr).map eG₀.symm)) [] r [] []) 1
    (fun c r d => branchStep _ _ _ _ rfl (by
      funext k
      rcases k with j | j | (_ | _ | _ | _)
      · rfl
      · have hupd := update_branchStacks_G (F := F) (fun _ => []) (only G.k₀ ((d.map Sum.inl ++ w.map Sum.inr).map eG₀.symm))
          [] r [] [] G.k₀ (eG₀.symm (.inl c) :: (only G.k₀ ((d.map Sum.inl ++ w.map Sum.inr).map eG₀.symm)) G.k₀)
        refine (congrFun hupd (.inr (.inl j))).trans ?_
        simp only [branchStacks, only_self, List.map_cons, List.cons_append]
        exact congrFun (update_only G.k₀ _ _) j
      all_goals rfl)) x.reverse []
  simp only [List.map_nil, List.nil_append, List.append_nil, List.reverse_reverse] at h7
  have h8 : EvalsToInTime (branchTM F G eF₀ eF₁ eG₀ eG₁).step
      (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .loadGX)))
        (fun _ => []) (only G.k₀ ((x.map Sum.inl ++ w.map Sum.inr).map eG₀.symm)) [] [] [] [])
      (some (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inl G.main)))
        (fun _ => []) (only G.k₀ ((x.map Sum.inl ++ w.map Sum.inr).map eG₀.symm)) [] [] [] [])) 1 := by b_step
  have h9 := liftRunG (F := F) (G := G) eF₀ eF₁ eG₀ eG₁ hG
  have h9' : EvalsToInTime (branchTM F G eF₀ eF₁ eG₀ eG₁).step
      (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inl G.main)))
        (fun _ => []) (only G.k₀ ((x.map Sum.inl ++ w.map Sum.inr).map eG₀.symm)) [] [] [] [])
      (some (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .doneG)))
        (fun _ => []) (only G.k₁ [eG₁.symm out]) [] [] [] [])) m := by
    have ei : branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inl G.main)))
        (fun _ => []) (only G.k₀ ((x.map Sum.inl ++ w.map Sum.inr).map eG₀.symm)) [] [] [] [] =
        embedGCfg eF₀ eF₁ eG₀ eG₁ (initList G ((x.map Sum.inl ++ w.map Sum.inr).map eG₀.symm)) :=
      congrArg (TM2.Cfg.mk _ _) (congrArg (fun s => branchStacks (fun _ => []) s [] [] [] [])
        (initList_stk G _).symm)
    have eh : branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .doneG)))
        (fun _ => []) (only G.k₁ [eG₁.symm out]) [] [] [] [] =
        embedGCfg eF₀ eF₁ eG₀ eG₁ (haltList G [eG₁.symm out]) :=
      congrArg (TM2.Cfg.mk _ _) (congrArg (fun s => branchStacks (fun _ => []) s [] [] [] [])
        (haltList_stk G _).symm)
    rw [ei, eh]
    exact h9
  have h10 : EvalsToInTime (branchTM F G eF₀ eF₁ eG₀ eG₁).step
      (branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .doneG)))
        (fun _ => []) (only G.k₁ [eG₁.symm out]) [] [] [] [])
      (some (branchCfg eF₀ eF₁ eG₀ eG₁ none (fun _ => []) (fun _ => []) [] [] [] [out])) 1 := by
    have hh : branchStacks (F := F) (fun _ => []) (only G.k₁ [eG₁.symm out]) [] [] [] []
        (.inr (.inl G.k₁) : BranchK F G) = [eG₁.symm out] :=
      only_self G.k₁ _
    have hres : (branchAct F G eF₀ eG₀ .doneG
        (branchRead F G eF₁ eG₁ .doneG (branchStacks (F := F) (fun _ => []) (only G.k₁ [eG₁.symm out]) [] [] [] []
          (.inr (.inl G.k₁) : BranchK F G)).head?)) = ([⟨.inr (.inr .out), out⟩], none) := by
      rw [hh]
      dsimp only [branchRead, List.head?, Option.map]
      rw [eG₁.apply_symm_apply]
      rfl
    have htail : (branchStacks (F := F) (fun _ => []) (only G.k₁ [eG₁.symm out]) [] [] [] []
        (.inr (.inl G.k₁) : BranchK F G)).tail = [] := by
      rw [hh]; rfl
    refine branchStep _ _ _ _ ?_ ?_
    · dsimp only [branchSrc]; rw [hres]
    · dsimp only [branchSrc]
      rw [hres, htail]
      dsimp only [pushAll]
      funext k
      rcases k with j | j | (_ | _ | _ | _)
      · simp [Function.update, branchStacks]; rfl
      · by_cases hjk : j = G.k₁
        · subst hjk; simp [Function.update, branchStacks]; rfl
        · simp [Function.update, branchStacks, only, hjk]; rfl
      all_goals (simp [Function.update, branchStacks]; rfl)
  have hall :=
    EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3) h4) h5) h6) h7) h8) h9') h10
  have hfin := evalsMono hall (n := 2 * x.length + 2 * w.length + 5 + m) (by
    simp only [List.length_reverse]; omega)
  have ha : initList (branchTM F G eF₀ eF₁ eG₀ eG₁) (x.map Sum.inl ++ (true :: w).map Sum.inr) =
      branchCfg eF₀ eF₁ eG₀ eG₁ (some (.inr (.inr .split))) (fun _ => []) (fun _ => [])
        (x.map Sum.inl ++ (Sum.inr true :: w.map Sum.inr)) [] [] [] := by
    refine congrArg (TM2.Cfg.mk _ _) ((initList_stk (branchTM F G eF₀ eF₁ eG₀ eG₁) _).trans ?_)
    funext k; rcases k with j | j | (_ | _ | _ | _) <;> rfl
  have hb : haltList (branchTM F G eF₀ eF₁ eG₀ eG₁) [out] =
      branchCfg eF₀ eF₁ eG₀ eG₁ none (fun _ => []) (fun _ => []) [] [] [] [out] := by
    refine congrArg (TM2.Cfg.mk _ _) ((haltList_stk (branchTM F G eF₀ eF₁ eG₀ eG₁) _).trans ?_)
    funext k; rcases k with j | j | (_ | _ | _ | _) <;> rfl
  rw [← ha, ← hb] at hfin
  exact hfin

end Sim

end BranchMachine

/-- If `R₁` and `R₂` are polynomial-time verifiers, then so is `branchVerifier R₁ R₂`. -/
theorem branchInPolyTime {R₁ R₂ : List Bool × List Bool → Bool}
    (hR₁ : IsPolyTimeVerifier R₁) (hR₂ : IsPolyTimeVerifier R₂) :
    IsPolyTimeVerifier (branchVerifier R₁ R₂) := by
  obtain ⟨F⟩ := hR₁
  obtain ⟨G⟩ := hR₂
  letI : DecidableEq F.tm.K := F.tm.kDecidableEq
  letI : DecidableEq G.tm.K := G.tm.kDecidableEq
  refine ⟨{
    tm := branchTM F.tm G.tm F.inputAlphabet F.outputAlphabet G.inputAlphabet G.outputAlphabet
    inputAlphabet := Equiv.refl (Bool ⊕ Bool)
    outputAlphabet := Equiv.refl Bool
    time := 2 * Polynomial.X + Polynomial.C 5 + F.time + G.time
    outputsFun := fun ⟨x, w⟩ => by
      have hl : ((Computability.encodingProd (Computability.encodingList Bool)
          (Computability.encodingList Bool)).encode (x, w)).length = x.length + w.length := by
        change (x.map Sum.inl ++ w.map Sum.inr).length = _; simp
      cases w with
      | nil =>
        have h := branchOutputsNil (F := F.tm) (G := G.tm)
          F.inputAlphabet F.outputAlphabet G.inputAlphabet G.outputAlphabet x
        refine outputsRefl (evalsMono (m := 2 * x.length + 2) ?_ ?_)
        · change TM2OutputsInTime (branchTM F.tm G.tm F.inputAlphabet F.outputAlphabet G.inputAlphabet G.outputAlphabet)
            (x.map Sum.inl ++ [].map Sum.inr) (some [false]) (2 * x.length + 2)
          convert h using 2
          exact List.append_nil _
        · simp only [hl, List.length_nil, add_zero, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
          omega
      | cons b w' =>
        cases b
        · have hF := F.outputsFun (x, w')
          change TM2OutputsInTime F.tm ((x.map Sum.inl ++ w'.map Sum.inr).map F.inputAlphabet.symm)
            (some [F.outputAlphabet.symm (R₁ (x, w'))]) (F.time.eval (x.map Sum.inl ++ w'.map Sum.inr).length) at hF
          have h := branchOutputsFalse (F := F.tm) (G := G.tm)
            F.inputAlphabet F.outputAlphabet G.inputAlphabet G.outputAlphabet x w' (R₁ (x, w')) hF
          refine outputsRefl (evalsMono h ?_)
          have hm : F.time.eval (x.length + w'.length) ≤ F.time.eval (x.length + (w'.length + 1)) :=
            polynomial_eval_mono F.time (by omega)
          simp only [hl, List.length_append, List.length_map, List.length_cons,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
            Polynomial.eval_ofNat] at hm ⊢
          omega
        · have hG := G.outputsFun (x, w')
          change TM2OutputsInTime G.tm ((x.map Sum.inl ++ w'.map Sum.inr).map G.inputAlphabet.symm)
            (some [G.outputAlphabet.symm (R₂ (x, w'))]) (G.time.eval (x.map Sum.inl ++ w'.map Sum.inr).length) at hG
          have h := branchOutputsTrue (F := F.tm) (G := G.tm)
            F.inputAlphabet F.outputAlphabet G.inputAlphabet G.outputAlphabet x w' (R₂ (x, w')) hG
          refine outputsRefl (evalsMono h ?_)
          have hm : G.time.eval (x.length + w'.length) ≤ G.time.eval (x.length + (w'.length + 1)) :=
            polynomial_eval_mono G.time (by omega)
          simp only [hl, List.length_append, List.length_map, List.length_cons,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
            Polynomial.eval_ofNat] at hm ⊢
          omega
  }⟩

/-- **NP is closed under union.** If `A` and `B` each have a polynomial-time checker with polynomially bounded
certificates, then so does `fun x => A x || B x`. -/
theorem NP_union {A B : DecisionProblem} (hA : A ∈ NP) (hB : B ∈ NP) :
    (fun x => A x || B x) ∈ NP := by
  obtain ⟨pA, RA, hRA, hAiff⟩ := hA
  obtain ⟨pB, RB, hRB, hBiff⟩ := hB
  have hid : IsPolyTimeStringFunction id := ⟨idComputableInPolyTime _⟩
  refine ⟨Polynomial.C 1 + pA + pB, unionChecker pA RA pB RB,
    branchInPolyTime (cutChecker_isPolyTime hid pA hRA) (cutChecker_isPolyTime hid pB hRB),
    fun x => ?_⟩
  simp only [Bool.or_eq_true, hAiff x, hBiff x]
  constructor
  · rintro (⟨w, hw, hRw⟩ | ⟨w, hw, hRw⟩)
    · refine ⟨false :: w, ?_, ?_⟩
      · simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_C]; omega
      · simpa [unionChecker, branchVerifier, cutChecker, List.take_of_length_le hw] using hRw
    · refine ⟨true :: w, ?_, ?_⟩
      · simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_C]; omega
      · simpa [unionChecker, branchVerifier, cutChecker, List.take_of_length_le hw] using hRw
  · rintro ⟨w, -, hRw⟩
    cases w with
    | nil => simp [unionChecker, branchVerifier] at hRw
    | cons b w' =>
      cases b
      · left
        exact ⟨w'.take (pA.eval x.length), List.length_take_le _ _,
          by simpa [unionChecker, branchVerifier, cutChecker] using hRw⟩
      · right
        exact ⟨w'.take (pB.eval x.length), List.length_take_le _ _,
          by simpa [unionChecker, branchVerifier, cutChecker] using hRw⟩

end ComplexityClasses
