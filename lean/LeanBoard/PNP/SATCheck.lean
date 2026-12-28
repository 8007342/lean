import LeanBoard.PNP.ClosureNP
import LeanBoard.PNP.Intersection
import LeanBoard.PNP.SATCode
import LeanBoard.PNP.SATLookup

/-!
# SAT is in NP: the checker

The certificate for a formula is a list of names: the variables that are true. The checker is three machines in a row.
A scan joins two bits to one sign, `lookTM` finds the value of each literal, and a second scan says whether every
clause has a true literal. Every string is some certificate, because it says for each name whether it is in the list.
So a certificate cannot contradict itself.

The checker says something about every string `x`, also when `x` is no formula. That `x` is the code of a formula is a
question of its own. A scan answers it, so it is in P. SAT is the "and" of both.
-/

namespace ComplexityClasses

open Turing

/-! ## Joining two bits to one sign -/

/-- The signs of a string. A single bit that is left over at the end is ignored. -/
def signs : List Bool → List Token
  | a :: b :: x => Token.ofBits a b :: signs x
  | _ => []

/-- One sign of the list in the certificate: `00` and `01` are the bits 0 and 1, and `10` and `11` are the mark that
stands in front of a name. (The checker reads the list from the back, so there the mark comes after the name.) -/
def itemOfBits (a b : Bool) : Option Bool := if a then none else some b

/-- The list in the certificate. -/
def items : List Bool → List (Option Bool)
  | a :: b :: w => itemOfBits a b :: items w
  | _ => []

private def joinEmit : Option (Bool ⊕ Bool) → Bool ⊕ Bool → List (Token ⊕ Option Bool)
  | some (.inl a), .inl b => [.inl (Token.ofBits a b)]
  | some (.inr a), .inr b => [.inr (itemOfBits a b)]
  | _, _ => []

private def joinNext : Option (Bool ⊕ Bool) → Bool ⊕ Bool → Option (Bool ⊕ Bool)
  | some (.inl _), .inl _ => none
  | some (.inr _), .inr _ => none
  | _, c => some c

private abbrev join : Option (Bool ⊕ Bool) → List (Bool ⊕ Bool) → List (Token ⊕ Option Bool) :=
  scan joinEmit joinNext fun _ => []

private theorem join_items (w : List Bool) : join none (w.map .inr) = (items w).map .inr := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b w ih _ => exact congrArg (Sum.inr (itemOfBits a b) :: ·) ih

private theorem join_signs (x w : List Bool) :
    join none (x.map .inl ++ w.map .inr) = (signs x).map .inl ++ (items w).map .inr := by
  induction x using List.twoStepInduction with
  | nil => exact join_items w
  | singleton a =>
      cases w with
      | nil => rfl
      | cons b w => exact join_items (b :: w)
  | cons_cons a b x ih _ => exact congrArg (Sum.inl (Token.ofBits a b) :: ·) ih

theorem joinInPolyTime : Nonempty (TM2ComputableInPolyTime
    (Computability.encodingProd (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
    (fun a : List Token × List (Option Bool) => a.1.map Sum.inl ++ a.2.map Sum.inr)
    (fun a : List Bool × List Bool => (signs a.1, items a.2))) :=
  scanInPolyTime joinEmit joinNext (fun _ => []) none fun a => (join_signs a.1 a.2).symm

/-! ## Every clause has a true literal -/

/-- Read the values from the last to the first. `a` says whether the clauses that are done are all true, and `f`
whether this clause has a true literal. -/
def verdict : Bool → Bool → List (Option Bool) → Bool
  | a, f, [] => a && f
  | a, f, some v :: O => verdict a (f || v) O
  | a, f, none :: O => verdict (a && f) false O

theorem verdictInPolyTime : Nonempty (TM2ComputableInPolyTime (fun O : List (Option Bool) => O)
    Computability.encodingBoolBool.encode (verdict true true)) := by
  let n : Bool × Bool → Option Bool → Bool × Bool := fun q o => match o with
    | some v => (q.1, q.2 || v)
    | none => (q.1 && q.2, false)
  refine scanInPolyTime (fun _ _ => []) n (fun q => [q.1 && q.2]) (true, true) fun O => ?_
  have h : ∀ (O : List (Option Bool)) (a f : Bool),
      [verdict a f O] = scan (fun _ _ => []) n (fun q => [q.1 && q.2]) (a, f) O := fun O => by
    induction O with
    | nil => exact fun _ _ => rfl
    | cons o O ih =>
        intro a f
        cases o
        · exact ih _ _
        · exact ih _ _
  exact h O true true

/-- The checker. It gives an answer for all strings. -/
def satChecker (a : List Bool × List Bool) : Bool := verdict true true (values (items a.2).reverse (signs a.1) [] [])

theorem satChecker_isPolyTime : IsPolyTimeVerifier satChecker := by
  obtain ⟨J⟩ := joinInPolyTime
  obtain ⟨L⟩ := lookInPolyTime
  obtain ⟨V⟩ := verdictInPolyTime
  exact ⟨compInPolyTime (compInPolyTime J L) V⟩

/-! ## What the checker says about a formula -/

/-- The choice of values that the list `L` gives: a variable is true when its name is found. -/
def chosen (L : List (Option Bool)) (x : VarName) : Bool := walk L x.reverse [] true false

theorem values_bits (L : List (Option Bool)) (m : List Bool) (X : List Token) (N : List Bool) (O : List (Option Bool)) :
    values L (m.map .bit ++ X) N O = values L X (m.reverse ++ N) O := by
  induction m generalizing N with
  | nil => rfl
  | cons b m ih =>
      rw [List.reverse_cons, List.append_assoc]
      exact ih (b :: N)

theorem values_literal (L : List (Option Bool)) (l : Literal) (X : List Token) (O : List (Option Bool)) :
    values L (l.tokens ++ X) [] O = values L X [] (some (chosen L l.name == l.positive) :: O) := by
  rw [Literal.tokens, List.append_assoc, values_bits, List.append_nil]
  rfl

theorem verdict_clause (L : List (Option Bool)) (c : Clause) (X : List Token) (O : List (Option Bool)) :
    values L (c.flatMap Literal.tokens ++ X) [] O =
      values L X [] ((c.map fun l => some (chosen L l.name == l.positive)).reverse ++ O) := by
  induction c generalizing O with
  | nil => rfl
  | cons l c ih => rw [List.flatMap_cons, List.append_assoc, values_literal, ih, List.map_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append]

theorem verdict_values (vs : List Bool) (a f : Bool) (O : List (Option Bool)) :
    verdict a f (vs.map some ++ O) = verdict a (f || vs.any id) O := by
  induction vs generalizing f with
  | nil => simp
  | cons v vs ih =>
      change verdict a (f || v) (vs.map some ++ O) = _
      rw [ih, List.any_cons, Bool.or_assoc]
      rfl

/-- What the formula says when the list `L` chooses the values. -/
def formulaValue (L : List (Option Bool)) (φ : CNF) : Bool :=
  φ.all fun c => c.any fun l => chosen L l.name == l.positive

theorem verdict_formula (L : List (Option Bool)) (φ : CNF) : ∀ (O : List (Option Bool)) (b : Bool),
    (∀ a f, verdict a f O = (a && f && b)) →
    ∀ a f, verdict a f (values L φ.tokens [] O) = (a && f && (b && formulaValue L φ)) := by
  induction φ with
  | nil =>
      intro O b h a f
      simpa [CNF.tokens, values, formulaValue] using h a f
  | cons c φ ih =>
      intro O b h a f
      have e : values L (CNF.tokens (c :: φ)) [] O = values L (CNF.tokens φ) []
          (none :: ((c.map fun l => some (chosen L l.name == l.positive)).reverse ++ O)) := by
        rw [CNF.tokens, List.flatMap_cons, Clause.tokens, List.append_assoc, verdict_clause]
        rfl
      rw [e, ih _ (b && c.any fun l => chosen L l.name == l.positive) ?_ a f]
      · simp only [formulaValue, List.all_cons]
        cases a <;> cases f <;> cases b <;> simp
      · intro a f
        have hr : (c.map fun l => some (chosen L l.name == l.positive)).reverse =
            (c.map fun l => chosen L l.name == l.positive).reverse.map some := by simp [Function.comp_def]
        change verdict (a && f) false _ = _
        rw [hr, verdict_values, h]
        simp only [Bool.false_or, List.any_reverse, List.any_map, Function.id_comp]
        cases a <;> cases f <;> cases b <;> simp

theorem signs_bits (t : List Token) : signs (t.flatMap Token.bits) = t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
      rcases a with (_ | _) | _ | _ <;> simp [Token.bits, signs, ih, Token.ofBits]

/-- For the code of a formula the checker says whether the formula is true under the values in the certificate. -/
theorem satChecker_encode (φ : CNF) (w : List Bool) :
    satChecker (φ.encode, w) = formulaValue (items w).reverse φ := by
  rw [satChecker, CNF.encode, signs_bits, verdict_formula _ φ [] true (fun a f => by simp [verdict])]
  simp

theorem formulaValue_iff (L : List (Option Bool)) (φ : CNF) : formulaValue L φ = true ↔ φ.IsTrue (chosen L) := by
  simp [formulaValue, CNF.IsTrue, Literal.IsTrue]

/-! ## The certificate for a formula that can be made true -/

/-- One entry: the walk compares it with the whole name. -/
theorem walk_entry (e : List Bool) (L : List (Option Bool)) : ∀ (n r : List Bool) (ok f : Bool),
    walk (e.map some ++ none :: L) n r ok f = walk L (r.reverse ++ n) [] true (f || (ok && decide (e = n))) := by
  induction e with
  | nil =>
      intro n r ok f
      cases n <;> simp [walk]
  | cons b e ih =>
      intro n r ok f
      cases n with
      | nil =>
          change walk (e.map some ++ none :: L) [] r false f = _
          rw [ih]
          simp
      | cons c n =>
          change walk (e.map some ++ none :: L) n (c :: r) (ok && c == b) f = _
          rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
          congr 2
          by_cases h : b = c
          · subst h
            simp
          · have h' : (c == b) = false := beq_eq_false_iff_ne.mpr fun e => h e.symm
            simp [h, h']

/-- The list of the names, back to front, of the variables in these literals that `v` makes true. -/
def trueNames (v : VarName → Bool) (c : List Literal) : List (Option Bool) :=
  c.flatMap fun l => if v l.name then l.name.reverse.map some ++ [none] else []

theorem walk_trueNames (v : VarName → Bool) (c : List Literal) (n : List Bool) (f : Bool) :
    walk (trueNames v c) n [] true f = (f || c.any fun l => v l.name && decide (l.name.reverse = n)) := by
  induction c generalizing f with
  | nil => simp [trueNames, walk]
  | cons l c ih =>
      rw [trueNames, List.flatMap_cons]
      change walk (_ ++ trueNames v c) n [] true f = _
      cases h : v l.name
      · simpa [h] using ih f
      · simp only [ite_true, List.append_assoc, List.singleton_append]
        rw [walk_entry]
        simp only [List.reverse_nil, List.nil_append]
        rw [ih]
        simp [h, Bool.or_assoc]

/-- The list gives the right value to every variable that it is made for. -/
theorem chosen_trueNames (v : VarName → Bool) (c : List Literal) {l : Literal} (hl : l ∈ c) :
    chosen (trueNames v c) l.name = v l.name := by
  rw [chosen, walk_trueNames, Bool.false_or, Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨m, -, hm⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.reverse_inj] at hm
    exact hm.2 ▸ hm.1
  · exact fun h => ⟨l, hl, by simp [h]⟩

theorem trueNames_length (v : VarName → Bool) (φ : CNF) : (trueNames v φ.flatten).length ≤ φ.tokens.length := by
  have h : ∀ c : Clause, (trueNames v c).length ≤ (c.flatMap Literal.tokens).length := fun c => by
    induction c with
    | nil => exact le_rfl
    | cons l c ih =>
        rw [trueNames, List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append]
        refine Nat.add_le_add ?_ ih
        split_ifs <;> simp [Literal.tokens]
  induction φ with
  | nil => exact le_rfl
  | cons c φ ih =>
      have e : trueNames v (List.flatten (c :: φ)) = trueNames v c ++ trueNames v φ.flatten := by
        simp [trueNames]
      rw [e, CNF.tokens, List.flatMap_cons, List.length_append, List.length_append, Clause.tokens, List.length_append]
      exact Nat.add_le_add ((h c).trans (Nat.le_add_right _ _)) ih

/-- Write a list in bits. -/
def itemBits : Option Bool → List Bool
  | none => [true, false]
  | some b => [false, b]

theorem items_bits (L : List (Option Bool)) : items (L.flatMap itemBits) = L := by
  induction L with
  | nil => rfl
  | cons o L ih => rcases o with _ | b <;> simp [itemBits, items, itemOfBits, ih]

theorem twoBits_length {α : Type} (g : α → List Bool) (hg : ∀ a, (g a).length = 2) (t : List α) :
    (t.flatMap g).length = 2 * t.length := by
  induction t with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons, List.length_append, hg, ih, List.length_cons]; omega

/-- **The checker is right for formulas.** A formula can be made true exactly when the checker accepts some certificate
that is not longer than the code of the formula. -/
theorem satisfiable_iff_certificate (φ : CNF) :
    φ.Satisfiable ↔ ∃ w : List Bool, w.length ≤ φ.encode.length ∧ satChecker (φ.encode, w) = true := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨(trueNames v φ.flatten).reverse.flatMap itemBits, ?_, ?_⟩
    · rw [twoBits_length _ (by rintro (_ | _) <;> rfl), CNF.encode,
        twoBits_length _ (by rintro (_ | _ | _) <;> rfl), List.length_reverse]
      exact Nat.mul_le_mul_left 2 (trueNames_length v φ)
    · rw [satChecker_encode, items_bits, List.reverse_reverse, formulaValue_iff]
      intro c hc
      obtain ⟨l, hl, h⟩ := hv c hc
      exact ⟨l, hl, (chosen_trueNames v _ (List.mem_flatten_of_mem hc hl)).trans h⟩
  · rintro ⟨w, -, h⟩
    rw [satChecker_encode, formulaValue_iff] at h
    exact ⟨_, h⟩

/-! ## Is the string the code of a formula? -/

/-- The state of the scan that recognises codes. -/
structure CodeState where
  /-- the first bit of a sign that is half read -/
  half : Option Bool
  /-- no bit since the last end sign -/
  noBit : Bool
  /-- no literal since the last end of a clause -/
  noLiteral : Bool
  /-- a sign stood where it must not stand -/
  bad : Bool
  deriving DecidableEq, Fintype

private def codeNext (q : CodeState) (b : Bool) : CodeState :=
  match q.half with
  | none => { q with half := some b }
  | some a => match Token.ofBits a b with
    | .bit _ => { q with half := none, noBit := false }
    | .endLiteral => ⟨none, true, false, q.bad || q.noBit⟩
    | .endClause => ⟨none, q.noBit, true, q.bad || !q.noBit⟩

private def codeFin (q : CodeState) : List Bool := [q.half.isNone && q.noBit && q.noLiteral && !q.bad]

private abbrev codeScan : CodeState → List Bool → List Bool := scan (fun _ _ => []) codeNext codeFin

private theorem codeScan_bad (x : List Bool) : ∀ q : CodeState, q.bad = true → codeScan q x = [false] := by
  induction x with
  | nil => intro q hq; simp [codeScan, scan, codeFin, hq]
  | cons b x ih =>
      intro q hq
      refine ih (codeNext q b) ?_
      obtain ⟨h, n, l, d⟩ := q
      obtain rfl : d = true := hq
      rcases h with _ | _ | _ <;> cases b <;> rfl

private theorem codeScan_eq (x : List Bool) : ∀ (n : List Bool) (c : Clause),
    [((readTokens x).bind (readFormula n c)).isSome] = codeScan ⟨none, n.isEmpty, c.isEmpty, false⟩ x := by
  induction x using List.twoStepInduction with
  | nil => intro n c; cases n <;> cases c <;> rfl
  | singleton a => intro n c; cases n <;> cases c <;> rfl
  | cons_cons a b x ih _ =>
      intro n c
      have e : (readTokens (a :: b :: x)).bind (readFormula n c) =
          (readTokens x).bind fun t => readFormula n c (Token.ofBits a b :: t) := by
        rw [readTokens]
        cases readTokens x <;> rfl
      rw [e]
      change _ = codeScan (codeNext (codeNext ⟨none, n.isEmpty, c.isEmpty, false⟩ a) b) x
      rcases a with _ | _
      · have h : (fun t => readFormula n c (Token.ofBits false b :: t)) = readFormula (b :: n) c := by
          funext t; cases n <;> cases c <;> rfl
        rw [h, ih]
        rfl
      · rcases b with _ | _
        · rcases n with _ | ⟨s, n⟩
          · have h : (fun t => readFormula [] c (Token.ofBits true false :: t)) = fun _ => none := by
              funext t; cases c <;> rfl
            rw [h, codeScan_bad _ _ rfl]
            cases readTokens x <;> rfl
          · have h : (fun t => readFormula (s :: n) c (Token.ofBits true false :: t)) =
                readFormula [] (c ++ [⟨n.reverse, s⟩]) := by funext t; cases c <;> rfl
            rw [h, ih]
            cases c <;> rfl
        · rcases n with _ | ⟨s, n⟩
          · have h : (fun t => readFormula [] c (Token.ofBits true true :: t)) =
                fun t => (readFormula [] [] t).map (c :: ·) := by funext t; cases c <;> rfl
            have h' : ((readTokens x).bind fun t => (readFormula [] [] t).map (c :: ·)).isSome =
                ((readTokens x).bind (readFormula [] [])).isSome := by
              cases readTokens x with
              | none => rfl
              | some t => exact Option.isSome_map ..
            rw [h, h', ih]
            rfl
          · have h : (fun t => readFormula (s :: n) c (Token.ofBits true true :: t)) = fun _ => none := by
              funext t; cases c <;> rfl
            rw [h, codeScan_bad _ _ rfl]
            cases readTokens x <;> rfl

/-- **"Is this the code of a formula?" is in P.** -/
theorem isCode_mem_P : (fun x => (CNF.decode x).isSome) ∈ P :=
  scanInPolyTime (fun _ _ => []) codeNext codeFin ⟨none, true, true, false⟩ fun x => codeScan_eq x [] []

/-! ## The result -/

open Classical in
/-- Some certificate, not longer than the string, makes the checker accept. -/
noncomputable def hasCertificate : DecisionProblem := fun x =>
  decide (∃ w : List Bool, w.length ≤ x.length ∧ satChecker (x, w) = true)

theorem hasCertificate_mem_NP : hasCertificate ∈ NP :=
  ⟨Polynomial.X, satChecker, satChecker_isPolyTime, fun x => by simp [hasCertificate]⟩

/-- SAT asks two things: is the string the code of a formula, and is there a certificate? -/
theorem SAT_eq : SAT = fun x => (CNF.decode x).isSome && hasCertificate x := by
  funext x
  cases h : CNF.decode x with
  | none => rw [SAT_of_decode_none h]; rfl
  | some φ =>
      obtain rfl := encode_of_decode h
      rw [Bool.eq_iff_iff, SAT_encode, satisfiable_iff_certificate]
      simp [hasCertificate]

end ComplexityClasses
