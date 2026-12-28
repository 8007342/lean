import LeanBoard.Defs.SAT

/-!
# Reading the code of a formula

`CNF.decode` turns a string of bits back into a formula, or says that it is no code. `decode_encode` and
`encode_of_decode` say that it does so exactly for the codes. So two formulas never have the same code.
-/

namespace ComplexityClasses

/-- Two bits are one sign. -/
def Token.ofBits : Bool → Bool → Token
  | false, b => .bit b
  | true, false => .endLiteral
  | true, true => .endClause

/-- Read the signs. A single bit that is left over at the end is no sign. -/
def readTokens : List Bool → Option (List Token)
  | [] => some []
  | [_] => none
  | a :: b :: x => (readTokens x).map (Token.ofBits a b :: ·)

/-- Read a formula. `n` are the bits since the last end sign, the last one in front; `c` are the literals of this
clause. -/
def readFormula : List Bool → Clause → List Token → Option CNF
  | [], [], [] => some []
  | _, _, [] => none
  | n, c, .bit b :: t => readFormula (b :: n) c t
  | [], _, .endLiteral :: _ => none
  | s :: n, c, .endLiteral :: t => readFormula [] (c ++ [⟨n.reverse, s⟩]) t
  | [], c, .endClause :: t => (readFormula [] [] t).map (c :: ·)
  | _ :: _, _, .endClause :: _ => none

/-- The formula with this code, if there is one. -/
def CNF.decode (x : List Bool) : Option CNF := (readTokens x).bind (readFormula [] [])

theorem readTokens_bits (t : List Token) : readTokens (t.flatMap Token.bits) = some t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
      rcases a with (_ | _) | _ | _ <;>
        simp [Token.bits, readTokens, ih, Token.ofBits]

theorem bits_of_readTokens : ∀ {x : List Bool} {t : List Token}, readTokens x = some t → t.flatMap Token.bits = x
  | [], t, h => by
      obtain rfl : [] = t := Option.some.inj h
      rfl
  | [_], t, h => by simp [readTokens] at h
  | a :: b :: x, t, h => by
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [List.flatMap_cons, bits_of_readTokens hu]
      cases a <;> cases b <;> rfl

theorem readFormula_bits (m n : List Bool) (c : Clause) (t : List Token) :
    readFormula n c (m.map .bit ++ t) = readFormula (m.reverse ++ n) c t := by
  induction m generalizing n with
  | nil => rfl
  | cons b m ih =>
      rw [List.reverse_cons, List.append_assoc]
      exact (by cases n <;> cases c <;> rfl :
        readFormula n c (.bit b :: (m.map .bit ++ t)) = readFormula (b :: n) c (m.map .bit ++ t)).trans (ih _)

theorem readFormula_literals (d c : Clause) (t : List Token) :
    readFormula [] c (d.flatMap Literal.tokens ++ t) = readFormula [] (c ++ d) t := by
  induction d generalizing c with
  | nil => simp
  | cons l d ih =>
      rw [List.flatMap_cons, Literal.tokens, List.append_assoc, List.append_assoc, readFormula_bits, List.append_nil]
      have e : readFormula l.name.reverse c
          ([.bit l.positive, .endLiteral] ++ (d.flatMap Literal.tokens ++ t)) =
          readFormula [] (c ++ [⟨l.name.reverse.reverse, l.positive⟩]) (d.flatMap Literal.tokens ++ t) := by
        cases l.name.reverse <;> cases c <;> rfl
      rw [e, ih, List.reverse_reverse, List.append_assoc]
      rfl

theorem readFormula_tokens (φ : CNF) : readFormula [] [] φ.tokens = some φ := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
      rw [CNF.tokens, List.flatMap_cons, Clause.tokens, List.append_assoc, readFormula_literals, List.nil_append]
      have e : readFormula [] c ([.endClause] ++ φ.flatMap Clause.tokens) =
          (readFormula [] [] (CNF.tokens φ)).map (c :: ·) := by cases c <;> rfl
      rw [e, ih]
      rfl

/-- **The round trip.** Reading the code of a formula gives the formula back. -/
theorem decode_encode (φ : CNF) : CNF.decode φ.encode = some φ := by
  rw [CNF.decode, CNF.encode, readTokens_bits]
  exact readFormula_tokens φ

/-- Two formulas with the same code are the same. -/
theorem encode_injective : Function.Injective CNF.encode := fun φ ψ h =>
  Option.some.inj ((decode_encode φ).symm.trans ((congrArg CNF.decode h).trans (decode_encode ψ)))

theorem tokens_of_readFormula (t : List Token) : ∀ (n : List Bool) (c : Clause) (φ : CNF),
    readFormula n c t = some φ → c.flatMap Literal.tokens ++ (n.reverse.map .bit ++ t) = φ.tokens := by
  induction t with
  | nil =>
      intro n c φ h
      cases n <;> cases c <;> simp only [readFormula, reduceCtorEq, Option.some.injEq] at h
      subst h
      rfl
  | cons a t ih =>
      intro n c φ h
      rcases a with b | _ | _
      · have h' : readFormula (b :: n) c t = some φ := by cases n <;> cases c <;> exact h
        rw [← ih _ _ _ h']
        simp
      · rcases n with _ | ⟨s, n⟩
        · cases c <;> simp [readFormula] at h
        · have h' : readFormula [] (c ++ [⟨n.reverse, s⟩]) t = some φ := by cases c <;> exact h
          rw [← ih _ _ _ h']
          simp [Literal.tokens]
      · rcases n with _ | ⟨s, n⟩
        · have h' : (readFormula [] [] t).map (c :: ·) = some φ := by cases c <;> exact h
          obtain ⟨ψ, hψ, rfl⟩ := Option.map_eq_some_iff.mp h'
          have := ih _ _ _ hψ
          simp only [List.flatMap_nil, List.reverse_nil, List.map_nil, List.nil_append] at this
          simp [CNF.tokens, Clause.tokens, this]
        · cases c <;> simp [readFormula] at h

/-- What can be read is a code: the code of the formula that was read. -/
theorem encode_of_decode {x : List Bool} {φ : CNF} (h : CNF.decode x = some φ) : φ.encode = x := by
  obtain ⟨t, ht, hφ⟩ := Option.bind_eq_some_iff.mp h
  have := tokens_of_readFormula t [] [] φ hφ
  simp only [List.flatMap_nil, List.reverse_nil, List.map_nil, List.nil_append] at this
  rw [CNF.encode, ← this, bits_of_readTokens ht]

theorem SAT_iff (x : List Bool) : SAT x = true ↔ ∃ φ : CNF, φ.encode = x ∧ φ.Satisfiable := by simp [SAT]

/-- For the code of a formula, SAT asks what it should ask. -/
theorem SAT_encode (φ : CNF) : SAT φ.encode = true ↔ φ.Satisfiable := by
  rw [SAT_iff]
  exact ⟨fun ⟨_, h, hs⟩ => encode_injective h ▸ hs, fun h => ⟨φ, rfl, h⟩⟩

/-- A string that is no code is not in SAT. -/
theorem SAT_of_decode_none {x : List Bool} (h : CNF.decode x = none) : SAT x = false := by
  rw [Bool.eq_false_iff, ne_eq, SAT_iff]
  rintro ⟨φ, rfl, -⟩
  simp [decode_encode] at h

/-- The length of the code: two bits for each bit of a name, four more for each literal, two more for each clause. -/
theorem encode_length (φ : CNF) :
    φ.encode.length = (φ.map fun c => (c.map fun l => 2 * l.name.length + 4).sum + 2).sum := by
  have h2 : ∀ t : List Token, (t.flatMap Token.bits).length = 2 * t.length := fun t => by
    induction t with
    | nil => rfl
    | cons a t ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
        rcases a with _ | _ | _ <;> simp only [Token.bits, List.length_cons, List.length_nil] <;> omega
  have h1 : ∀ c : Clause, 2 * (c.flatMap Literal.tokens).length = (c.map fun l => 2 * l.name.length + 4).sum :=
    fun c => by
      induction c with
      | nil => rfl
      | cons l c ih =>
          rw [List.flatMap_cons, List.length_append, Nat.mul_add, ih, List.map_cons, List.sum_cons, Literal.tokens]
          simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
          omega
  rw [CNF.encode, h2]
  induction φ with
  | nil => rfl
  | cons c φ ih =>
      rw [List.map_cons, List.sum_cons, ← ih, ← h1, CNF.tokens, List.flatMap_cons, Clause.tokens]
      simp only [List.length_append, List.length_cons, List.length_nil, CNF.tokens]
      omega

end ComplexityClasses
