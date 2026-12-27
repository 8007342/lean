import LeanBoard.PNP.ClosureNP
import LeanBoard.PNP.Complement
import LeanBoard.PNP.Scan

/-!
# P and NP are closed under intersection, and P under union

**For P.** Let `A` and `B` be in P. If `B` always says yes, there is nothing to do. If not, take a word `x₀` for which
`B` says no. Copy `x`, let the machine for `A` answer on the first copy, and keep the second copy if the answer is yes.
If it is no, put `x₀` in its place. Then ask `B`. The answer is yes exactly if both say yes. The union follows by
turning all answers round.

**For NP.** The certificate holds two certificates in one word: each bit has a mark in front that says whose it is.
Each checker reads only its own part, cut to its own length. To run both checkers, the pair `(x, w)` is written as one
word of bits. Then the theorem for P says that both answers together are found in polynomial time.
-/

namespace ComplexityClasses

open Turing

/-! ## P -/

private def pickEmit : Option Bool → Sym → List Bool
  | some true, .snd b => [b]
  | _, _ => []

private def pickNext : Option Bool → Sym → Option Bool
  | none, .fst a => some a
  | q, _ => q

/-- Read `[a]` and then `x`; write `x` if `a` is yes, and `x₀` if not. -/
private abbrev pick (x₀ : List Bool) : Option Bool → List Sym → List Bool :=
  scan pickEmit pickNext fun q => if q = some false then x₀ else []

private lemma pick_true (x₀ x : List Bool) : pick x₀ (some true) (x.map .snd) = x := by
  induction x with
  | nil => rfl
  | cons b x ih => exact congrArg (b :: ·) ih

private lemma pick_false (x₀ x : List Bool) : pick x₀ (some false) (x.map .snd) = x₀ := by
  induction x with
  | nil => rfl
  | cons b x ih => exact ih

/-- **P is closed under intersection.** -/
theorem P_inter {A B : DecisionProblem} (hA : A ∈ P) (hB : B ∈ P) : (fun x => A x && B x) ∈ P := by
  by_cases hno : ∃ x₀, B x₀ = false
  · obtain ⟨x₀, hx₀⟩ := hno
    obtain ⟨F⟩ := hA
    -- the answer of `A` as a word with one bit
    let F' : TM2ComputableInPolyTime (Computability.encodingList Bool).encode (Computability.encodingList Bool).encode
        (fun x => [A x]) := transportPolyTime F id (fun _ => rfl) fun _ => rfl
    let H : TM2ComputableInPolyTime (Computability.encodingList Bool).encode
        (fun a : Bool × List Bool => Counted.encode ([a.1], a.2, 0)) (fun x => (A x, x)) :=
      transportPolyTime (compInPolyTime copyInPolyTime (firstInPolyTime F')) id (fun _ => rfl) fun _ => rfl
    obtain ⟨S⟩ : Nonempty (TM2ComputableInPolyTime (fun a : Bool × List Bool => Counted.encode ([a.1], a.2, 0))
        (Computability.encodingList Bool).encode fun a => if a.1 then a.2 else x₀) := by
      refine scanInPolyTime pickEmit pickNext (fun q => if q = some false then x₀ else []) none fun a => ?_
      obtain ⟨a, x⟩ := a
      cases a
      · exact (pick_false x₀ x).symm
      · exact (pick_true x₀ x).symm
    refine P_of_reduces_to_P ⟨fun x => if A x then x else x₀, ⟨compInPolyTime H S⟩, fun x => ?_⟩ hB
    cases h : A x <;> simp [h, hx₀]
  · have e : (fun x => A x && B x) = A := funext fun x => by
      cases h : B x
      · exact absurd ⟨x, h⟩ hno
      · simp
    rwa [e]

/-- **P is closed under union.** -/
theorem P_union {A B : DecisionProblem} (hA : A ∈ P) (hB : B ∈ P) : (fun x => A x || B x) ∈ P := by
  have h := complement_mem_P (P_inter (complement_mem_P hA) (complement_mem_P hB))
  have e : (fun x => A x || B x) = fun x => !(!A x && !B x) := funext fun x => by cases A x <;> cases B x <;> rfl
  rwa [e]

/-! ## Two words in one -/

/-- Write each bit with a mark in front: `false` for the first word, `true` for the second. -/
def mix (a : List Bool × List Bool) : List Bool :=
  (a.1.flatMap fun b => [false, b]) ++ a.2.flatMap fun b => [true, b]

lemma mix_length (a : List Bool × List Bool) : (mix a).length = 2 * a.1.length + 2 * a.2.length := by
  simp [mix, List.length_flatMap, mul_comm]

/-- The bits with the mark `t`. -/
def part (t : Bool) : List Bool → List Bool
  | m :: b :: w => if m = t then b :: part t w else part t w
  | _ => []

private lemma part_marked (t m : Bool) (u w : List Bool) :
    part t ((u.flatMap fun b => [m, b]) ++ w) = (if m = t then u else []) ++ part t w := by
  induction u with
  | nil => simp
  | cons b u ih =>
      rw [List.flatMap_cons, List.append_assoc]
      change (if m = t then b :: part t ((u.flatMap fun b => [m, b]) ++ w)
        else part t ((u.flatMap fun b => [m, b]) ++ w)) = _
      rw [ih]
      split_ifs <;> rfl

lemma part_mix (a : List Bool × List Bool) : part false (mix a) = a.1 ∧ part true (mix a) = a.2 := by
  have h : ∀ t, part t (mix a) = (if false = t then a.1 else []) ++ (if true = t then a.2 else []) := fun t => by
    have := part_marked t true a.2 []
    rw [List.append_nil] at this
    rw [mix, part_marked, this]
    simp [part]
  constructor <;> simp [h]

private abbrev pairWord (a : List Bool × List Bool) : List (Bool ⊕ Bool) := a.1.map .inl ++ a.2.map .inr

/-- A checker may read one of the two parts of the certificate only. -/
theorem part_isPolyTime (t : Bool) {R : List Bool × List Bool → Bool} (hR : IsPolyTimeVerifier R) :
    IsPolyTimeVerifier fun a => R (a.1, part t a.2) := by
  obtain ⟨G⟩ := hR
  let e : Option Bool → Bool ⊕ Bool → List (Bool ⊕ Bool) := fun q s => match q, s with
    | _, .inl b => [.inl b]
    | none, .inr _ => []
    | some m, .inr b => if m = t then [.inr b] else []
  let n : Option Bool → Bool ⊕ Bool → Option Bool := fun q s => match q, s with
    | _, .inl _ => none
    | none, .inr m => some m
    | some _, .inr _ => none
  have h2 : ∀ w : List Bool, scan e n (fun _ => []) none (w.map .inr) = (part t w).map .inr := fun w => by
    induction w using List.twoStepInduction with
    | nil => rfl
    | singleton m => rfl
    | cons_cons m b w ih _ =>
        change (if m = t then [Sum.inr b] else []) ++ scan e n (fun _ => []) none (w.map .inr) = _
        rw [ih, part]
        split_ifs <;> rfl
  have h1 : ∀ x w : List Bool, scan e n (fun _ => []) none (pairWord (x, w)) = pairWord (x, part t w) := fun x w => by
    induction x with
    | nil => exact h2 w
    | cons b x ih => exact congrArg (Sum.inl b :: ·) ih
  obtain ⟨S⟩ : Nonempty (TM2ComputableInPolyTime
      (Computability.encodingProd (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
      (Computability.encodingProd (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
      fun a : List Bool × List Bool => (a.1, part t a.2)) :=
    scanInPolyTime e n (fun _ => []) none fun a => (h1 a.1 a.2).symm
  exact ⟨compInPolyTime S G⟩

/-- A problem in P gives a checker: write the pair as one word, and ask. -/
theorem verifier_of_mem_P {L : DecisionProblem} (hL : L ∈ P) : IsPolyTimeVerifier fun a => L (mix a) := by
  obtain ⟨G⟩ := hL
  let e : Unit → Bool ⊕ Bool → List Bool := fun _ s => match s with
    | .inl b => [false, b]
    | .inr b => [true, b]
  have h2 : ∀ w : List Bool, scan e (fun q _ => q) (fun _ => []) () (w.map .inr) = w.flatMap fun b => [true, b] :=
    fun w => by
      induction w with
      | nil => rfl
      | cons b w ih => exact congrArg ([true, b] ++ ·) ih
  have h1 : ∀ x w : List Bool, scan e (fun q _ => q) (fun _ => []) () (pairWord (x, w)) = mix (x, w) := fun x w => by
    induction x with
    | nil => exact h2 w
    | cons b x ih => exact congrArg ([false, b] ++ ·) ih
  obtain ⟨S⟩ : Nonempty (TM2ComputableInPolyTime
      (Computability.encodingProd (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
      (Computability.encodingList Bool).encode mix) :=
    scanInPolyTime e (fun q _ => q) (fun _ => []) () fun a => (h1 a.1 a.2).symm
  exact ⟨compInPolyTime S G⟩

/-- A checker gives a problem in P: take the word apart into a pair, and check. A word that is not of the form `mix a`
is read in some way too; it does not matter in which. -/
theorem exists_mem_P_of_verifier {R : List Bool × List Bool → Bool} (hR : IsPolyTimeVerifier R) :
    ∃ L ∈ P, ∀ a, L (mix a) = R a := by
  obtain ⟨G⟩ := hR
  -- the state: are we in the second word already, and the mark that was read
  let e : Bool × Option Bool → Bool → List (Bool ⊕ Bool) := fun q b => match q with
    | (_, none) => []
    | (_, some true) => [.inr b]
    | (false, some false) => [.inl b]
    | (true, some false) => []
  let n : Bool × Option Bool → Bool → Bool × Option Bool := fun q b => match q with
    | (s, none) => (s, some b)
    | (s, some m) => (s || m, none)
  let g := scan e n fun _ => []
  have second : ∀ (d : List Bool) (o : Option Bool), ∃ w : List Bool, g (true, o) d = w.map .inr := fun d => by
    induction d with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons b d ih =>
        rintro (_ | _ | _)
        · exact ih (some b)
        · exact ih none
        · obtain ⟨w, hw⟩ := ih none
          exact ⟨b :: w, congrArg (Sum.inr b :: ·) hw⟩
  have first : ∀ (d : List Bool) (o : Option Bool), ∃ a, g (false, o) d = pairWord a := fun d => by
    induction d with
    | nil => exact fun _ => ⟨([], []), rfl⟩
    | cons b d ih =>
        rintro (_ | _ | _)
        · exact ih (some b)
        · obtain ⟨a, ha⟩ := ih none
          exact ⟨(b :: a.1, a.2), congrArg (Sum.inl b :: ·) ha⟩
        · obtain ⟨w, hw⟩ := second d none
          exact ⟨([], b :: w), congrArg (Sum.inr b :: ·) hw⟩
  choose f hf using fun d => first d none
  obtain ⟨S⟩ : Nonempty (TM2ComputableInPolyTime (Computability.encodingList Bool).encode
      (Computability.encodingProd (Computability.encodingList Bool) (Computability.encodingList Bool)).encode f) :=
    scanInPolyTime e n (fun _ => []) (false, none) fun d => (hf d).symm
  refine ⟨fun d => R (f d), ⟨compInPolyTime S G⟩, fun a => ?_⟩
  -- on `mix a` the scan gives back `a`
  have h2 : ∀ (s : Bool) (w : List Bool), g (s, none) (w.flatMap fun b => [true, b]) = w.map .inr := fun s w => by
    induction w generalizing s with
    | nil => rfl
    | cons b w ih =>
        have := ih true
        cases s <;> exact congrArg (Sum.inr b :: ·) this
  have h1 : ∀ x w : List Bool, g (false, none) (mix (x, w)) = pairWord (x, w) := fun x w => by
    induction x with
    | nil => exact h2 false w
    | cons b x ih => exact congrArg (Sum.inl b :: ·) ih
  have h3 : pairWord (f (mix a)) = pairWord a := (hf _).symm.trans (h1 a.1 a.2)
  have h4 : f (mix a) = a :=
    (Computability.encodingProd (Computability.encodingList Bool) (Computability.encodingList Bool)).encode_injective h3
  exact congrArg R h4

/-- **Two checkers together** are a checker: it says yes if both say yes. -/
theorem verifier_and {R₁ R₂ : List Bool × List Bool → Bool} (h₁ : IsPolyTimeVerifier R₁) (h₂ : IsPolyTimeVerifier R₂) :
    IsPolyTimeVerifier fun a => R₁ a && R₂ a := by
  obtain ⟨L₁, hL₁, e₁⟩ := exists_mem_P_of_verifier h₁
  obtain ⟨L₂, hL₂, e₂⟩ := exists_mem_P_of_verifier h₂
  have h := verifier_of_mem_P (P_inter hL₁ hL₂)
  simpa only [e₁, e₂] using h

/-- **NP is closed under intersection.** The certificate holds a certificate for `A` and one for `B`. -/
theorem NP_inter {A B : DecisionProblem} (hA : A ∈ NP) (hB : B ∈ NP) : (fun x => A x && B x) ∈ NP := by
  obtain ⟨pA, RA, hRA, hAiff⟩ := hA
  obtain ⟨pB, RB, hRB, hBiff⟩ := hB
  have hid : IsPolyTimeStringFunction id := ⟨idComputableInPolyTime _⟩
  refine ⟨2 * pA + 2 * pB,
    fun a => cutChecker id pA RA (a.1, part false a.2) && cutChecker id pB RB (a.1, part true a.2),
    verifier_and (part_isPolyTime false (cutChecker_isPolyTime hid pA hRA))
      (part_isPolyTime true (cutChecker_isPolyTime hid pB hRB)), fun x => ?_⟩
  simp only [Bool.and_eq_true, hAiff x, hBiff x]
  constructor
  · rintro ⟨⟨u, hu, hRu⟩, w, hw, hRw⟩
    refine ⟨mix (u, w), ?_, ?_⟩
    · simp only [mix_length, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
      omega
    · rw [(part_mix (u, w)).1, (part_mix (u, w)).2]
      simpa [cutChecker, List.take_of_length_le hu, List.take_of_length_le hw] using ⟨hRu, hRw⟩
  · rintro ⟨w, -, h₁, h₂⟩
    exact ⟨⟨_, List.length_take_le _ _, h₁⟩, _, List.length_take_le _ _, h₂⟩

end ComplexityClasses
