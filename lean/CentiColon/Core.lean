/-
# CentiCOLON: a model of the bounded ranking over residual spec obligations

Core Lean only (no Mathlib). Compile with
`cd lean && lake env lean CentiColon/Core.lean`.
Source: `research/lean/centicolon-model.md` (branch `work/4034-ccln`), parts A to C, and the
fixed-point section of the level-5 methodology document (product lattice, Theorem 3, the
conditional cycle bound). Labels D1-D10, A1-A11, B1-B8 and C1-C12 are that document's.

A theorem here is about a finite list of named obligations and the numbers computed from it.
Nothing here shows that any obligation is the right one, that a check tests what its sentence
says, or that a producer of a verdict ran and told the truth. Those enter only as named
hypotheses (`Sound`, `Honest`, section 8), and every theorem that needs one says so in its
statement. An `example` whose comment says "fails" is a compiled counterexample to a naive
claim. "By construction" marks a theorem that holds because of how a definition was written;
it says nothing about the repository's code beyond the definition.

Nothing was run against the Tillandsias repository. The bound of its refiner (64) is modelled
as a parameter `n` (section 5); no claim here is about its binary.

Contents
 1. Status, verdicts, and what a run settles
 2. The state, its invariants, and the three numbers (earned, denominator, residual)
 3. Order, comparability, and monotonicity inside a regime
 4. The seven rungs and the bar; the product of chains and its height
 5. The refinement step, fixed points, and the bound; Theorem 3; the cycle bound
 6. Scope: tombstones, added obligations, unknown-event intake
 7. The evidence log: latest record, digests, revocable closure
 8. Worlds, sound checks and honest producers (the hypotheses, named)
 9. Findings: green is not true; criteria with no teeth; controls (B1-B3)
10. Findings: ledgers, rank folds, headlines, stale conclusions (B4)
11. Findings: empty populations, truncation, four verdicts, sawtooth, false instances (B5-B8)
12. Shortcomings: the same score in different worlds; split and merge; the clamp (C1-C12)
13. The choices left open (A1 to A11)
14. A small replay: one spec of five obligations (synthetic, see operator question 6)
-/

namespace CentiColon

/-! ## 1. Status, verdicts, and what a run settles -/

/-- What the ledger shows for one obligation. `pending` is the document's `open`
(`open` is a Lean keyword). Four values: B8 is the place `pending` and `refuted` must not merge. -/
inductive Status where
  | pending | closed | couldNotRun | refuted
  deriving DecidableEq, Repr

/-- What one run of a check says. -/
inductive Verdict where
  | ok | violation | couldNotRun | skip
  deriving DecidableEq, Repr

/-- D2. Only `ok` closes; a check that did not run (`none`) settles nothing.
A7: `skip` stays `pending` (and in the denominator); the other reading is in section 13. -/
def settle : Option Verdict → Status
  | some .ok => .closed
  | some .violation => .refuted
  | some .couldNotRun => .couldNotRun
  | some .skip => .pending
  | none => .pending

theorem settle_closed_iff (v : Option Verdict) : settle v = .closed ↔ v = some .ok := by
  rcases v with _ | v
  · decide
  · cases v <;> decide

/-- B1/B2: an unrun check is neither evidence of closure nor of refutation. -/
theorem settle_none : settle none = .pending ∧ settle none ≠ .closed ∧ settle none ≠ .refuted := by
  decide

/-! ## 2. The state, its invariants, and the three numbers -/

/-- D1. One obligation: an abstract id (A2), a weight in cc (S3 is weight 1), a status. -/
structure Ob where
  id : Nat
  weight : Nat
  status : Status
  deriving DecidableEq, Repr

/-- D1. One spec. -/
abbrev State := List Ob

/-- D3. Sum of weights of closed obligations. -/
def earned : State → Nat
  | [] => 0
  | o :: s => (if o.status = .closed then o.weight else 0) + earned s

/-- D3. Sum of all weights. -/
def denom : State → Nat
  | [] => 0
  | o :: s => o.weight + denom s

/-- D3. What is still owed. -/
def residual (s : State) : Nat := denom s - earned s

/-- D3, S3: the number of obligations not closed. -/
def R : State → Nat
  | [] => 0
  | o :: s => (if o.status = .closed then 0 else 1) + R s

/-- Number of closed obligations. -/
def closedN : State → Nat
  | [] => 0
  | o :: s => (if o.status = .closed then 1 else 0) + closedN s

def distinct : List Nat → Bool
  | [] => true
  | a :: l => !(l.contains a) && distinct l

/-- D1. The repo's refusals `DuplicateId` and `ZeroWeight`, as an invariant. (`NoChecks`, the
empty state, is B5.) -/
def WF (s : State) : Prop := distinct (s.map Ob.id) = true ∧ ∀ o ∈ s, 0 < o.weight

instance (s : State) : Decidable (WF s) := inferInstanceAs (Decidable (_ ∧ _))

/-- The repo's `earned_cc_is_bounded_between_zero_and_total_cc`. -/
theorem earned_le_denom (s : State) : earned s ≤ denom s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons o s ih => simp only [earned, denom]; split <;> omega

/-- The repo's `residual_cc_equals_total_cc_minus_earned_cc`. -/
theorem residual_add_earned (s : State) : residual s + earned s = denom s := by
  have := earned_le_denom s; unfold residual; omega

theorem earned_eq_denom_iff (s : State) (hw : ∀ o ∈ s, 0 < o.weight) :
    earned s = denom s ↔ ∀ o ∈ s, o.status = .closed := by
  induction s with
  | nil => simp [earned, denom]
  | cons o s ih =>
    have ho : 0 < o.weight := hw o (by simp)
    have ih := ih (fun o' h => hw o' (by simp [h]))
    have hle := earned_le_denom s
    rw [List.forall_mem_cons]
    simp only [earned, denom]
    by_cases hc : o.status = .closed
    · rw [ite_eq_left hc]
      constructor
      · intro h; exact ⟨hc, ih.mp (by omega)⟩
      · intro h; have := ih.mpr h.2; omega
    · rw [ite_eq_right hc]
      constructor
      · intro h; omega
      · intro h; exact absurd h.1 hc

/-- `fullyClosed_iff`. Needs positive weights (the `ZeroWeight` refusal); see the next example. -/
theorem fullyClosed_iff (s : State) (hw : ∀ o ∈ s, 0 < o.weight) :
    residual s = 0 ↔ ∀ o ∈ s, o.status = .closed := by
  rw [← earned_eq_denom_iff s hw]
  have := earned_le_denom s; unfold residual; omega

-- fails without positive weights: a zero-weight open obligation is invisible to the residual.
example : residual [⟨1, 0, .pending⟩] = 0 ∧
    ¬ (∀ o ∈ ([⟨1, 0, .pending⟩] : State), o.status = .closed) := by decide

/-- S3 as the unit-weight case of S2 (A1). -/
def unit (s : State) : State := s.map (fun o => { o with weight := 1 })

theorem earned_add_R_unit (s : State) : earned (unit s) + R s = denom (unit s) := by
  induction s with
  | nil => rfl
  | cons o s ih =>
    simp only [unit, List.map_cons, earned, denom, R] at *
    by_cases hc : o.status = .closed
    · rw [ite_eq_left hc, ite_eq_left hc]; omega
    · rw [ite_eq_right hc, ite_eq_right hc]; omega

theorem R_eq_residual_unit (s : State) : R s = residual (unit s) := by
  have := earned_add_R_unit s; unfold residual; omega

/-! ## 3. Order, comparability, and monotonicity inside a regime -/

/-- D8. Same ids and weights, position by position (the lists are taken as aligned). -/
def Comparable : State → State → Prop
  | [], [] => True
  | o :: s, o' :: s' => o.id = o'.id ∧ o.weight = o'.weight ∧ Comparable s s'
  | _, _ => False

instance decComparable : (s s' : State) → Decidable (Comparable s s')
  | [], [] => isTrue trivial
  | [], _ :: _ => isFalse (fun h => h)
  | _ :: _, [] => isFalse (fun h => h)
  | _ :: s, _ :: s' =>
    have := decComparable s s'
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- D4. `s ≤ s'`: comparable, and every obligation closed in `s` is closed in `s'`. -/
def Le : State → State → Prop
  | [], [] => True
  | o :: s, o' :: s' => o.id = o'.id ∧ o.weight = o'.weight ∧
      (o.status = .closed → o'.status = .closed) ∧ Le s s'
  | _, _ => False

instance decLe : (s s' : State) → Decidable (Le s s')
  | [], [] => isTrue trivial
  | [], _ :: _ => isFalse (fun h => h)
  | _ :: _, [] => isFalse (fun h => h)
  | _ :: s, _ :: s' =>
    have := decLe s s'
    inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem Le.refl : ∀ s : State, Le s s
  | [] => trivial
  | _ :: s => ⟨rfl, rfl, id, Le.refl s⟩

theorem Le.trans {s t u : State} (h : Le s t) (k : Le t u) : Le s u := by
  induction s generalizing t u with
  | nil => cases t <;> cases u <;> simp_all [Le]
  | cons o s ih =>
    cases t with
    | nil => exact absurd h id
    | cons p t =>
      cases u with
      | nil => exact absurd k id
      | cons q u =>
        obtain ⟨h1, h2, h3, h4⟩ := h
        obtain ⟨k1, k2, k3, k4⟩ := k
        exact ⟨h1.trans k1, h2.trans k2, fun c => k3 (h3 c), ih h4 k4⟩

theorem Comparable.of_le {s s' : State} (h : Le s s') : Comparable s s' := by
  induction s generalizing s' with
  | nil => cases s' <;> simp_all [Le, Comparable]
  | cons o s ih =>
    cases s' with
    | nil => exact absurd h id
    | cons o' s' => exact ⟨h.1, h.2.1, ih h.2.2.2⟩

theorem Comparable.length_eq {s s' : State} (h : Comparable s s') : s.length = s'.length := by
  induction s generalizing s' with
  | nil => cases s' <;> simp_all [Comparable]
  | cons o s ih =>
    cases s' with
    | nil => exact absurd h id
    | cons o' s' => simp [ih h.2.2]

theorem Comparable.denom_eq {s s' : State} (h : Comparable s s') : denom s = denom s' := by
  induction s generalizing s' with
  | nil => cases s' <;> simp_all [Comparable]
  | cons o s ih =>
    cases s' with
    | nil => exact absurd h id
    | cons o' s' => simp only [denom]; rw [h.2.1, ih h.2.2]

/-- `earned_mono`. Holds by construction of D4 (`Le` asks for exactly what `earned` reads). -/
theorem earned_mono {s s' : State} (h : Le s s') : earned s ≤ earned s' := by
  induction s generalizing s' with
  | nil => exact Nat.zero_le _
  | cons o s ih =>
    cases s' with
    | nil => exact absurd h id
    | cons o' s' =>
      obtain ⟨_, h2, h3, h4⟩ := h
      have := ih h4
      simp only [earned]
      by_cases c : o.status = .closed
      · rw [ite_eq_left c, ite_eq_left (h3 c), h2]; omega
      · rw [ite_eq_right c]; split <;> omega

theorem residual_anti {s s' : State} (h : Le s s') : residual s' ≤ residual s := by
  have := earned_mono h
  have := (Comparable.of_le h).denom_eq
  unfold residual; omega

theorem closedN_mono {s s' : State} (h : Le s s') : closedN s ≤ closedN s' := by
  induction s generalizing s' with
  | nil => exact Nat.zero_le _
  | cons o s ih =>
    cases s' with
    | nil => exact absurd h id
    | cons o' s' =>
      obtain ⟨_, _, h3, h4⟩ := h
      have := ih h4
      simp only [closedN]
      by_cases c : o.status = .closed
      · rw [ite_eq_left c, ite_eq_left (h3 c)]; omega
      · rw [ite_eq_right c]; split <;> omega

theorem closedN_le_length (s : State) : closedN s ≤ s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons o s ih => simp only [closedN, List.length_cons]; split <;> omega

-- D4 is partial: two states that each close a different obligation are incomparable.
example : ¬ Le [⟨1, 1, .closed⟩, ⟨2, 1, .pending⟩] [⟨1, 1, .pending⟩, ⟨2, 1, .closed⟩] ∧
    ¬ Le [⟨1, 1, .pending⟩, ⟨2, 1, .closed⟩] [⟨1, 1, .closed⟩, ⟨2, 1, .pending⟩] := by decide

-- fails: D4 says "a partial order", but with four statuses it is only a preorder:
-- `pending` and `refuted` are below each other and not equal (antisymmetry fails).
example : Le [⟨1, 1, .pending⟩] [⟨1, 1, .refuted⟩] ∧ Le [⟨1, 1, .refuted⟩] [⟨1, 1, .pending⟩] ∧
    ([⟨1, 1, .pending⟩] : State) ≠ [⟨1, 1, .refuted⟩] := by decide

-- fails (PhD document): non-increase of the residual does not preserve each credit;
-- one gain hides another loss.
example : residual [⟨1, 1, .pending⟩, ⟨2, 1, .closed⟩] ≤ residual [⟨1, 1, .closed⟩, ⟨2, 1, .pending⟩] ∧
    ¬ Le [⟨1, 1, .closed⟩, ⟨2, 1, .pending⟩] [⟨1, 1, .pending⟩, ⟨2, 1, .closed⟩] := by decide

/-- `deterministic`: the score is a function of the state. True by typing; the repo's test
of the same name is about its inputs being equal, which is outside the model. -/
theorem deterministic {s s' : State} (h : s = s') :
    (earned s, denom s, residual s) = (earned s', denom s', residual s') := by
  subst h; rfl

/-! ## 4. The seven rungs and the bar -/

/-- D5. The repo's chain (A3: whether evidence is a chain at all is open; see section 13). -/
inductive Rung where
  | absent | declared | traced | positivelyTested
  | negativelyTested | runtimeObserved | evidenceBundled
  deriving DecidableEq, Repr

def Rung.rank : Rung → Nat
  | absent => 0 | declared => 1 | traced => 2 | positivelyTested => 3
  | negativelyTested => 4 | runtimeObserved => 5 | evidenceBundled => 6

/-- D5. Id, weight, bar (`Weights.earned_at`), current rung. -/
structure ROb where
  id : Nat
  weight : Nat
  bar : Rung
  rung : Rung
  deriving DecidableEq, Repr

/-- S2: closed when at or above the bar; "a state ABOVE the bar still earns". -/
def ROb.toOb (r : ROb) : Ob :=
  ⟨r.id, r.weight, if r.bar.rank ≤ r.rung.rank then .closed else .pending⟩

def lower (rs : List ROb) : State := rs.map ROb.toOb

theorem ROb.toOb_closed_iff (r : ROb) : r.toOb.status = .closed ↔ r.bar.rank ≤ r.rung.rank := by
  by_cases h : r.bar.rank ≤ r.rung.rank <;> simp [ROb.toOb, h]

/-- The rung order: same id, weight and bar, rung not lower. -/
def RLe : List ROb → List ROb → Prop
  | [], [] => True
  | r :: rs, r' :: rs' => r.id = r'.id ∧ r.weight = r'.weight ∧ r.bar = r'.bar ∧
      r.rung.rank ≤ r'.rung.rank ∧ RLe rs rs'
  | _, _ => False

/-- The first layer lifts through the bar: raising rungs is a `Le` step of the statuses. -/
theorem lower_mono {rs rs' : List ROb} (h : RLe rs rs') : Le (lower rs) (lower rs') := by
  induction rs generalizing rs' with
  | nil => cases rs' <;> simp_all [RLe, Le, lower]
  | cons r rs ih =>
    cases rs' with
    | nil => exact absurd h id
    | cons r' rs' =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      refine ⟨h1, h2, ?_, ih h5⟩
      intro c
      rw [ROb.toOb_closed_iff] at c ⊢
      rw [← h3]; omega

theorem earned_lower_mono {rs rs' : List ROb} (h : RLe rs rs') :
    earned (lower rs) ≤ earned (lower rs') := earned_mono (lower_mono h)

/-- C6. `score_checks` writes only `Absent` or `PositivelyTested` (Derived from reading). -/
def scoreChecks (pass : Bool) : Rung := if pass then .positivelyTested else .absent

/-- C6, by construction: four of the seven rungs are unreachable through S2. -/
theorem scoreChecks_two_rungs (b : Bool) :
    scoreChecks b = .absent ∨ scoreChecks b = .positivelyTested := by
  cases b <;> simp [scoreChecks]

-- C6: two rung states, different in every rung, the same score: the bar turns seven rungs
-- into one bit.
example : earned (lower [⟨1, 100, .positivelyTested, .positivelyTested⟩, ⟨2, 100, .positivelyTested, .traced⟩]) =
    earned (lower [⟨1, 100, .positivelyTested, .evidenceBundled⟩, ⟨2, 100, .positivelyTested, .absent⟩]) := by
  decide

/-! ### The product of chains and its height (PhD document, Proposition 1)

A chain of seven is modelled as the numbers 0 to 6 (`Rung.rank` is a bijection onto them);
a spec of `n` obligations is a list of `n` of them, ordered componentwise. Height counts strict
steps. The height is exactly `6 * n`: no strict chain is longer (`chain_height_le`), and one
of that length exists (`lvl_chain`). -/

def PLe : List Nat → List Nat → Prop
  | [], [] => True
  | a :: x, b :: y => a ≤ b ∧ PLe x y
  | _, _ => False

def total : List Nat → Nat
  | [] => 0
  | a :: x => a + total x

def Bounded (n : Nat) (x : List Nat) : Prop := x.length = n ∧ ∀ a ∈ x, a ≤ 6

theorem PLe.refl : ∀ x : List Nat, PLe x x
  | [] => trivial
  | _ :: x => ⟨Nat.le_refl _, PLe.refl x⟩

theorem PLe.trans {x y z : List Nat} (h : PLe x y) (k : PLe y z) : PLe x z := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp_all [PLe]
  | cons a x ih =>
    cases y with
    | nil => exact absurd h id
    | cons b y =>
      cases z with
      | nil => exact absurd k id
      | cons c z => exact ⟨Nat.le_trans h.1 k.1, ih h.2 k.2⟩

theorem total_mono {x y : List Nat} (h : PLe x y) : total x ≤ total y := by
  induction x generalizing y with
  | nil => exact Nat.zero_le _
  | cons a x ih =>
    cases y with
    | nil => exact absurd h id
    | cons b y => have := ih h.2; have := h.1; simp only [total]; omega

theorem eq_of_PLe_total {x y : List Nat} (h : PLe x y) (he : total x = total y) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [PLe]
  | cons a x ih =>
    cases y with
    | nil => exact absurd h id
    | cons b y =>
      have h1 := h.1
      have h2 := total_mono h.2
      simp only [total] at he
      have hab : a = b := by omega
      rw [hab, ih h.2 (by omega)]

/-- A strict step of the product raises `total` by at least one. -/
theorem total_strict {x y : List Nat} (h : PLe x y) (hne : x ≠ y) : total x < total y := by
  have := total_mono h
  have : total x ≠ total y := fun he => hne (eq_of_PLe_total h he)
  omega

theorem total_le {x : List Nat} (h : ∀ a ∈ x, a ≤ 6) : total x ≤ 6 * x.length := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons a x ih =>
    have ha := h a (by simp)
    have := ih (fun b hb => h b (by simp [hb]))
    simp only [total, List.length_cons]; omega

/-- Upper half of Proposition 1: a strict chain of `k` steps in the product of `n` chains of
seven has `k ≤ 6 * n`. -/
theorem chain_height_le (n k : Nat) (f : Nat → List Nat) (hb : ∀ i, Bounded n (f i))
    (hs : ∀ i, i < k → PLe (f i) (f (i + 1)) ∧ f i ≠ f (i + 1)) : k ≤ 6 * n := by
  have grow : ∀ i, i ≤ k → i ≤ total (f i) := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have := total_strict (hs i (by omega)).1 (hs i (by omega)).2
      omega
  have := grow k (Nat.le_refl _)
  have := total_le (hb k).2
  rw [(hb k).1] at this
  omega

/-- A witness chain: level `k` fills the coordinates from the left. -/
def lvl : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, k => min k 6 :: lvl n (k - 6)

theorem lvl_bounded (n k : Nat) : Bounded n (lvl n k) := by
  induction n generalizing k with
  | zero => simp [Bounded, lvl]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (k - 6)
    refine ⟨by simp [lvl, h1], ?_⟩
    intro a ha
    simp only [lvl, List.mem_cons] at ha
    rcases ha with ha | ha
    · omega
    · exact h2 a ha

theorem total_lvl (n k : Nat) : total (lvl n k) = min k (6 * n) := by
  induction n generalizing k with
  | zero => simp [lvl, total]
  | succ n ih => simp only [lvl, total, ih]; omega

theorem lvl_mono (n : Nat) {j k : Nat} (h : j ≤ k) : PLe (lvl n j) (lvl n k) := by
  induction n generalizing j k with
  | zero => trivial
  | succ n ih => exact ⟨by omega, ih (by omega)⟩

/-- Lower half of Proposition 1: `6 * n` strict steps exist. -/
theorem lvl_chain (n k : Nat) (hk : k < 6 * n) :
    PLe (lvl n k) (lvl n (k + 1)) ∧ lvl n k ≠ lvl n (k + 1) := by
  refine ⟨lvl_mono n (by omega), fun he => ?_⟩
  have := congrArg total he
  rw [total_lvl, total_lvl] at this
  omega

/-- Proposition 1: the product of `n` chains of seven has height exactly `6 * n`. -/
theorem product_height (n : Nat) :
    (∃ f : Nat → List Nat, (∀ i, Bounded n (f i)) ∧
        ∀ i, i < 6 * n → PLe (f i) (f (i + 1)) ∧ f i ≠ f (i + 1)) ∧
    (∀ (k : Nat) (f : Nat → List Nat), (∀ i, Bounded n (f i)) →
        (∀ i, i < k → PLe (f i) (f (i + 1)) ∧ f i ≠ f (i + 1)) → k ≤ 6 * n) :=
  ⟨⟨lvl n, fun i => lvl_bounded n i, fun i hi => lvl_chain n i hi⟩,
   fun k f hb hs => chain_height_le n k f hb hs⟩

/-! ## 5. The refinement step, fixed points, and the bound -/

/-- D6. A rule closes `target` when every id in `needs` is closed and none in `forbids` is. -/
structure Rule where
  target : Nat
  needs : List Nat
  forbids : List Nat
  deriving Repr

def closedAt (s : State) (i : Nat) : Bool := s.any (fun o => decide (o.id = i ∧ o.status = .closed))

def Rule.applies (r : Rule) (s : State) : Bool :=
  r.needs.all (closedAt s) && !(r.forbids.any (closedAt s))

def fires (rules : List Rule) (s : State) (i : Nat) : Bool :=
  rules.any (fun r => decide (r.target = i) && r.applies s)

def closeIf (p : Nat → Bool) (o : Ob) : Ob := if p o.id then { o with status := .closed } else o

/-- D6. Every rule reads the same old state (`Refiner::step` writes into a copy). A9: the id
set is fixed; adding obligations is the separate `intake` (section 6). -/
def step (rules : List Rule) (s : State) : State := s.map (closeIf (fires rules s))

/-- D7. -/
def Fixed (rules : List Rule) (s : State) : Prop := step rules s = s

instance (rules : List Rule) (s : State) : Decidable (Fixed rules s) :=
  inferInstanceAs (Decidable (_ = _))

/-- D7. -/
def FullyClosed (s : State) : Prop := residual s = 0

instance (s : State) : Decidable (FullyClosed s) := inferInstanceAs (Decidable (_ = _))

/-- D6. `refine n` applies `step` at most `n + 1` times and reports whether it saw a fixed
point (`true`, the repo's `Fixed`) or not (`false`, `Unstable`). C7: the repo's `n` is the
constant 64 (confirmed too small by a test, fixed in #2787 to `rules.len() + 1`); here it is a parameter. -/
def refine : Nat → List Rule → State → State × Bool
  | 0, rules, s => (s, decide (step rules s = s))
  | n + 1, rules, s => if step rules s = s then (s, true) else refine n rules (step rules s)

theorem le_map_closeIf (p : Nat → Bool) : ∀ s : State, Le s (s.map (closeIf p))
  | [] => trivial
  | o :: s => by
    refine ⟨?_, ?_, ?_, le_map_closeIf p s⟩ <;> unfold closeIf <;> split <;> simp

/-- `step_inflationary`. By construction: a rule only closes. -/
theorem step_inflationary (rules : List Rule) (s : State) : Le s (step rules s) :=
  le_map_closeIf _ s

theorem step_comparable (rules : List Rule) (s : State) : Comparable s (step rules s) :=
  Comparable.of_le (step_inflationary rules s)

theorem closeIf_cases (p : Nat → Bool) (o : Ob) :
    closeIf p o = o ∨ (o.status ≠ .closed ∧ (closeIf p o).status = .closed) := by
  unfold closeIf
  by_cases hp : p o.id
  · by_cases hc : o.status = .closed
    · left; rw [ite_eq_left hp]; cases o; simp_all
    · right; rw [ite_eq_left hp]; exact ⟨hc, rfl⟩
  · left; rw [ite_eq_right hp]

theorem closedN_map_closeIf (p : Nat → Bool) (s : State) :
    s.map (closeIf p) = s ∨ closedN s < closedN (s.map (closeIf p)) := by
  induction s with
  | nil => left; rfl
  | cons o s ih =>
    have hm := closedN_mono (le_map_closeIf p s)
    simp only [List.map_cons, closedN]
    rcases closeIf_cases p o with h | ⟨h1, h2⟩
    · rw [h]
      rcases ih with ih | ih
      · left; rw [ih]
      · right; omega
    · right; rw [ite_eq_right h1, ite_eq_left h2]; omega

theorem step_eq_of_all_closed (rules : List Rule) (s : State) (h : closedN s = s.length) :
    step rules s = s := by
  rcases closedN_map_closeIf (fires rules s) s with e | e
  · exact e
  · have := closedN_le_length (s.map (closeIf (fires rules s)))
    simp only [List.length_map] at this
    omega

theorem refine_true_of (rules : List Rule) :
    ∀ (n : Nat) (s : State), s.length - closedN s ≤ n → (refine n rules s).2 = true := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have := closedN_le_length s
    simp [refine, step_eq_of_all_closed rules s (by omega)]
  | succ n ih =>
    intro s hs
    by_cases h : step rules s = s
    · simp [refine, h]
    · simp only [refine, ite_eq_right h]
      apply ih
      rcases closedN_map_closeIf (fires rules s) s with e | e
      · exact absurd e h
      · have : (step rules s).length = s.length := List.length_map _
        unfold step at this ⊢
        omega

/-- `refine_reaches_fixed` (C7, general form): a bound at least the number of obligations
always reports a fixed point. The bound needed is the number of obligations, not a constant. -/
theorem refine_reaches_fixed (rules : List Rule) (s : State) (n : Nat) (hn : s.length ≤ n) :
    (refine n rules s).2 = true :=
  refine_true_of rules n s (by omega)

/-- What `refine` reports as fixed is fixed. -/
theorem refine_sound (rules : List Rule) :
    ∀ (n : Nat) (s : State), (refine n rules s).2 = true → Fixed rules (refine n rules s).1 := by
  intro n
  induction n with
  | zero => intro s h; simpa [refine, Fixed] using h
  | succ n ih =>
    intro s h
    by_cases hs : step rules s = s
    · simp only [refine, ite_eq_left hs]; exact hs
    · simp only [refine, ite_eq_right hs] at h ⊢; exact ih _ h

/-! ### C7: a chain of `n + 1` rules is not finished in `n` steps -/

/-- Rule `k` closes `k` once `k - 1` is closed (rule 0 needs nothing). -/
def chainRule (k : Nat) : Rule := ⟨k, if k = 0 then [] else [k - 1], []⟩

def chainRules (m : Nat) : List Rule := (List.range m).map chainRule

/-- After `j` steps of the chain on `m` obligations: ids below `j` closed. -/
def chainSt (m j : Nat) : State :=
  (List.range m).map (fun i => ⟨i, 1, if i < j then .closed else .pending⟩)

theorem closedAt_chainSt (m j i : Nat) : closedAt (chainSt m j) i = decide (i < m ∧ i < j) := by
  unfold closedAt chainSt
  rw [List.any_map]
  by_cases h : i < m ∧ i < j
  · rw [decide_eq_true h]
    rw [List.any_eq_true]
    refine ⟨i, List.mem_range.mpr h.1, ?_⟩
    simp [h.2]
  · rw [decide_eq_false h]
    apply Bool.eq_false_iff.mpr
    intro hx
    rw [List.any_eq_true] at hx
    obtain ⟨x, hx, hp⟩ := hx
    rw [List.mem_range] at hx
    simp only [Function.comp, decide_eq_true_eq] at hp
    obtain ⟨rfl, hc⟩ := hp
    by_cases hxj : x < j
    · exact h ⟨hx, hxj⟩
    · rw [ite_eq_right hxj] at hc; exact absurd hc (by decide)

theorem fires_chain (m j i : Nat) (hi : i < m) :
    fires (chainRules m) (chainSt m j) i = decide (i < j + 1) := by
  unfold fires chainRules
  rw [List.any_map]
  by_cases h : i < j + 1
  · rw [decide_eq_true h, List.any_eq_true]
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    simp only [Function.comp, chainRule, Rule.applies, decide_true, Bool.true_and]
    by_cases h0 : i = 0
    · simp [h0]
    · simp only [h0, ite_false, List.all_cons, List.all_nil, List.any_nil, closedAt_chainSt]
      simp; omega
  · rw [decide_eq_false h]
    apply Bool.eq_false_iff.mpr
    intro hx
    rw [List.any_eq_true] at hx
    obtain ⟨x, _, hp⟩ := hx
    simp only [Function.comp, chainRule, Bool.and_eq_true] at hp
    obtain ⟨hxi, hp⟩ := hp
    have hxi : x = i := of_decide_eq_true hxi
    subst hxi
    by_cases h0 : x = 0
    · omega
    · simp only [Rule.applies, h0, ite_false, List.all_cons, List.all_nil, List.any_nil,
        closedAt_chainSt] at hp
      simp at hp; omega

theorem step_chain (m j : Nat) : step (chainRules m) (chainSt m j) = chainSt m (j + 1) := by
  unfold step
  unfold chainSt
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  simp only [Function.comp, closeIf]
  rw [← chainSt, fires_chain m j i hi]
  by_cases h1 : i < j
  · simp [show i < j + 1 by omega]
  · by_cases h2 : i < j + 1
    · simp [h2]
    · simp [h2]; omega

theorem chainSt_ne (m j : Nat) (hj : j < m) : chainSt m (j + 1) ≠ chainSt m j := by
  intro he
  have := congrArg (fun s => closedAt s j) he
  simp only [closedAt_chainSt] at this
  simp at this; omega

theorem refine_chain_false (m : Nat) :
    ∀ k j, j + k < m → (refine k (chainRules m) (chainSt m j)).2 = false := by
  intro k
  induction k with
  | zero =>
    intro j hj
    simp only [refine, step_chain]
    exact decide_eq_false (chainSt_ne m j (by omega))
  | succ k ih =>
    intro j hj
    simp only [refine, step_chain, ite_eq_right (chainSt_ne m j (by omega))]
    exact ih (j + 1) (by omega)

/-- C7 (proved here in general; confirmed in the repo): a chain of `n + 1` rules on `n + 1`
open obligations is not reported fixed by `refine n`, although `refine (n + 1)` reports it
fixed. With `n = 64` this is the 65-rule case of the document. Confirmed on 2026-12-24 by an
executed test in the Tillandsias repository (a 65-rule chain gave `Unstable { bound: 64 }`, not
`Fixed { steps: 65 }`) and fixed there in PR #2787: the bound became `rules.len() + 1`. -/
theorem chain_not_finished (n : Nat) :
    (refine n (chainRules (n + 1)) (chainSt (n + 1) 0)).2 = false ∧
    (refine (n + 1) (chainRules (n + 1)) (chainSt (n + 1) 0)).2 = true :=
  ⟨refine_chain_false (n + 1) n 0 (by omega),
   refine_reaches_fixed _ _ _ (by simp [chainSt])⟩

-- The document's instance: `refine 2` on a chain of three says unstable; `refine 3` fixed.
example : (refine 2 (chainRules 3) (chainSt 3 0)).2 = false ∧
    (refine 3 (chainRules 3) (chainSt 3 0)).2 = true := by decide

-- C7 (i) fails: a fixed point is not closure. One open obligation, no rules.
example : Fixed [] [⟨1, 1, .pending⟩] ∧ ¬ FullyClosed [⟨1, 1, .pending⟩] := by decide

/-- `closed_is_fixed_for_score`: the true half of "a fully closed spec is a fixed point". -/
theorem closed_is_fixed_for_score (rules : List Rule) (s : State) (h : FullyClosed s) :
    earned (step rules s) = earned s := by
  have h1 := earned_mono (step_inflationary rules s)
  have h2 := earned_le_denom (step rules s)
  have h3 := (step_comparable rules s).denom_eq
  have h4 := earned_le_denom s
  unfold FullyClosed residual at h
  omega

/-! ### Monotone rules (C8) -/

/-- Every rule has an empty `forbids`. -/
def NoForbids (rules : List Rule) : Prop := ∀ r ∈ rules, r.forbids = []

theorem closedAt_mono {s s' : State} (h : Le s s') (i : Nat) (hc : closedAt s i = true) :
    closedAt s' i = true := by
  induction s generalizing s' with
  | nil => simp [closedAt] at hc
  | cons o s ih =>
    cases s' with
    | nil => exact absurd h id
    | cons o' s' =>
      obtain ⟨h1, _, h3, h4⟩ := h
      simp only [closedAt, List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at hc ⊢
      rcases hc with ⟨hi, hcl⟩ | hc
      · left; exact ⟨h1 ▸ hi, h3 hcl⟩
      · right; exact ih h4 hc

theorem fires_mono {rules : List Rule} (hr : NoForbids rules) {s s' : State} (h : Le s s')
    (i : Nat) (hf : fires rules s i = true) : fires rules s' i = true := by
  unfold fires at hf ⊢
  rw [List.any_eq_true] at hf ⊢
  obtain ⟨r, hm, hp⟩ := hf
  refine ⟨r, hm, ?_⟩
  simp only [Bool.and_eq_true, Rule.applies, hr r hm, List.any_nil, Bool.not_false,
    Bool.and_true, List.all_eq_true] at hp ⊢
  exact ⟨hp.1, fun x hx => closedAt_mono h x (hp.2 x hx)⟩

theorem map_closeIf_mono {p p' : Nat → Bool} (hp : ∀ i, p i = true → p' i = true) :
    ∀ {s s' : State}, Le s s' → Le (s.map (closeIf p)) (s'.map (closeIf p'))
  | [], [], _ => trivial
  | [], _ :: _, h => absurd h id
  | _ :: _, [], h => absurd h id
  | o :: s, o' :: s', ⟨h1, h2, h3, h4⟩ => by
    refine ⟨?_, ?_, ?_, map_closeIf_mono hp h4⟩
    · unfold closeIf; split <;> split <;> simp [h1]
    · unfold closeIf; split <;> split <;> simp [h2]
    · unfold closeIf
      intro hc
      by_cases a : p o.id = true
      · rw [ite_eq_left (hp _ (h1 ▸ a))]
      · rw [ite_eq_right a] at hc
        split
        · rfl
        · exact h3 hc

/-- `step_mono`: with every `forbids` empty, a better state steps to a better state. -/
theorem step_mono {rules : List Rule} (hr : NoForbids rules) {s s' : State} (h : Le s s') :
    Le (step rules s) (step rules s') :=
  map_closeIf_mono (fires_mono hr h) h

-- C8 (i) fails with `forbids`: "close 2 when 1 is not closed".
example :
    let rules := [⟨2, [], [1]⟩]
    Le [⟨1, 1, .pending⟩, ⟨2, 1, .pending⟩] [⟨1, 1, .closed⟩, ⟨2, 1, .pending⟩] ∧
    ¬ Le (step rules [⟨1, 1, .pending⟩, ⟨2, 1, .pending⟩]) (step rules [⟨1, 1, .closed⟩, ⟨2, 1, .pending⟩]) := by
  decide

/-- Theorem 3, leastness, for the refiner: with monotone rules, what `refine` returns is below
every fixed point above the start. -/
theorem refine_least {rules : List Rule} (hr : NoForbids rules) {y : State} (hy : Fixed rules y) :
    ∀ (n : Nat) (s : State), Le s y → Le (refine n rules s).1 y := by
  intro n
  induction n with
  | zero => intro s h; exact h
  | succ n ih =>
    intro s h
    by_cases hs : step rules s = s
    · simp only [refine, ite_eq_left hs]; exact h
    · simp only [refine, ite_eq_right hs]
      apply ih
      have := step_mono hr h
      rw [hy] at this
      exact this

/-! ### Theorem 3 in general (PhD document)

A finite lattice of height `h` is abstracted by what the proof uses: a domain `D` closed under
`f`, an order `le`, and a strict rank bounded by `h` (in a finite poset of height `h`, the length
of the longest chain ending at `x` is one; for the product of chains it is `total`, section 4). -/

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

section Theorem3
variable {α : Type} (le : α → α → Prop) (D : α → Prop) (f : α → α) (rank : α → Nat) (h : Nat)

theorem iter_mem (hD : ∀ x, D x → D (f x)) (x : α) (hx : D x) : ∀ n, D (iter f n x)
  | 0 => hx
  | n + 1 => hD _ (iter_mem hD x hx n)

/-- Theorem 3, bound: a monotone (not needed here) inflationary map stabilises within `h`
iterations. -/
theorem stabilises (hD : ∀ x, D x → D (f x)) (hinf : ∀ x, D x → le x (f x))
    (hrank : ∀ x y, D x → D y → le x y → x ≠ y → rank x < rank y)
    (hb : ∀ x, D x → rank x ≤ h) (x : α) (hx : D x) :
    f (iter f h x) = iter f h x := by
  have key : ∀ k, f (iter f k x) = iter f k x ∨ k ≤ rank (iter f k x) := by
    intro k
    induction k with
    | zero => right; exact Nat.zero_le _
    | succ k ih =>
      by_cases hk : f (iter f k x) = iter f k x
      · left; show f (f (iter f k x)) = f (iter f k x); rw [hk, hk]
      · right
        rcases ih with ih | ih
        · exact absurd ih hk
        · have hm := iter_mem D f hD x hx k
          have := hrank _ _ hm (hD _ hm) (hinf _ hm) (Ne.symm hk)
          show k + 1 ≤ rank (f (iter f k x)); omega
  rcases key h with e | e
  · exact e
  · apply Classical.byContradiction
    intro hne
    have hm := iter_mem D f hD x hx h
    have := hrank _ _ hm (hD _ hm) (hinf _ hm) (Ne.symm hne)
    have := hb _ (hD _ hm)
    omega

/-- Theorem 3, leastness: monotonicity alone puts every iterate below any fixed point above `x`. -/
theorem iter_below_fixed (hD : ∀ x, D x → D (f x))
    (hmono : ∀ x y, D x → D y → le x y → le (f x) (f y))
    (x y : α) (hx : D x) (hy : D y) (hfy : f y = y) (hxy : le x y) :
    ∀ n, le (iter f n x) y
  | 0 => hxy
  | n + 1 => by
    have := hmono _ _ (iter_mem D f hD x hx n) hy (iter_below_fixed hD hmono x y hx hy hfy hxy n)
    rw [hfy] at this; exact this

theorem iter_above (hD : ∀ x, D x → D (f x)) (hinf : ∀ x, D x → le x (f x))
    (hrefl : ∀ x, le x x) (htrans : ∀ x y z, le x y → le y z → le x z) (x : α) (hx : D x) :
    ∀ n, le x (iter f n x)
  | 0 => hrefl x
  | n + 1 => htrans _ _ _ (iter_above hD hinf hrefl htrans x hx n) (hinf _ (iter_mem D f hD x hx n))

/-- Theorem 3: the `h`-th iterate is a fixed point, above `x`, and below every fixed point
above `x`: the least fixed point above `x`. -/
theorem theorem3 (hD : ∀ x, D x → D (f x)) (hinf : ∀ x, D x → le x (f x))
    (hmono : ∀ x y, D x → D y → le x y → le (f x) (f y))
    (hrefl : ∀ x, le x x) (htrans : ∀ x y z, le x y → le y z → le x z)
    (hrank : ∀ x y, D x → D y → le x y → x ≠ y → rank x < rank y)
    (hb : ∀ x, D x → rank x ≤ h) (x : α) (hx : D x) :
    f (iter f h x) = iter f h x ∧ le x (iter f h x) ∧
    ∀ y, D y → f y = y → le x y → le (iter f h x) y :=
  ⟨stabilises le D f rank h hD hinf hrank hb x hx,
   iter_above le D f hD hinf hrefl htrans x hx h,
   fun y hy hfy hxy => iter_below_fixed le D f hD hmono x y hx hy hfy hxy h⟩

end Theorem3

/-- Theorem 3 on the product of `n` chains of seven: height `6 * n`. -/
theorem theorem3_product (n : Nat) (f : List Nat → List Nat)
    (hD : ∀ x, Bounded n x → Bounded n (f x)) (hinf : ∀ x, Bounded n x → PLe x (f x))
    (hmono : ∀ x y, Bounded n x → Bounded n y → PLe x y → PLe (f x) (f y))
    (x : List Nat) (hx : Bounded n x) :
    f (iter f (6 * n) x) = iter f (6 * n) x ∧ PLe x (iter f (6 * n) x) ∧
    ∀ y, Bounded n y → f y = y → PLe x y → PLe (iter f (6 * n) x) y :=
  theorem3 PLe (Bounded n) f total (6 * n) hD hinf hmono PLe.refl (fun _ _ _ => PLe.trans)
    (fun _ _ _ _ h hne => total_strict h hne)
    (fun x hx => by have := total_le hx.2; rw [hx.1] at this; exact this) x hx

-- fails: idempotence does not give monotonicity. On the chain 0 < 1 < 2, `0 ↦ 2` (⊤), `1 ↦ 1`.
example : let g : Fin 3 → Fin 3 := fun x => if x = 0 then 2 else x
    (∀ x, g (g x) = g x) ∧ ¬ (∀ x y, x ≤ y → g x ≤ g y) := by decide

-- fails: idempotence (with monotonicity) does not give inflationarity: the constant ⊥.
example : let g : Fin 3 → Fin 3 := fun _ => 0
    (∀ x, g (g x) = g x) ∧ (∀ x y, x ≤ y → g x ≤ g y) ∧ ¬ (∀ x, x ≤ g x) := by decide

/-! ### The conditional cycle bound (PhD document) -/

theorem nonincr_le {r : Nat → Nat} (hn : ∀ t, r (t + 1) ≤ r t) (t : Nat) :
    ∀ j, r (t + j) ≤ r t
  | 0 => Nat.le_refl _
  | j + 1 => Nat.le_trans (hn (t + j)) (nonincr_le hn t j)

/-- No regression, and a decrease within every `K` cycles while `R > 0`, give `R = 0` within
`K * R(x0)` cycles. A conditional cycle bound: both hypotheses are about the project, and
neither is established here. -/
theorem cycle_bound (r : Nat → Nat) (K : Nat) (hn : ∀ t, r (t + 1) ≤ r t)
    (hp : ∀ t, 0 < r t → r (t + K) < r t) : ∀ t, K * r 0 ≤ t → r t = 0 := by
  have claim : ∀ m, r (K * m) ≤ r 0 - m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ]
      by_cases h0 : r (K * m) = 0
      · have := nonincr_le hn (K * m) K; omega
      · have := hp (K * m) (by omega); omega
  intro t ht
  have := claim (r 0)
  have := nonincr_le hn (K * r 0) (t - K * r 0)
  rw [Nat.add_sub_cancel' ht] at this
  omega

-- fails: non-increase alone permits `R = 10` forever.
example : let r : Nat → Nat := fun _ => 10
    (∀ t, r (t + 1) ≤ r t) ∧ ∀ t, r t ≠ 0 :=
  ⟨fun _ => Nat.le_refl _, fun _ => Nat.succ_ne_zero 9⟩

/-! ## 6. Scope: tombstones, added obligations, unknown-event intake -/

/-- D8. A tombstoned obligation leaves both numerator and denominator. -/
def tombstone (i : Nat) (s : State) : State := s.filter (fun o => o.id != i)

def maxId : State → Nat
  | [] => 0
  | o :: s => max o.id (maxId s)

def fresh (s : State) : Nat := maxId s + 1

/-- D10. -/
inductive Delta where
  | none | low | medium | high
  deriving DecidableEq, Repr

/-- D10. (Two repo files carry `complete`, which is not one of these: C10, a repo fact.) -/
inductive EventStatus where
  | pending | triaged | distilled | superseded | closed
  deriving DecidableEq, Repr

/-- D10. -/
structure Event where
  id : Nat
  delta : Delta
  status : EventStatus
  deriving DecidableEq, Repr

/-- D10. Intake appends a new open obligation of weight `w` with a fresh id. -/
def intake (w : Nat) (s : State) : State := s ++ [⟨fresh s, w, .pending⟩]

theorem earned_append (s t : State) : earned (s ++ t) = earned s + earned t := by
  induction s with
  | nil => simp [earned]
  | cons o s ih => simp only [List.cons_append, earned, ih]; omega

theorem denom_append (s t : State) : denom (s ++ t) = denom s + denom t := by
  induction s with
  | nil => simp [denom]
  | cons o s ih => simp only [List.cons_append, denom, ih]; omega

theorem R_append (s t : State) : R (s ++ t) = R s + R t := by
  induction s with
  | nil => simp [R]
  | cons o s ih => simp only [List.cons_append, R, ih]; omega

theorem earned_filter_le (p : Ob → Bool) (s : State) : earned (s.filter p) ≤ earned s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons o s ih =>
    rw [List.filter_cons]
    split
    · simp only [earned]; omega
    · simp only [earned]; omega

/-- `intake_scope`: intake raises the denominator, leaves `earned`, and leaves the monotone
regime. -/
theorem intake_scope (w : Nat) (s : State) (hw : 0 < w) :
    denom s < denom (intake w s) ∧ earned (intake w s) = earned s ∧ ¬ Comparable s (intake w s) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [intake, denom_append]; simp [denom]; omega
  · rw [intake, earned_append]; simp [earned]
  · intro h
    have := h.length_eq
    simp [intake] at this

/-- `tombstone_no_carry`: removing an obligation and adding its successor open cannot raise
`earned`. -/
theorem tombstone_no_carry (i j w : Nat) (s : State) :
    earned (tombstone i s ++ [⟨j, w, .pending⟩]) ≤ earned s := by
  rw [earned_append]
  have := earned_filter_le (fun o => o.id != i) s
  simp [earned, tombstone] at *
  exact this

/-- C12. Keeping an id across a change of meaning carries the closed status. -/
def rename (i j : Nat) (s : State) : State := s.map (fun o => if o.id = i then { o with id := j } else o)

-- C12: the two readings of an edit give different scores; nothing in the state says which applies.
example : earned (rename 1 2 [⟨1, 100, .closed⟩]) = 100 ∧
    earned (tombstone 1 [⟨1, 100, .closed⟩] ++ [⟨2, 100, .pending⟩]) = 0 := by decide

/-- A11. The penalty for an open high-uncertainty event, as a parameter; neither S2 nor S3 reads
events, so the default is `0`. Scope (per spec or per project) is not stated in the repo. -/
def openHigh (evs : List Event) : Nat :=
  (evs.filter (fun e => e.delta = .high && e.status = .pending)).length

def earnedA11 (pen : Nat) (evs : List Event) (s : State) : Nat := earned s - pen * openHigh evs

/-- C10, by construction: with the repo's scorers (penalty 0) the score does not look at the
event register. -/
theorem score_ignores_events (evs : List Event) (s : State) : earnedA11 0 evs s = earned s := by
  simp [earnedA11]

-- A11: the YAML penalty (-60) would move the number; the default does not.
example : earnedA11 60 [⟨1, .high, .pending⟩] [⟨1, 100, .closed⟩] = 40 ∧
    earnedA11 0 [⟨1, .high, .pending⟩] [⟨1, 100, .closed⟩] = 100 := by decide

/-! ## 7. The evidence log: latest record, digests, revocable closure -/

/-- D9. One run record. The log is append-only; "latest" is the last matching entry in list
order (the time field is kept, not read). -/
structure Rec where
  check : Nat
  digest : Nat
  verdict : Verdict
  time : Nat
  deriving DecidableEq, Repr

def latest (log : List Rec) (c d : Nat) : Option Verdict :=
  log.foldl (fun acc r => if r.check = c ∧ r.digest = d then some r.verdict else acc) none

/-- D9. A record for other bytes counts for nothing. -/
def statusOf (log : List Rec) (c d : Nat) : Status := settle (latest log c d)

/-- C9: a later violation for the same bytes un-earns. -/
theorem violation_revokes (log : List Rec) (c d t : Nat) :
    statusOf (log ++ [⟨c, d, .violation, t⟩]) c d = .refuted := by
  simp [statusOf, latest, List.foldl_append, settle]

theorem foldl_latest_skip (c d : Nat) :
    ∀ (log : List Rec) (acc : Option Verdict), (∀ r ∈ log, ¬ (r.check = c ∧ r.digest = d)) →
    log.foldl (fun acc r => if r.check = c ∧ r.digest = d then some r.verdict else acc) acc = acc
  | [], _, _ => rfl
  | r :: log, acc, h => by
    simp only [List.foldl_cons]
    rw [ite_eq_right (h r (by simp))]
    exact foldl_latest_skip c d log acc (fun r' hr => h r' (by simp [hr]))

/-- C9: a changed digest leaves the obligation open: no record is for these bytes. -/
theorem new_digest_opens (log : List Rec) (c d : Nat) (h : ∀ r ∈ log, r.digest ≠ d) :
    statusOf log c d = .pending := by
  unfold statusOf latest
  rw [foldl_latest_skip c d log none (fun r hr hc => h r hr hc.2)]
  rfl

theorem foldl_latest_some (c d : Nat) (v : Verdict) :
    ∀ (log : List Rec) (acc : Option Verdict),
    log.foldl (fun acc r => if r.check = c ∧ r.digest = d then some r.verdict else acc) acc = some v →
    acc = some v ∨ ∃ r ∈ log, r.check = c ∧ r.digest = d ∧ r.verdict = v
  | [], _, h => Or.inl h
  | r :: log, acc, h => by
    simp only [List.foldl_cons] at h
    rcases foldl_latest_some c d v log _ h with h' | ⟨r', hr', h'⟩
    · split at h'
      · right; exact ⟨r, by simp, by simp_all⟩
      · left; exact h'
    · right; exact ⟨r', by simp [hr'], h'⟩

theorem latest_some {log : List Rec} {c d : Nat} {v : Verdict} (h : latest log c d = some v) :
    ∃ r ∈ log, r.check = c ∧ r.digest = d ∧ r.verdict = v := by
  rcases foldl_latest_some c d v log none h with h | h
  · exact absurd h (by simp)
  · exact h

-- C9: `[ok]` closes; `[ok, violation]` refutes; `[ok]` with a new digest leaves it open.
-- So `earned` is not monotone in the log. CentiLean has `proved_stable`; CentiColon has none.
example : statusOf [⟨1, 7, .ok, 0⟩] 1 7 = .closed ∧
    statusOf [⟨1, 7, .ok, 0⟩, ⟨1, 7, .violation, 1⟩] 1 7 = .refuted ∧
    statusOf [⟨1, 7, .ok, 0⟩] 1 8 = .pending := by decide

/-! ## 8. Worlds, sound checks and honest producers (the hypotheses, named)

C2 and C3 are OUTSIDE THE MODEL. They are hypotheses, never discharged here. -/

/-- C2. A check is sound for a property when its `ok` implies the property. -/
def Sound {W : Type} (c : W → Option Verdict) (P : W → Bool) : Prop :=
  ∀ w, c w = some .ok → P w = true

/-- C3. Every record equals what its check returns in `w` (so the check was executed there).
The grader's provenance fields narrow this and do not discharge it: the producer writes them. -/
structure Honest {W : Type} (checks : Nat → W → Option Verdict) (log : List Rec) (w : W) : Prop where
  faithful : ∀ r ∈ log, checks r.check w = some r.verdict

/-- B1, corrected: a closed obligation holds in the world, given `Honest` (C3) and `Sound` (C2). -/
theorem closed_true {W : Type} {checks : Nat → W → Option Verdict} {log : List Rec} {w : W}
    {P : W → Bool} {c d : Nat} (hH : Honest checks log w) (hS : Sound (checks c) P)
    (h : statusOf log c d = .closed) : P w = true := by
  have := (settle_closed_iff _).mp h
  obtain ⟨r, hr, hc, _, hv⟩ := latest_some this
  apply hS w
  rw [← hc, hH.faithful r hr, hv]

-- C3 fails without `Honest`: a sound check, a closed status, a false property. The record
-- says `ok`; the check, run in this world, says `violation`.
example : ∃ (checks : Nat → Unit → Option Verdict) (P : Unit → Bool) (log : List Rec),
    Sound (checks 1) P ∧ statusOf log 1 0 = .closed ∧ P () = false :=
  ⟨fun _ _ => some .violation, fun _ => false, [⟨1, 0, .ok, 0⟩],
   fun _ h => by simp at h, by decide, rfl⟩

/-! ## 9. Findings: green is not true; criteria with no teeth; controls -/

/-- B1, corrected: only a sound check's `ok` shows the property. By construction of `Sound`. -/
theorem sound_ok {W : Type} {c : W → Option Verdict} {P : W → Bool} (hS : Sound c P) (w : W)
    (h : c w = some .ok) : P w = true := hS w h

-- B1 fails: `ok` without the property. The check reads a field the property does not depend on.
example : let c : Bool → Option Verdict := fun _ => some .ok
    let P : Bool → Bool := fun w => w
    c false = some .ok ∧ P false = false := by decide

/-- B1/B6: the naive fold "closed unless violation". -/
def settleNaive : Option Verdict → Status
  | some .violation => .refuted
  | _ => .closed

-- B1 fails: the naive fold closes a check that did not run; `settle` does not.
example : settleNaive none = .closed ∧ settle none = .pending := by decide

-- B1: whether a check is live is read from a record that it ran, never from the rule list.
-- Check 7 is listed; the log has no record of it; it closes nothing.
example : let listed : List Nat := [7]
    7 ∈ listed ∧ statusOf [] 7 0 = .pending := by decide

/-- B2. A check is discriminating for `(bad, good)`. -/
def Discriminating {W : Type} (c : W → Option Verdict) (bad good : W) : Prop :=
  c bad ≠ some .ok ∧ c good = some .ok

instance {W : Type} (c : W → Option Verdict) (bad good : W) : Decidable (Discriminating c bad good) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- B2, corrected: a check that cannot fail is unsound for every property that can. -/
theorem cannot_fail_unsound {W : Type} {c : W → Option Verdict} {P : W → Bool}
    (hc : ∀ w, c w = some .ok) (hP : ∃ w, P w = false) : ¬ Sound c P := by
  intro hS
  obtain ⟨w, hw⟩ := hP
  have := hS w (hc w)
  rw [hw] at this; exact absurd this (by decide)

-- B2 fails: a criterion that passes before and after the fix says nothing about the fix.
example : let c : Bool → Option Verdict := fun _ => some .ok
    c false = some .ok ∧ c true = some .ok ∧ ¬ Discriminating c false true := by decide

-- B2: the mutated world gives `none`; read as "no failure" it would be survival. It is neither.
example : let c : Nat → Option Verdict := fun w => if w = 2 then none else some .ok
    settle (c 2) ≠ .closed ∧ settle (c 2) ≠ .refuted := by decide

/-- B3. A report is control minus treated. -/
def report {W : Type} (measure : W → Nat) (control treated : W) : Nat := measure control - measure treated

/-- B3, by construction (`rfl`): a control derived from the treated state cannot vary with the
state before. -/
theorem derived_control_ignores_pre {W : Type} (measure : W → Nat) (g : W → W) (post : W) :
    ∀ _pre _pre' : W, report measure (g post) post = report measure (g post) post :=
  fun _ _ => rfl

/-- B3: so a derived control is wrong for at least one of two states before that measure
differently. -/
theorem derived_control_wrong {W : Type} (measure : W → Nat) (g : W → W) (pre pre' post : W)
    (h1 : measure post ≤ measure pre) (h2 : measure post ≤ measure pre')
    (hne : measure pre ≠ measure pre') :
    report measure (g post) post ≠ report measure pre post ∨
    report measure (g post) post ≠ report measure pre' post := by
  unfold report; omega

-- B3 fails: before 200, after 5. The true report is 195; a control built from `post` gives 0.
example : report (id : Nat → Nat) 200 5 = 195 ∧ report (id : Nat → Nat) (id 5) 5 = 0 := by decide

/-! ## 10. Findings: ledgers, rank folds, headlines, stale conclusions (B4) -/

/-- B4a. A working state (`ready`) and the closure ladder implemented < completed < verified
< done (`fragments.rs`). `falsified` entries are not modelled: whether order-independence
survives them is an open choice. -/
inductive Ladder where
  | ready | implemented | completed | verified | done
  deriving DecidableEq, Repr

def Ladder.rank : Ladder → Nat
  | ready => 0 | implemented => 1 | completed => 2 | verified => 3 | done => 4

structure Entry where
  time : Nat
  state : Ladder
  deriving DecidableEq, Repr

/-- The rank fold: the maximum rank. -/
def foldRank : List Entry → Nat
  | [] => 0
  | e :: l => max e.state.rank (foldRank l)

/-- The naive reading: the rank of the latest entry. -/
def latestWins (l : List Entry) : Nat := (l.getLast?.map (·.state.rank)).getD 0

theorem foldRank_append (l₁ l₂ : List Entry) : foldRank (l₁ ++ l₂) = max (foldRank l₁) (foldRank l₂) := by
  induction l₁ with
  | nil => simp [foldRank]
  | cons e l ih => simp only [List.cons_append, foldRank, ih]; omega

/-- B4a, corrected: without `falsified`, the fold does not depend on arrival order. -/
theorem foldRank_comm (l₁ l₂ : List Entry) : foldRank (l₁ ++ l₂) = foldRank (l₂ ++ l₁) := by
  rw [foldRank_append, foldRank_append]; omega

theorem foldRank_idem (l : List Entry) : foldRank (l ++ l) = foldRank l := by
  rw [foldRank_append]; omega

-- B4a fails: latest-wins gives `ready`; the rank fold gives `implemented`.
example : latestWins [⟨1, .implemented⟩, ⟨2, .ready⟩] = Ladder.ready.rank ∧
    foldRank [⟨1, .implemented⟩, ⟨2, .ready⟩] = Ladder.implemented.rank := by decide

-- B4a, the consequence to state: an old wrong `done` wins on every replica until falsified.
example : foldRank [⟨1, .done⟩, ⟨2, .ready⟩] = Ladder.done.rank := by decide

/-- B4b. A row whose title cannot be rewritten; events may supersede it. -/
structure Ev where
  supersedes : Option Nat
  deriving DecidableEq, Repr

structure Row where
  title : Nat
  events : List Ev
  deriving DecidableEq, Repr

def headline (r : Row) : Nat := r.title
def Row.append (e : Ev) (r : Row) : Row := ⟨r.title, r.events ++ [e]⟩
def view (r : Row) : Nat :=
  r.events.foldl (fun a e => match e.supersedes with | some c => c | none => a) r.title

/-- B4b, by construction: no event changes the headline. -/
theorem headline_append (e : Ev) (r : Row) : headline (r.append e) = headline r := rfl

/-- B4b, corrected: a reader that follows superseding events shows the last one. -/
theorem view_follows (c : Nat) (r : Row) : view (r.append ⟨some c⟩) = c := by
  simp [view, Row.append, List.foldl_append]

-- B4b fails: title 1 (the disproved cause), events [supersede by 2]; the headline still says 1.
example : headline ⟨1, [⟨some 2⟩]⟩ = 1 ∧ view ⟨1, [⟨some 2⟩]⟩ = 2 := by decide

/-- B4c. A ledger of values; correcting entry `i` rewrites only `i`. -/
def correct (l : Nat → Bool) (i : Nat) (v : Bool) : Nat → Bool := fun j => if j = i then v else l j

theorem correct_other (l : Nat → Bool) (i : Nat) (v : Bool) (j : Nat) (h : j ≠ i) :
    correct l i v j = l j := by simp [correct, h]

-- B4c fails: rewrite premise 0; conclusions 1 and 2 ("because 0", "from 1") are unchanged.
example : let l : Nat → Bool := fun _ => true
    correct l 0 false 1 = l 1 ∧ correct l 0 false 2 = l 2 := by decide

/-- B4c. `j` depends on `i` (transitively) through `deps`, within the universe `ids`. -/
inductive Dep (ids : List Nat) (deps : Nat → List Nat) (i : Nat) : Nat → Prop
  | direct {j} : j ∈ ids → i ∈ deps j → Dep ids deps i j
  | trans {k j} : Dep ids deps i k → j ∈ ids → k ∈ deps j → Dep ids deps i j

/-- One round of marking: add every id that rests on a marked one. -/
def grow (ids : List Nat) (deps : Nat → List Nat) (S : List Nat) : List Nat :=
  S ++ ids.filter (fun j => !(S.contains j) && (deps j).any (fun k => S.contains k))

def staleIter (ids : List Nat) (deps : Nat → List Nat) : Nat → List Nat → List Nat × Bool
  | 0, S => (S, decide (grow ids deps S = S))
  | n + 1, S => if grow ids deps S = S then (S, true) else staleIter ids deps n (grow ids deps S)

/-- `stale`: what to retract after correcting `i`. -/
def stale (ids : List Nat) (deps : Nat → List Nat) (i : Nat) : List Nat × Bool :=
  staleIter ids deps ids.length [i]

theorem closed_of_grow_eq {ids : List Nat} {deps : Nat → List Nat} {S : List Nat}
    (h : grow ids deps S = S) : ∀ j ∈ ids, ∀ k ∈ S, k ∈ deps j → j ∈ S := by
  intro j hj k hk hkj
  apply Classical.byContradiction
  intro hjS
  have hmem : j ∈ ids.filter (fun j => !(S.contains j) && (deps j).any (fun k => S.contains k)) := by
    rw [List.mem_filter]
    refine ⟨hj, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      List.any_eq_true, decide_eq_true_eq]
    exact ⟨hjS, k, hkj, hk⟩
  have hl := congrArg List.length h
  simp only [grow, List.length_append] at hl
  have : 0 < (ids.filter _).length := List.length_pos_of_mem hmem
  omega

theorem dep_mem_of_closed {ids : List Nat} {deps : Nat → List Nat} {S : List Nat} {i : Nat}
    (hc : ∀ j ∈ ids, ∀ k ∈ S, k ∈ deps j → j ∈ S) (hi : i ∈ S) :
    ∀ {j}, Dep ids deps i j → j ∈ S
  | _, .direct hj hij => hc _ hj _ hi hij
  | _, .trans hk hj hkj => hc _ hj _ (dep_mem_of_closed hc hi hk) hkj

theorem staleIter_spec (ids : List Nat) (deps : Nat → List Nat) (i : Nat) :
    ∀ (n : Nat) (S : List Nat), i ∈ S → (staleIter ids deps n S).2 = true →
    i ∈ (staleIter ids deps n S).1 ∧ grow ids deps (staleIter ids deps n S).1 = (staleIter ids deps n S).1 := by
  intro n
  induction n with
  | zero => intro S hi h; simp only [staleIter, decide_eq_true_eq] at h ⊢; exact ⟨hi, h⟩
  | succ n ih =>
    intro S hi h
    by_cases hg : grow ids deps S = S
    · simp only [staleIter, ite_eq_left hg]; exact ⟨hi, hg⟩
    · simp only [staleIter, ite_eq_right hg] at h ⊢
      exact ih _ (List.mem_append_left _ hi) h

/-- B4c, corrected: when `stale` reports that its marking is finished, it contains every
transitive dependent of the corrected entry. (Termination within `ids.length` rounds is not
proved here; the flag says whether it was reached.) -/
theorem stale_complete (ids : List Nat) (deps : Nat → List Nat) (i j : Nat)
    (h : (stale ids deps i).2 = true) (hd : Dep ids deps i j) : j ∈ (stale ids deps i).1 := by
  obtain ⟨hi, hg⟩ := staleIter_spec ids deps i ids.length [i] (by simp) h
  exact dep_mem_of_closed (closed_of_grow_eq hg) hi hd

-- B4c fails: equal ledgers can need different retractions. Without `deps`, no function of the
-- ledger finds them.
example : (stale [0, 1, 2] (fun j => if j = 1 then [0] else if j = 2 then [1] else []) 0).1 = [0, 1, 2] ∧
    (stale [0, 1, 2] (fun j => if j = 1 then [0] else []) 0).1 = [0, 1] := by decide

/-! ## 11. Findings: empty populations, truncation, four verdicts, sawtooth, false instances -/

-- B5 fails: on the empty population every universal claim is true and nothing is owed.
example : ([] : State).all (fun _ => false) = true ∧ residual [] = 0 ∧ denom [] = 0 := by decide

/-- B5, corrected: a guard that also checks the population size. -/
def guard {α : Type} (n : Nat) (p : α → Bool) (s : List α) : Bool := s.length == n && s.all p

theorem guard_length {α : Type} {n : Nat} {p : α → Bool} {s : List α} (h : guard n p s = true) :
    s.length = n := by
  simp only [guard, Bool.and_eq_true, beq_iff_eq] at h; exact h.1

theorem guard_nil {α : Type} {n : Nat} (p : α → Bool) (hn : 0 < n) : guard n p ([] : List α) = false := by
  simp [guard]; omega

/-- B5, truncation: a listing shorter than its cut is the whole list. -/
theorem take_short {α : Type} (k : Nat) (l : List α) (h : (l.take k).length < k) : l.take k = l := by
  rw [List.length_take] at h
  exact List.take_of_length_le (by omega)

-- B5 fails: a list of nine cut at eight prints exactly eight; two lists, same prefix.
example : let l9 := List.range 9
    (l9.take 8).length = 8 ∧ (l9.take 8).take 8 = l9.take 8 ∧ (l9.take 8).length ≠ l9.length := by decide

/-- B6. Verdicts as unit-weight obligations. -/
def ofVerdicts (settleWith : Option Verdict → Status) : List (Option Verdict) → State
  | [] => []
  | v :: vs => ⟨vs.length, 1, settleWith v⟩ :: ofVerdicts settleWith vs

def okCount : List (Option Verdict) → Nat
  | [] => 0
  | v :: vs => (if v = some .ok then 1 else 0) + okCount vs

/-- B6, corrected: closure is bounded by the number of `ok` verdicts (equal, by construction). -/
theorem closed_le_ok (vs : List (Option Verdict)) : closedN (ofVerdicts settle vs) ≤ okCount vs := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    simp only [ofVerdicts, closedN, okCount]
    have := settle_closed_iff v
    by_cases h : v = some .ok
    · rw [ite_eq_left (this.mpr h), ite_eq_left h]; omega
    · rw [ite_eq_right (fun c => h (this.mp c)), ite_eq_right h]; omega

/-- B6: no function on exit codes recovers the verdict when the code map is not injective. -/
theorem no_decoder (code : Verdict → Nat) {a b : Verdict} (he : code a = code b) (hne : a ≠ b) :
    ¬ ∃ f : Nat → Verdict, ∀ v, f (code v) = v := by
  rintro ⟨f, hf⟩
  exact hne ((hf a).symm.trans (he ▸ hf b))

/-- B6. `centicolon-grade.lua` exits 0 for `ok:` and for `skip:...:unmeasured`, 1 for `blocked:`
(Read; not run). -/
def gradeExit : Verdict → Nat
  | .ok => 0 | .skip => 0 | .violation => 1 | .couldNotRun => 1

theorem gradeExit_no_decoder : ¬ ∃ f : Nat → Verdict, ∀ v, f (gradeExit v) = v :=
  no_decoder gradeExit (a := .ok) (b := .skip) rfl (by decide)

-- B6 fails: verdicts ok, couldNotRun, skip. The naive fold owes nothing; `settle` leaves R = 2.
example : residual (ofVerdicts settleNaive [some .ok, some .couldNotRun, some .skip]) = 0 ∧
    R (ofVerdicts settle [some .ok, some .couldNotRun, some .skip]) = 2 := by decide

/-- B7. A trend and a sawtooth of period `p`. -/
def line (t : Nat) : Nat := t
def saw (p t : Nat) : Nat := t % p

/-- B7, corrected: samples inside the first period agree, so no function of them separates a
bounded process from an unbounded one. -/
theorem samples_agree (p : Nat) (ts : List Nat) (h : ∀ t ∈ ts, t < p) :
    ts.map line = ts.map (saw p) := by
  apply List.map_congr_left
  intro t ht
  simp [line, saw, Nat.mod_eq_of_lt (h t ht)]

/-- B7: inside any one limb the sawtooth rises like a line. -/
theorem saw_limb (p k j : Nat) (hj : j < p) : saw p (k * p + j) = j := by
  unfold saw
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- B7: two consecutive samples across a reset separate them. -/
theorem across_reset (p : Nat) (hp : 2 ≤ p) : saw p p < saw p (p - 1) ∧ line (p - 1) < line p := by
  unfold saw line
  rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)]
  omega

-- B7 fails: line and a sawtooth of period 4 agree at 1, 2, 3, and differ at 5.
example : [1, 2, 3].map line = [1, 2, 3].map (saw 4) ∧ line 5 ≠ saw 4 5 := by decide

/-- B8. Retracting the witness of a finding moves it from `closed` to `pending`, never to
`refuted`. -/
def retractWitness : Status → Status
  | .closed => .pending
  | s => s

theorem retract_not_refuted (s : Status) (h : s ≠ .refuted) : retractWitness s ≠ .refuted := by
  cases s <;> simp_all [retractWitness]

/-- B8, corrected: refuting an existential needs the whole population. -/
theorem refute_exists_iff {α : Type} (pop : List α) (bad : α → Bool) :
    pop.all (fun x => !bad x) = true ↔ ¬ ∃ x ∈ pop, bad x = true := by
  simp [List.all_eq_true]

/-- B8, the dual: one false instance does refute a universal claim. -/
theorem instance_refutes_forall {α : Type} (pop : List α) (p : α → Bool) (a : α) (ha : a ∈ pop)
    (hp : p a = false) : ¬ ∀ x ∈ pop, p x = true := by
  intro h; rw [h a ha] at hp; exact absurd hp (by decide)

-- B8 fails: the witness 0 is wrong, the finding (some bad element in [0, 1]) is still true.
example : let bad : Nat → Bool := fun x => x == 1
    bad 0 = false ∧ ∃ x ∈ [0, 1], bad x = true := ⟨rfl, 1, by simp, rfl⟩

/-! ## 12. Shortcomings: the same score in different worlds; split and merge; the clamp -/

/-- C1/C5. The state a world produces through a list of checks (unit weights). -/
def stateOf {W : Type} (checks : List (W → Option Verdict)) (w : W) : State :=
  ofVerdicts settle (checks.map (fun c => c w))

-- C1 (PROVABLE, by construction): every listed property holds in both worlds and the scores are
-- equal; a property nobody listed (`Q w = w`) holds in one only.
example : let checks : List (Bool → Option Verdict) := [fun _ => some .ok]
    let Q : Bool → Bool := fun w => w
    stateOf checks false = stateOf checks true ∧ residual (stateOf checks true) = 0 ∧
    Q true ≠ Q false := by decide

-- PhD document, fails: identity of indiscernibles for d = residual. Two different worlds
-- (implementations) close the same obligations and both score 0.
example : let checks : List (Bool → Option Verdict) := [fun _ => some .ok]
    residual (stateOf checks false) = 0 ∧ residual (stateOf checks true) = 0 ∧ false ≠ true := by decide

/-- C5: no function from the score to a frequency is right on two populations with the same
score, in one of which every property holds and in the other none. -/
theorem no_probability (score a b : Nat) (hab : a ≠ b) :
    ¬ ∃ f : Nat → Nat, f score = a ∧ f score = b := by
  rintro ⟨f, h1, h2⟩; exact hab (h1.symm.trans h2)

-- C5: two populations of worlds, the same state (all checks `ok`), the property holds in
-- 2 of 2 and in 0 of 2.
example : let checks : List (Nat → Option Verdict) := [fun _ => some .ok]
    let P : Nat → Bool := fun w => w < 2
    stateOf checks 0 = stateOf checks 2 ∧ ([0, 1].filter P).length = 2 ∧ ([2, 3].filter P).length = 0 := by
  decide

/-- C4: adding any closed obligation raises the fraction strictly (cross-multiplied). So no
positive-weight sum satisfies `adding_trivial_requirements_must_not_inflate_project_score`;
the rule can only be enforced by review. -/
theorem add_closed_inflates (e d w : Nat) (hed : e < d) (hw : 0 < w) : e * (d + w) < (e + w) * d := by
  have : e * w < d * w := Nat.mul_lt_mul_of_pos_right hed hw
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm w d]
  omega

theorem split_closed (s : State) (i w : Nat) (hlt : earned s < denom s) (hw : 0 < w) :
    residual (s ++ [⟨i, w, .closed⟩]) = residual s ∧
    earned s * denom (s ++ [⟨i, w, .closed⟩]) < earned (s ++ [⟨i, w, .closed⟩]) * denom s := by
  have he : earned (s ++ [⟨i, w, .closed⟩]) = earned s + w := by
    rw [earned_append]; simp [earned]
  have hd : denom (s ++ [⟨i, w, .closed⟩]) = denom s + w := by
    rw [denom_append]; simp [denom]
  rw [he, hd]
  refine ⟨?_, add_closed_inflates _ _ _ hlt hw⟩
  unfold residual; rw [he, hd]; omega

/-- C4: splitting open work raises the residual and `R` with no change in the code. -/
theorem split_open (s : State) (i w : Nat) :
    residual (s ++ [⟨i, w, .pending⟩]) = residual s + w ∧ R (s ++ [⟨i, w, .pending⟩]) = R s + 1 := by
  have he : earned (s ++ [⟨i, w, .pending⟩]) = earned s := by rw [earned_append]; simp [earned]
  have hd : denom (s ++ [⟨i, w, .pending⟩]) = denom s + w := by rw [denom_append]; simp [denom]
  have := earned_le_denom s
  refine ⟨?_, ?_⟩
  · unfold residual; rw [he, hd]; omega
  · rw [R_append]; simp [R]

-- C4: split a closed obligation: 100 of 200 becomes 200 of 300; residual unchanged (100).
example : earned [⟨1, 100, .closed⟩, ⟨2, 100, .pending⟩] = 100 ∧ denom [⟨1, 100, .closed⟩, ⟨2, 100, .pending⟩] = 200 ∧
    earned [⟨11, 100, .closed⟩, ⟨12, 100, .closed⟩, ⟨2, 100, .pending⟩] = 200 ∧
    denom [⟨11, 100, .closed⟩, ⟨12, 100, .closed⟩, ⟨2, 100, .pending⟩] = 300 ∧
    residual [⟨1, 100, .closed⟩, ⟨2, 100, .pending⟩] = residual [⟨11, 100, .closed⟩, ⟨12, 100, .closed⟩, ⟨2, 100, .pending⟩] := by
  decide

-- C4 fails (residual alone is not safe): split an open obligation, residual 100 becomes 200.
-- Merge two open ones: R falls by one and the residual by 100, with no work.
example : residual [⟨1, 100, .closed⟩, ⟨2, 100, .pending⟩] = 100 ∧
    residual [⟨1, 100, .closed⟩, ⟨21, 100, .pending⟩, ⟨22, 100, .pending⟩] = 200 ∧
    R [⟨1, 100, .pending⟩, ⟨2, 100, .pending⟩] = 2 ∧ R [⟨12, 100, .pending⟩] = 1 := by decide

/-- C11. The clamp to `[0, weight]` (Nat subtraction is the lower clamp). -/
def clamp (w e pen : Nat) : Nat := min w (e - pen)

-- C11 fails: the clamp loses information both ways. Penalties 70 and 120 against 50 both read 0;
-- credits of 1.10 and 1.00 on weight 100 both read 100.
example : clamp 100 50 70 = clamp 100 50 120 ∧ clamp 100 110 0 = clamp 100 100 0 := by decide

/-- A5. Caps before penalties, and after. Two definitions; the repo does not say which. -/
def capThenPen (cap e pen : Nat) : Nat := min cap e - pen
def penThenCap (cap e pen : Nat) : Nat := min cap (e - pen)

example : capThenPen 60 100 30 = 30 ∧ penThenCap 60 100 30 = 60 := by decide

-- C8 (ii) fails outside a regime: after intake more is closed and the percentage falls
-- (100/200 = 50% to 200/500 = 40%).
example : earned [⟨1, 100, .closed⟩, ⟨2, 100, .pending⟩] < earned [⟨1, 100, .closed⟩, ⟨2, 100, .closed⟩, ⟨3, 100, .pending⟩, ⟨4, 100, .pending⟩, ⟨5, 100, .pending⟩] ∧
    200 * 200 < 100 * 500 ∧
    ¬ Comparable [⟨1, 100, .closed⟩, ⟨2, 100, .pending⟩] [⟨1, 100, .closed⟩, ⟨2, 100, .closed⟩, ⟨3, 100, .pending⟩, ⟨4, 100, .pending⟩, ⟨5, 100, .pending⟩] := by
  decide

-- C8 (iii) / A10: two histories, the same final state; one stays in the regime, one does not.
-- A scorer that sees one state cannot tell them apart.
example : let fin : State := [⟨1, 1, .closed⟩, ⟨2, 1, .pending⟩]
    Comparable [⟨1, 1, .pending⟩, ⟨2, 1, .pending⟩] fin ∧ ¬ Comparable [⟨1, 1, .pending⟩] fin := by decide

/-! ## 13. The choices left open (A1 to A11)

| | Choice here | Where |
|---|---|---|
| A1 | S2 (`earned`, `denom`, `residual`), S3 as its unit case (`R_eq_residual_unit`); S1 not modelled | `ScoreChoice` below |
| A2 | abstract ids (`Ob.id : Nat`) | section 2 |
| A3 | status layer first, chain as D5; powerset reading as a counterexample | below |
| A4 | closed means `status = .closed`; S2's bar and S3's rung as two definitions | below |
| A5 | not modelled except the cap/penalty order pair | section 12 |
| A6 | not modelled (the unit of a cc) | - |
| A7 | `skip` stays open and in the denominator (D2); the other reading below | below |
| A8 | no penalty for a failure; parameter `pen` | below |
| A9 | fixed id set (`step`); intake separate | below |
| A10 | one-state scorer cannot see scope change; a two-snapshot ratchet can | below, and C8 (iii) |
| A11 | penalty for open high events as a parameter, default 0 | section 6 |
-/

/-- A1. Which number is "the CentiColon score". -/
inductive ScoreChoice where
  | s2 | s3
  deriving DecidableEq, Repr

def owed : ScoreChoice → State → Nat
  | .s2 => residual
  | .s3 => R

-- A1: S2 and S3 rank the same two states in opposite orders.
example : let a : State := [⟨1, 100, .closed⟩, ⟨2, 1, .pending⟩, ⟨3, 1, .pending⟩]
    let b : State := [⟨1, 100, .pending⟩, ⟨2, 1, .closed⟩, ⟨3, 1, .closed⟩]
    owed .s2 a < owed .s2 b ∧ owed .s3 b < owed .s3 a := by decide

/-- A3. The additive reading: independent kinds of evidence (a powerset, not a chain). -/
structure Kinds where
  traced : Bool
  pos : Bool
  neg : Bool
  runtime : Bool
  deriving DecidableEq, Repr

/-- The kinds a rung of the chain implies. -/
def chainKinds (r : Rung) : Kinds :=
  ⟨2 ≤ r.rank, 3 ≤ r.rank, 4 ≤ r.rank, 5 ≤ r.rank⟩

-- A3 fails for the chain: a runtime trace without a negative test is a legal additive state and
-- has no rung (operator question 2).
example : ∀ r : Rung, chainKinds r ≠ ⟨true, true, false, true⟩ := by
  intro r; cases r <;> decide

/-- A4. Two senses of "closed" for one rung state. -/
def closedS2 (r : ROb) : Bool := decide (r.bar.rank ≤ r.rung.rank)
def closedS3 (r : ROb) : Bool := decide (Rung.positivelyTested.rank ≤ r.rung.rank)

example : closedS2 ⟨1, 1, .evidenceBundled, .negativelyTested⟩ = false ∧
    closedS3 ⟨1, 1, .evidenceBundled, .negativelyTested⟩ = true := by decide

/-- A7. "Does not affect score": a skipped obligation leaves the denominator. -/
def denomSkipOut : List (Nat × Option Verdict) → Nat
  | [] => 0
  | (w, v) :: l => (if v = some .skip then 0 else w) + denomSkipOut l

def denomSkipIn (l : List (Nat × Option Verdict)) : Nat := (l.map Prod.fst).foldl (· + ·) 0

-- A7: the two readings give different denominators (operator question 5).
example : denomSkipIn [(100, some .ok), (100, some .skip)] = 200 ∧
    denomSkipOut [(100, some .ok), (100, some .skip)] = 100 := by decide

/-- A8. What a failure costs: a penalty per refuted obligation, default 0. -/
def refutedN : State → Nat
  | [] => 0
  | o :: s => (if o.status = .refuted then 1 else 0) + refutedN s

def earnedA8 (pen : Nat) (s : State) : Nat := earned s - pen * refutedN s

theorem earnedA8_zero (s : State) : earnedA8 0 s = earned s := by simp [earnedA8]

example : earnedA8 0 [⟨1, 100, .closed⟩, ⟨2, 100, .refuted⟩] = 100 ∧
    earnedA8 70 [⟨1, 100, .closed⟩, ⟨2, 100, .refuted⟩] = 30 := by decide

/-- A9. A generative operator, which may also add obligations. -/
def stepGen (rules : List Rule) (extra : State) (s : State) : State := step rules s ++ extra

-- A9: the generative step leaves the comparable regime; the fixed-id `step` never does
-- (`step_comparable`).
example : ¬ Comparable [⟨1, 1, .pending⟩] (stepGen [] [⟨2, 1, .pending⟩] [⟨1, 1, .pending⟩]) := by decide

/-- A10. A ratchet that compares two snapshots sees what a one-state scorer cannot. -/
def scopeChanged (s s' : State) : Bool := !decide (Comparable s s')

theorem ratchet_sees_intake (w : Nat) (s : State) (hw : 0 < w) : scopeChanged s (intake w s) = true := by
  simp [scopeChanged, (intake_scope w s hw).2.2]

/-! ## 14. A small replay: one spec of five obligations

Synthetic (operator question 6: real signature records are not committed). Five obligations of
100 cc; three runs close; intake adds a sixth; a run fails; obligation 2 is tombstoned and its
successor starts open. -/

def log0 : List Rec := [⟨1, 10, .ok, 1⟩, ⟨2, 20, .ok, 2⟩, ⟨3, 30, .ok, 3⟩, ⟨4, 40, .skip, 4⟩]

def specOf (log : List Rec) (ids : List (Nat × Nat)) : State :=
  ids.map (fun p => ⟨p.1, 100, statusOf log p.1 p.2⟩)

def ids5 : List (Nat × Nat) := [(1, 10), (2, 20), (3, 30), (4, 40), (5, 50)]

def r0 : State := specOf log0 ids5
def r1 : State := intake 100 r0
def r2 : State := specOf (log0 ++ [⟨3, 30, .violation, 5⟩]) ids5 ++ [⟨6, 100, .pending⟩]
def r3 : State := tombstone 2 r2 ++ [⟨7, 100, .pending⟩]

example : (earned r0, denom r0, residual r0, R r0) = (300, 500, 200, 2) := by decide
example : (earned r1, denom r1, residual r1, R r1) = (300, 600, 300, 3) ∧ ¬ Comparable r0 r1 := by decide
example : (earned r2, denom r2, residual r2, R r2) = (200, 600, 400, 4) ∧ Comparable r1 r2 ∧ ¬ Le r1 r2 := by
  decide
example : (earned r3, denom r3, residual r3, R r3) = (100, 600, 500, 5) := by decide

end CentiColon

#print axioms CentiColon.settle_closed_iff
#print axioms CentiColon.earned_le_denom
#print axioms CentiColon.residual_add_earned
#print axioms CentiColon.fullyClosed_iff
#print axioms CentiColon.R_eq_residual_unit
#print axioms CentiColon.Le.trans
#print axioms CentiColon.earned_mono
#print axioms CentiColon.residual_anti
#print axioms CentiColon.lower_mono
#print axioms CentiColon.scoreChecks_two_rungs
#print axioms CentiColon.product_height
#print axioms CentiColon.step_inflationary
#print axioms CentiColon.refine_reaches_fixed
#print axioms CentiColon.refine_sound
#print axioms CentiColon.chain_not_finished
#print axioms CentiColon.closed_is_fixed_for_score
#print axioms CentiColon.step_mono
#print axioms CentiColon.refine_least
#print axioms CentiColon.theorem3
#print axioms CentiColon.theorem3_product
#print axioms CentiColon.cycle_bound
#print axioms CentiColon.intake_scope
#print axioms CentiColon.tombstone_no_carry
#print axioms CentiColon.score_ignores_events
#print axioms CentiColon.violation_revokes
#print axioms CentiColon.new_digest_opens
#print axioms CentiColon.closed_true
#print axioms CentiColon.sound_ok
#print axioms CentiColon.cannot_fail_unsound
#print axioms CentiColon.derived_control_wrong
#print axioms CentiColon.foldRank_comm
#print axioms CentiColon.foldRank_idem
#print axioms CentiColon.headline_append
#print axioms CentiColon.view_follows
#print axioms CentiColon.correct_other
#print axioms CentiColon.stale_complete
#print axioms CentiColon.guard_length
#print axioms CentiColon.guard_nil
#print axioms CentiColon.take_short
#print axioms CentiColon.closed_le_ok
#print axioms CentiColon.no_decoder
#print axioms CentiColon.gradeExit_no_decoder
#print axioms CentiColon.samples_agree
#print axioms CentiColon.saw_limb
#print axioms CentiColon.across_reset
#print axioms CentiColon.retract_not_refuted
#print axioms CentiColon.refute_exists_iff
#print axioms CentiColon.instance_refutes_forall
#print axioms CentiColon.no_probability
#print axioms CentiColon.add_closed_inflates
#print axioms CentiColon.split_closed
#print axioms CentiColon.split_open
#print axioms CentiColon.earnedA8_zero
#print axioms CentiColon.ratchet_sees_intake
