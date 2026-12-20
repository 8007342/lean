/-
# CentiLEAN: a model of the search for a proof, and what can be proved about it

Core Lean only (no Mathlib). Compile with
`cd lean && lake env lean CentiLean/Core.lean`.
Design and sources: `openspec/changes/proof-provenance/centilean.md`.

A theorem here is about this model: a finite AND/OR tree whose leaves are lemmas.
Nothing here shows that an estimate is right. Sections 5, 6 and 9 say exactly what
is assumed about estimates, and the `example`s marked "fails" are counterexamples.

Contents
 1. Status and the AND/OR backup (three values)
 2. The tree, its value, and what a later step can change
 3. Proof and disproof numbers: least work to prove or to refute
 4. Selection and pruning
 5. Chance bounds without independence (Fréchet), and why the product fails
 6. The adversary: what surviving an attack does to an estimate
 7. Closed work against live work
 8. Scoring estimates (Brier)
 9. The Erdős 1084 run, replayed
-/

namespace CentiLean

/-! ## 1. Status and the AND/OR backup -/

/-- What is known about a goal. `unknown` is an open lemma. -/
inductive Status where
  | refuted | unknown | proved
  deriving DecidableEq, Repr

namespace Status

def rank : Status → Nat
  | refuted => 0 | unknown => 1 | proved => 2

instance : LE Status := ⟨fun a b => a.rank ≤ b.rank⟩
instance (a b : Status) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.rank ≤ b.rank))

/-- A plan needs all of its lemmas. -/
def and : Status → Status → Status
  | refuted, _ => refuted
  | _, refuted => refuted
  | proved, proved => proved
  | _, _ => unknown

/-- A goal needs one of its plans. -/
def or : Status → Status → Status
  | proved, _ => proved
  | _, proved => proved
  | refuted, refuted => refuted
  | _, _ => unknown

/-- AND is the minimum and OR is the maximum: minimax on three values. -/
theorem rank_and (a b : Status) : (a.and b).rank = min a.rank b.rank := by
  cases a <;> cases b <;> decide

theorem rank_or (a b : Status) : (a.or b).rank = max a.rank b.rank := by
  cases a <;> cases b <;> decide

theorem le_def (a b : Status) : a ≤ b ↔ a.rank ≤ b.rank := Iff.rfl

/-- The backup rules are monotone: better children never give a worse parent. -/
theorem and_mono {a a' b b' : Status} (ha : a ≤ a') (hb : b ≤ b') : a.and b ≤ a'.and b' := by
  rw [le_def] at *; rw [rank_and, rank_and]; omega

theorem or_mono {a a' b b' : Status} (ha : a ≤ a') (hb : b ≤ b') : a.or b ≤ a'.or b' := by
  rw [le_def] at *; rw [rank_or, rank_or]; omega

/-- A refuted lemma refutes the plan, whatever the other lemmas are. -/
theorem and_refuted_left (b : Status) : refuted.and b = refuted := rfl
theorem and_refuted_right (a : Status) : a.and refuted = refuted := by cases a <;> rfl

/-- A proved plan proves the goal, whatever the other plans are. -/
theorem or_proved_left (b : Status) : proved.or b = proved := rfl
theorem or_proved_right (a : Status) : a.or proved = proved := by cases a <;> rfl

theorem and_proved_iff (a b : Status) : a.and b = proved ↔ a = proved ∧ b = proved := by
  cases a <;> cases b <;> decide
theorem and_refuted_iff (a b : Status) : a.and b = refuted ↔ a = refuted ∨ b = refuted := by
  cases a <;> cases b <;> decide
theorem or_proved_iff (a b : Status) : a.or b = proved ↔ a = proved ∨ b = proved := by
  cases a <;> cases b <;> decide
theorem or_refuted_iff (a b : Status) : a.or b = refuted ↔ a = refuted ∧ b = refuted := by
  cases a <;> cases b <;> decide

end Status

/-! ## 2. The tree -/

/-- A search state. `todo i` is open lemma number `i`. `all` is a plan (AND),
`any` is a choice between plans (OR). Wider nodes are nested binary ones. -/
inductive Tree where
  | closed : Tree
  | dead : Tree
  | todo (i : Nat) : Tree
  | all (a b : Tree) : Tree
  | any (a b : Tree) : Tree
  deriving Repr

open Tree Status

def val : Tree → Status
  | .closed => proved
  | .dead => refuted
  | .todo _ => unknown
  | .all a b => (val a).and (val b)
  | .any a b => (val a).or (val b)

/-- One step of search: every open lemma `i` is replaced by `σ i`. Closing a lemma,
refuting it, splitting it into a sub-plan and leaving it alone are all of this form. -/
def subst (σ : Nat → Tree) : Tree → Tree
  | .closed => .closed
  | .dead => .dead
  | .todo i => σ i
  | .all a b => .all (subst σ a) (subst σ b)
  | .any a b => .any (subst σ a) (subst σ b)

/-- A refuted AND child refutes the plan. -/
theorem all_refuted_left {a : Tree} (b : Tree) (h : val a = refuted) : val (.all a b) = refuted := by
  simp [val, h, Status.and_refuted_left]
theorem all_refuted_right (a : Tree) {b : Tree} (h : val b = refuted) : val (.all a b) = refuted := by
  simp [val, h, Status.and_refuted_right]

/-- A proved OR child proves the goal. -/
theorem any_proved_left {a : Tree} (b : Tree) (h : val a = proved) : val (.any a b) = proved := by
  simp [val, h, Status.or_proved_left]
theorem any_proved_right (a : Tree) {b : Tree} (h : val b = proved) : val (.any a b) = proved := by
  simp [val, h, Status.or_proved_right]

/-- Monotone for whole trees: if every lemma does at least as well under `τ` as under `σ`,
so does the goal. -/
theorem val_mono (σ τ : Nat → Tree) (h : ∀ i, val (σ i) ≤ val (τ i)) :
    ∀ t : Tree, val (subst σ t) ≤ val (subst τ t)
  | .closed => Nat.le_refl _
  | .dead => Nat.le_refl _
  | .todo i => h i
  | .all a b => Status.and_mono (val_mono σ τ h a) (val_mono σ τ h b)
  | .any a b => Status.or_mono (val_mono σ τ h a) (val_mono σ τ h b)

/-- A proved goal stays proved whatever happens to the lemmas that are still open.
This is the cut-off: once one plan is proved, its siblings need no more work. -/
theorem proved_stable (σ : Nat → Tree) : ∀ t : Tree, val t = proved → val (subst σ t) = proved
  | .closed, _ => rfl
  | .dead, h => by simp [val] at h
  | .todo _, h => by simp [val] at h
  | .all a b, h => by
      simp only [val, Status.and_proved_iff] at h
      simp [subst, val, proved_stable σ a h.1, proved_stable σ b h.2, Status.and]
  | .any a b, h => by
      simp only [val, Status.or_proved_iff] at h
      simp only [subst, val, Status.or_proved_iff]
      exact h.elim (fun h => .inl (proved_stable σ a h)) (fun h => .inr (proved_stable σ b h))

/-- A refuted goal stays refuted: no later work rescues a plan with a false lemma. -/
theorem refuted_stable (σ : Nat → Tree) : ∀ t : Tree, val t = refuted → val (subst σ t) = refuted
  | .closed, h => by simp [val] at h
  | .dead, _ => rfl
  | .todo _, h => by simp [val] at h
  | .all a b, h => by
      simp only [val, Status.and_refuted_iff] at h
      simp only [subst, val, Status.and_refuted_iff]
      exact h.elim (fun h => .inl (refuted_stable σ a h)) (fun h => .inr (refuted_stable σ b h))
  | .any a b, h => by
      simp only [val, Status.or_refuted_iff] at h
      simp [subst, val, refuted_stable σ a h.1, refuted_stable σ b h.2, Status.or]

/-! ## 3. Proof and disproof numbers -/

/-- An amount of work, or `inf` when no amount is enough. -/
inductive Cost where
  | fin (n : Nat) | inf
  deriving DecidableEq, Repr

namespace Cost

def add : Cost → Cost → Cost
  | fin a, fin b => fin (a + b)
  | _, _ => inf

def min : Cost → Cost → Cost
  | fin a, fin b => fin (Nat.min a b)
  | fin a, inf => fin a
  | inf, c => c

def le : Cost → Cost → Prop
  | _, inf => True
  | inf, fin _ => False
  | fin a, fin b => a ≤ b

instance : (a b : Cost) → Decidable (le a b)
  | fin _, inf => isTrue trivial
  | inf, inf => isTrue trivial
  | inf, fin _ => isFalse id
  | fin a, fin b => inferInstanceAs (Decidable (a ≤ b))

theorem le_refl (a : Cost) : le a a := by cases a <;> simp [le]

theorem add_mono {a a' b b' : Cost} (ha : le a a') (hb : le b b') : le (add a b) (add a' b') := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all [le, add] <;> omega

theorem min_mono {a a' b b' : Cost} (ha : le a a') (hb : le b b') : le (min a b) (min a' b') := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all [le, min, Nat.min_def] <;>
    (try split) <;> (try split) <;> omega

end Cost

open Cost

/-- Proof number: the least total weight of open lemmas that, once proved, prove the goal.
`w i` is the estimated work to prove lemma `i`. With `w = fun _ => 1` it counts lemmas. -/
def pn (w : Nat → Nat) : Tree → Cost
  | .closed => fin 0
  | .dead => inf
  | .todo i => fin (w i)
  | .all a b => (pn w a).add (pn w b)
  | .any a b => (pn w a).min (pn w b)

/-- Disproof number: the least total weight of open lemmas that, once refuted, refute the
goal. `r i` is the estimated work to refute lemma `i`. -/
def dn (r : Nat → Nat) : Tree → Cost
  | .closed => inf
  | .dead => fin 0
  | .todo i => fin (r i)
  | .all a b => (dn r a).min (dn r b)
  | .any a b => (dn r a).add (dn r b)

/-- A way to finish: which open lemmas to prove, and what that costs in total. -/
inductive Proves (w : Nat → Nat) : Tree → Nat → Prop where
  | closed : Proves w .closed 0
  | todo (i : Nat) : Proves w (.todo i) (w i)
  | all {a b : Tree} {m n : Nat} : Proves w a m → Proves w b n → Proves w (.all a b) (m + n)
  | anyL {a : Tree} (b : Tree) {m : Nat} : Proves w a m → Proves w (.any a b) m
  | anyR (a : Tree) {b : Tree} {n : Nat} : Proves w b n → Proves w (.any a b) n

/-- A way to lose: which open lemmas would have to be false. -/
inductive Refutes (r : Nat → Nat) : Tree → Nat → Prop where
  | dead : Refutes r .dead 0
  | todo (i : Nat) : Refutes r (.todo i) (r i)
  | any {a b : Tree} {m n : Nat} : Refutes r a m → Refutes r b n → Refutes r (.any a b) (m + n)
  | allL {a : Tree} (b : Tree) {m : Nat} : Refutes r a m → Refutes r (.all a b) m
  | allR (a : Tree) {b : Tree} {n : Nat} : Refutes r b n → Refutes r (.all a b) n

/-- Sound: no way to finish costs less than the proof number. -/
theorem pn_sound (w : Nat → Nat) {t : Tree} {m : Nat} (h : Proves w t m) : (pn w t).le (fin m) := by
  induction h with
  | closed => simp [pn, Cost.le]
  | todo i => simp [pn, Cost.le]
  | all _ _ iha ihb => exact Cost.add_mono iha ihb
  | @anyL a b m _ ih =>
      simp only [pn]
      cases hb : pn w b with
      | inf => cases ha : pn w a <;> simp_all [Cost.min, Cost.le]
      | fin y => cases ha : pn w a <;> simp_all [Cost.min, Cost.le, Nat.min_def]; split <;> omega
  | @anyR a b n _ ih =>
      simp only [pn]
      cases ha : pn w a with
      | inf => cases hb : pn w b <;> simp_all [Cost.min, Cost.le]
      | fin x => cases hb : pn w b <;> simp_all [Cost.min, Cost.le, Nat.min_def]; split <;> omega

/-- Tight in a tree: when the proof number is finite, some way to finish costs exactly that. -/
theorem pn_attained (w : Nat → Nat) : ∀ (t : Tree) (k : Nat), pn w t = fin k → Proves w t k
  | .closed, k, h => by simp [pn] at h; subst h; exact .closed
  | .dead, _, h => by simp [pn] at h
  | .todo i, k, h => by simp [pn] at h; subst h; exact .todo i
  | .all a b, k, h => by
      simp only [pn] at h
      cases ha : pn w a with
      | inf => simp [ha, Cost.add] at h
      | fin x =>
        cases hb : pn w b with
        | inf => simp [ha, hb, Cost.add] at h
        | fin y =>
          simp [ha, hb, Cost.add] at h; subst h
          exact .all (pn_attained w a x ha) (pn_attained w b y hb)
  | .any a b, k, h => by
      simp only [pn] at h
      cases ha : pn w a with
      | inf =>
        simp [ha, Cost.min] at h
        exact .anyR a (pn_attained w b k h)
      | fin x =>
        cases hb : pn w b with
        | inf =>
          simp [ha, hb, Cost.min] at h; subst h
          exact .anyL b (pn_attained w a x ha)
        | fin y =>
          simp [ha, hb, Cost.min, Nat.min_def] at h
          by_cases hxy : x ≤ y
          · simp [hxy] at h; subst h; exact .anyL b (pn_attained w a x ha)
          · simp [hxy] at h; subst h; exact .anyR a (pn_attained w b y hb)

/-- Sound: no way to lose needs fewer refutations than the disproof number. -/
theorem dn_sound (r : Nat → Nat) {t : Tree} {m : Nat} (h : Refutes r t m) : (dn r t).le (fin m) := by
  induction h with
  | dead => simp [dn, Cost.le]
  | todo i => simp [dn, Cost.le]
  | any _ _ iha ihb => exact Cost.add_mono iha ihb
  | @allL a b m _ ih =>
      simp only [dn]
      cases hb : dn r b with
      | inf => cases ha : dn r a <;> simp_all [Cost.min, Cost.le]
      | fin y => cases ha : dn r a <;> simp_all [Cost.min, Cost.le, Nat.min_def]; split <;> omega
  | @allR a b n _ ih =>
      simp only [dn]
      cases ha : dn r a with
      | inf => cases hb : dn r b <;> simp_all [Cost.min, Cost.le]
      | fin x => cases hb : dn r b <;> simp_all [Cost.min, Cost.le, Nat.min_def]; split <;> omega

theorem dn_attained (r : Nat → Nat) : ∀ (t : Tree) (k : Nat), dn r t = fin k → Refutes r t k
  | .dead, k, h => by simp [dn] at h; subst h; exact .dead
  | .closed, _, h => by simp [dn] at h
  | .todo i, k, h => by simp [dn] at h; subst h; exact .todo i
  | .any a b, k, h => by
      simp only [dn] at h
      cases ha : dn r a with
      | inf => simp [ha, Cost.add] at h
      | fin x =>
        cases hb : dn r b with
        | inf => simp [ha, hb, Cost.add] at h
        | fin y =>
          simp [ha, hb, Cost.add] at h; subst h
          exact .any (dn_attained r a x ha) (dn_attained r b y hb)
  | .all a b, k, h => by
      simp only [dn] at h
      cases ha : dn r a with
      | inf =>
        simp [ha, Cost.min] at h
        exact .allR a (dn_attained r b k h)
      | fin x =>
        cases hb : dn r b with
        | inf =>
          simp [ha, hb, Cost.min] at h; subst h
          exact .allL b (dn_attained r a x ha)
        | fin y =>
          simp [ha, hb, Cost.min, Nat.min_def] at h
          by_cases hxy : x ≤ y
          · simp [hxy] at h; subst h; exact .allL b (dn_attained r a x ha)
          · simp [hxy] at h; subst h; exact .allR a (dn_attained r b y hb)

/-- No amount of work proves the goal exactly when it is already refuted. -/
theorem pn_inf_iff (w : Nat → Nat) : ∀ t : Tree, pn w t = inf ↔ val t = refuted
  | .closed => by simp [pn, val]
  | .dead => by simp [pn, val]
  | .todo _ => by simp [pn, val]
  | .all a b => by
      simp only [pn, val, Status.and_refuted_iff, ← pn_inf_iff w a, ← pn_inf_iff w b]
      cases pn w a <;> cases pn w b <;> simp [Cost.add]
  | .any a b => by
      simp only [pn, val, Status.or_refuted_iff, ← pn_inf_iff w a, ← pn_inf_iff w b]
      cases pn w a <;> cases pn w b <;> simp [Cost.min]

/-- No refutation is possible exactly when the goal is already proved. -/
theorem dn_inf_iff (r : Nat → Nat) : ∀ t : Tree, dn r t = inf ↔ val t = proved
  | .closed => by simp [dn, val]
  | .dead => by simp [dn, val]
  | .todo _ => by simp [dn, val]
  | .all a b => by
      simp only [dn, val, Status.and_proved_iff, ← dn_inf_iff r a, ← dn_inf_iff r b]
      cases dn r a <;> cases dn r b <;> simp [Cost.min]
  | .any a b => by
      simp only [dn, val, Status.or_proved_iff, ← dn_inf_iff r a, ← dn_inf_iff r b]
      cases dn r a <;> cases dn r b <;> simp [Cost.add]

/-- If every open lemma costs something, nothing is left to do exactly when the goal is proved. -/
theorem pn_zero_iff (w : Nat → Nat) (hw : ∀ i, 0 < w i) : ∀ t : Tree, pn w t = fin 0 ↔ val t = proved
  | .closed => by simp [pn, val]
  | .dead => by simp [pn, val]
  | .todo i => by have := hw i; simp [pn, val]; omega
  | .all a b => by
      simp only [pn, val, Status.and_proved_iff, ← pn_zero_iff w hw a, ← pn_zero_iff w hw b]
      cases pn w a <;> cases pn w b <;> simp [Cost.add]
  | .any a b => by
      simp only [pn, val, Status.or_proved_iff, ← pn_zero_iff w hw a, ← pn_zero_iff w hw b]
      cases pn w a <;> cases pn w b <;> simp [Cost.min, Nat.min_def] <;> (try split) <;> omega

/-- Monotone in the estimates: raising a lemma's estimated work never lowers the proof number. -/
theorem pn_mono {w w' : Nat → Nat} (h : ∀ i, w i ≤ w' i) : ∀ t : Tree, (pn w t).le (pn w' t)
  | .closed => by simp [pn, Cost.le]
  | .dead => by simp [pn, Cost.le]
  | .todo i => by simpa [pn, Cost.le] using h i
  | .all a b => Cost.add_mono (pn_mono h a) (pn_mono h b)
  | .any a b => Cost.min_mono (pn_mono h a) (pn_mono h b)

theorem dn_mono {r r' : Nat → Nat} (h : ∀ i, r i ≤ r' i) : ∀ t : Tree, (dn r t).le (dn r' t)
  | .closed => by simp [dn, Cost.le]
  | .dead => by simp [dn, Cost.le]
  | .todo i => by simpa [dn, Cost.le] using h i
  | .all a b => Cost.min_mono (dn_mono h a) (dn_mono h b)
  | .any a b => Cost.add_mono (dn_mono h a) (dn_mono h b)

theorem Cost.le_trans {a b c : Cost} (h1 : a.le b) (h2 : b.le c) : a.le c := by
  cases a <;> cases b <;> cases c <;> simp_all [Cost.le] <;> omega

/-- **Budget pruning is sound when estimates never overstate.** Let `w` be the estimates and
`w'` the real costs, with `w ≤ w'`. If the goal can really be finished for `m ≤ B`, the
estimated proof number is at most `B`. So dropping a branch whose proof number exceeds the
budget never drops a branch that could have been finished within it. -/
theorem prune_sound {w w' : Nat → Nat} (h : ∀ i, w i ≤ w' i) {t : Tree} {m B : Nat}
    (hp : Proves w' t m) (hm : m ≤ B) : (pn w t).le (fin B) :=
  Cost.le_trans (Cost.le_trans (pn_mono h t) (pn_sound w' hp)) (by simpa [Cost.le] using hm)

/-- Fails without that assumption: an estimate of 9 for a lemma that really costs 1 prunes,
at budget 5, a branch that one unit of work would have finished. -/
example : ¬ (pn (fun _ => 9) (.todo 0)).le (fin 5) ∧ Proves (fun _ => 1) (.todo 0) 1 :=
  ⟨by decide, .todo 0⟩

def unit : Nat → Nat := fun _ => 1

def todoIds : Tree → List Nat
  | .closed => []
  | .dead => []
  | .todo i => [i]
  | .all a b => todoIds a ++ todoIds b
  | .any a b => todoIds a ++ todoIds b

/-- Fails for shared lemmas: the proof number counts a lemma once per use. Here one lemma
(number 7) is used twice. Proving that single lemma proves the goal, and the proof number is 2.
So in a graph the number is an upper estimate of the least work, not a bound from below. -/
def shared : Tree := .all (.todo 7) (.todo 7)
example : pn unit shared = fin 2 ∧ (todoIds shared).eraseDups.length = 1 ∧
    val (subst (fun _ => .closed) shared) = proved := by decide

/-- The same for refutation: one false lemma kills both plans that use it; the disproof
number says two refutations are needed. Two plans that share a lemma are not two chances. -/
def sharedPlans : Tree := .any (.all (.todo 7) (.todo 1)) (.all (.todo 7) (.todo 2))
example : dn unit sharedPlans = fin 2 ∧
    val (subst (fun i => if i = 7 then .dead else .todo i) sharedPlans) = refuted := by decide

/-! ## 4. Selection and pruning -/

/-- Which open lemma to work on. In a plan (AND) take the lemma that is cheapest to refute:
if the plan is going to die, find out early. In a choice (OR) take the plan that is cheapest
to prove. This is the "most-proving node" of proof-number search. -/
def select (w r : Nat → Nat) : Tree → Option Nat
  | .closed => none
  | .dead => none
  | .todo i => some i
  | .all a b =>
      if val a = unknown ∧ (val b ≠ unknown ∨ (dn r a).le (dn r b)) then select w r a
      else select w r b
  | .any a b =>
      if val a = unknown ∧ (val b ≠ unknown ∨ (pn w a).le (pn w b)) then select w r a
      else select w r b

/-- While the goal is undecided, selection always names an open lemma of the tree. -/
theorem select_some (w r : Nat → Nat) :
    ∀ t : Tree, val t = unknown → ∃ i, select w r t = some i ∧ i ∈ todoIds t
  | .closed, h => by simp [val] at h
  | .dead, h => by simp [val] at h
  | .todo i, _ => ⟨i, rfl, by simp [todoIds]⟩
  | .all a b, h => by
      simp only [select]
      split
      · next hc =>
        obtain ⟨i, hi, hm⟩ := select_some w r a hc.1
        exact ⟨i, hi, by simp [todoIds, hm]⟩
      · next hc =>
        have hb : val b = unknown := by
          simp only [val] at h
          revert h hc
          cases val a <;> cases val b <;> simp [Status.and]
        obtain ⟨i, hi, hm⟩ := select_some w r b hb
        exact ⟨i, hi, by simp [todoIds, hm]⟩
  | .any a b, h => by
      simp only [select]
      split
      · next hc =>
        obtain ⟨i, hi, hm⟩ := select_some w r a hc.1
        exact ⟨i, hi, by simp [todoIds, hm]⟩
      · next hc =>
        have hb : val b = unknown := by
          simp only [val] at h
          revert h hc
          cases val a <;> cases val b <;> simp [Status.or]
        obtain ⟨i, hi, hm⟩ := select_some w r b hb
        exact ⟨i, hi, by simp [todoIds, hm]⟩

/-- The branch the rule calls best: the least key, the first one on a tie. -/
def best {α : Type} (key : α → Nat) : List α → Option α
  | [] => none
  | x :: xs =>
    match best key xs with
    | none => some x
    | some y => if key y < key x then some y else some x

theorem best_mem {α : Type} (key : α → Nat) : ∀ (l : List α) (x : α), best key l = some x → x ∈ l
  | [], _, h => by simp [best] at h
  | z :: zs, x, h => by
      simp only [best] at h
      cases hb : best key zs with
      | none => simp [hb] at h; simp [h]
      | some y =>
        simp only [hb] at h
        split at h
        · simp at h; subst h; simp [best_mem key zs y hb]
        · simp at h; simp [h]

theorem best_le {α : Type} (key : α → Nat) :
    ∀ (l : List α) (x : α), best key l = some x → ∀ y ∈ l, key x ≤ key y
  | [], _, h => by simp [best] at h
  | z :: zs, x, h => by
      intro y hy
      simp only [best] at h
      cases hb : best key zs with
      | none =>
        have hz : zs = [] := by
          cases zs with
          | nil => rfl
          | cons u us =>
            simp only [best] at hb
            cases h2 : best key us <;> simp [h2] at hb
            split at hb <;> simp at hb
        simp [hb] at h; subst h; subst hz
        simp at hy; subst hy; exact Nat.le_refl _
      | some b =>
        simp only [hb] at h
        have ih := best_le key zs b hb
        split at h
        · next hlt =>
          simp at h; subst h
          rcases List.mem_cons.mp hy with rfl | hy'
          · omega
          · exact ih y hy'
        · next hge =>
          simp at h; subst h
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact Nat.le_refl _
          · have := ih y hy'; omega

/-- The stopping rule: keep the branches whose key is within the budget. -/
def kept {α : Type} (key : α → Nat) (B : Nat) (l : List α) : List α :=
  l.filter (fun x => decide (key x ≤ B))

/-- Every pruned branch is ranked strictly worse than every kept one. -/
theorem pruned_is_worse {α : Type} (key : α → Nat) (B : Nat) (l : List α) (x y : α)
    (hx : x ∈ l) (hpruned : x ∉ kept key B l) (hy : y ∈ kept key B l) : key y < key x := by
  simp [kept] at hpruned hy
  have := hpruned hx
  omega

/-- If anything survives pruning, the branch the rule calls best survives. -/
theorem prune_keeps_best {α : Type} (key : α → Nat) (B : Nat) (l : List α) (x y : α)
    (hbest : best key l = some x) (hy : y ∈ kept key B l) : x ∈ kept key B l := by
  simp [kept] at hy ⊢
  have := best_le key l x hbest y hy.1
  exact ⟨best_mem key l x hbest, by omega⟩

/-- Fails when the rule ranks by one number and prunes by another. Branches are
(chance in percent, effort). Ranking by highest chance prefers the first; pruning by effort
at budget 5 discards it and keeps the second. -/
example :
    let l : List (Nat × Nat) := [(90, 8), (40, 3)]
    best (fun b => 100 - b.1) l = some (90, 8) ∧ kept (fun b => b.2) 5 l = [(40, 3)] := by decide

/-! ## 5. Chance bounds without independence -/

def count {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + count p xs

theorem count_le_length {α : Type} (p : α → Bool) : ∀ l : List α, count p l ≤ l.length
  | [] => Nat.le_refl _
  | x :: xs => by have := count_le_length p xs; simp only [count, List.length]; split <;> omega

theorem count_and_le_left {α : Type} (p q : α → Bool) :
    ∀ l : List α, count (fun x => p x && q x) l ≤ count p l
  | [] => Nat.le_refl _
  | x :: xs => by
      have := count_and_le_left p q xs
      simp only [count]
      by_cases hp : p x = true <;> by_cases hq : q x = true <;> simp [hp, hq] <;> omega

theorem count_and_le_right {α : Type} (p q : α → Bool) :
    ∀ l : List α, count (fun x => p x && q x) l ≤ count q l
  | [] => Nat.le_refl _
  | x :: xs => by
      have := count_and_le_right p q xs
      simp only [count]
      by_cases hp : p x = true <;> by_cases hq : q x = true <;> simp [hp, hq] <;> omega

theorem count_true {α : Type} : ∀ l : List α, count (fun _ => true) l = l.length
  | [] => rfl
  | _ :: xs => by simp [count, count_true xs]; omega

theorem count_false {α : Type} : ∀ l : List α, count (fun _ => false) l = 0
  | [] => rfl
  | _ :: xs => by simp [count, count_false xs]

/-- Inclusion and exclusion. -/
theorem count_incl_excl {α : Type} (p q : α → Bool) :
    ∀ l : List α, count p l + count q l = count (fun x => p x && q x) l + count (fun x => p x || q x) l
  | [] => rfl
  | x :: xs => by
      have := count_incl_excl p q xs
      simp only [count]
      by_cases hp : p x = true <;> by_cases hq : q x = true <;> simp [hp, hq] <;> omega

/-- A world says, for each open lemma, whether it will turn out provable. A list of worlds is
a probability space with equal weights; repeat a world to give it more weight. -/
abbrev World := Nat → Bool

def holds (ω : World) : Tree → Bool
  | .closed => true
  | .dead => false
  | .todo i => ω i
  | .all a b => holds ω a && holds ω b
  | .any a b => holds ω a || holds ω b

/-- In how many worlds the goal gets proved. The chance is `freq Ω t / Ω.length`. -/
def freq (Ω : List World) (t : Tree) : Nat := count (fun ω => holds ω t) Ω

/-- Lower bound from lower bounds `l i` on each lemma, out of `N` worlds. -/
def lo (N : Nat) (l : Nat → Nat) : Tree → Nat
  | .closed => N
  | .dead => 0
  | .todo i => l i
  | .all a b => lo N l a + lo N l b - N
  | .any a b => max (lo N l a) (lo N l b)

/-- Upper bound from upper bounds `h i` on each lemma. -/
def hi (N : Nat) (h : Nat → Nat) : Tree → Nat
  | .closed => N
  | .dead => 0
  | .todo i => h i
  | .all a b => min (hi N h a) (hi N h b)
  | .any a b => min N (hi N h a + hi N h b)

/-- **Sound for every dependence between lemmas.** If each lemma's chance lies in its
interval, the goal's chance lies in the backed-up interval, in every probability space.
The hypothesis is the part no theorem supplies: that the lemma estimates are right. -/
theorem interval_sound (Ω : List World) (l h : Nat → Nat)
    (hl : ∀ i, l i ≤ freq Ω (.todo i)) (hh : ∀ i, freq Ω (.todo i) ≤ h i) :
    ∀ t : Tree, lo Ω.length l t ≤ freq Ω t ∧ freq Ω t ≤ hi Ω.length h t
  | .closed => by
      have : freq Ω .closed = Ω.length := count_true Ω
      simp [lo, hi, this]
  | .dead => by
      have : freq Ω .dead = 0 := count_false Ω
      simp [lo, hi, this]
  | .todo i => ⟨hl i, hh i⟩
  | .all a b => by
      have ⟨la, ha⟩ := interval_sound Ω l h hl hh a
      have ⟨lb, hb⟩ := interval_sound Ω l h hl hh b
      have h1 := count_and_le_left (fun ω => holds ω a) (fun ω => holds ω b) Ω
      have h2 := count_and_le_right (fun ω => holds ω a) (fun ω => holds ω b) Ω
      have h3 := count_incl_excl (fun ω => holds ω a) (fun ω => holds ω b) Ω
      have h4 := count_le_length (fun ω => holds ω a || holds ω b) Ω
      simp only [freq, lo, hi, holds] at *
      refine ⟨by omega, by rw [Nat.le_min]; omega⟩
  | .any a b => by
      have ⟨la, ha⟩ := interval_sound Ω l h hl hh a
      have ⟨lb, hb⟩ := interval_sound Ω l h hl hh b
      have h1 := count_and_le_left (fun ω => holds ω a) (fun ω => holds ω b) Ω
      have h2 := count_and_le_right (fun ω => holds ω a) (fun ω => holds ω b) Ω
      have h3 := count_incl_excl (fun ω => holds ω a) (fun ω => holds ω b) Ω
      have h4 := count_le_length (fun ω => holds ω a || holds ω b) Ω
      simp only [freq, lo, hi, holds] at *
      refine ⟨by rw [Nat.max_le]; omega, by rw [Nat.le_min]; omega⟩

/-- The interval backup is monotone: tighter lemma bounds never loosen the goal's bounds. -/
theorem lo_mono (N : Nat) {l l' : Nat → Nat} (h : ∀ i, l i ≤ l' i) : ∀ t : Tree, lo N l t ≤ lo N l' t
  | .closed => Nat.le_refl _
  | .dead => Nat.le_refl _
  | .todo i => h i
  | .all a b => by have := lo_mono N h a; have := lo_mono N h b; simp only [lo]; omega
  | .any a b => by have := lo_mono N h a; have := lo_mono N h b; simp only [lo]; omega

theorem hi_mono (N : Nat) {h h' : Nat → Nat} (hh : ∀ i, h i ≤ h' i) : ∀ t : Tree, hi N h t ≤ hi N h' t
  | .closed => Nat.le_refl _
  | .dead => Nat.le_refl _
  | .todo i => hh i
  | .all a b => by have := hi_mono N hh a; have := hi_mono N hh b; simp only [hi]; omega
  | .any a b => by have := hi_mono N hh a; have := hi_mono N hh b; simp only [hi]; omega

/-- Four equally likely worlds. Lemmas 1 and 3 hold in the first two, lemma 2 in the last two.
Each lemma has chance 2/4. -/
def Ω4 : List World :=
  [fun i => i == 1 || i == 3, fun i => i == 1 || i == 3, fun i => i == 2, fun i => i == 2]

/-- **Multiplying fails.** The product rule says a plan of two such lemmas has chance
(2 × 2) / 4 = 1 world in 4. Lemmas 1 and 2 exclude each other: the plan has chance 0.
Lemmas 1 and 3 stand or fall together: the plan has chance 2 in 4. Both cases have the same
lemma chances, so no rule that reads only the lemma chances can give the plan's chance. -/
example : freq Ω4 (.todo 1) = 2 ∧ freq Ω4 (.todo 2) = 2 ∧ freq Ω4 (.todo 3) = 2 ∧
    freq Ω4 (.all (.todo 1) (.todo 2)) = 0 ∧ freq Ω4 (.all (.todo 1) (.todo 3)) = 2 ∧
    2 * 2 / 4 = 1 := by decide

/-- Both ends of the interval are reached, so it cannot be narrowed without knowing more. -/
example : lo 4 (fun _ => 2) (.all (.todo 1) (.todo 2)) = 0 ∧
    hi 4 (fun _ => 2) (.all (.todo 1) (.todo 2)) = 2 := by decide

def chain : Nat → Tree
  | 0 => .closed
  | n + 1 => .all (.todo n) (chain n)

/-- The price of honesty: ten lemmas at 90 % each guarantee nothing about the plan (the lower
bound is 0), while the product would announce 35 %. -/
example : lo 10 (fun _ => 9) (chain 10) = 0 ∧ hi 10 (fun _ => 9) (chain 10) = 9 := by decide

/-! ## 6. The adversary -/

/-- **Surviving a sound attack never lowers the chance that a lemma is true.** `good x` says
the lemma is true in world `x`; `hit x` says the attack finds a counterexample there. Sound
means a counterexample is found only where the lemma is false (Lean checks it). In cross
multiplied form: (true among all) ≤ (true among survivors). -/
theorem survive_not_lower {α : Type} (good hit : α → Bool) (sound : ∀ x, hit x = true → good x = false) :
    ∀ Ω : List α, count good Ω * count (fun x => !hit x) Ω ≤
      count (fun x => good x && !hit x) Ω * Ω.length := by
  intro Ω
  have e : count (fun x => good x && !hit x) Ω = count good Ω := by
    induction Ω with
    | nil => rfl
    | cons x xs ih =>
      simp only [count, ih]
      by_cases hh : hit x = true
      · simp [hh, sound x hh]
      · simp [hh]
  rw [e]
  exact Nat.mul_le_mul_left _ (count_le_length _ Ω)

/-- A hit is final: among worlds where the attack succeeds the lemma is never true. -/
theorem hit_refutes {α : Type} (good hit : α → Bool) (sound : ∀ x, hit x = true → good x = false) :
    ∀ Ω : List α, count (fun x => good x && hit x) Ω = 0
  | [] => rfl
  | x :: xs => by
      simp only [count, hit_refutes good hit sound xs]
      by_cases hh : hit x = true
      · simp [hh, sound x hh]
      · simp [hh]

/-- Ten worlds: the lemma is true in 6. An attack that finds 3 of the 4 false cases moves
the chance from 6/10 to 6/7. An attack that finds none moves nothing: 6/10 stays 6/10.
So "survived an attack" is evidence only as far as the attack could have succeeded. -/
example :
    let Ω := List.range 10
    let good : Nat → Bool := fun x => x < 6
    count good Ω = 6 ∧
    count (fun x => good x && !(decide (6 ≤ x ∧ x < 9))) Ω = 6 ∧
    count (fun x => !(decide (6 ≤ x ∧ x < 9))) Ω = 7 ∧
    count (fun x => good x && !false) Ω = 6 ∧ count (fun _ => !false) Ω = 10 := by decide

/-! ## 7. Closed work against live work -/

/-- Closed lemmas: what the ledger counts. -/
def closedN : Tree → Nat
  | .closed => 1
  | .dead => 0
  | .todo _ => 0
  | .all a b => closedN a + closedN b
  | .any a b => closedN a + closedN b

/-- Closed lemmas that sit in a plan which is not refuted. -/
def live : Tree → Nat
  | .closed => 1
  | .dead => 0
  | .todo _ => 0
  | .all a b => if val (.all a b) = refuted then 0 else live a + live b
  | .any a b => live a + live b

/-- No search step lowers closed work: not closing, refuting, splitting or replanning. -/
theorem closed_mono (σ : Nat → Tree) : ∀ t : Tree, closedN t ≤ closedN (subst σ t)
  | .closed => Nat.le_refl _
  | .dead => Nat.le_refl _
  | .todo _ => Nat.zero_le _
  | .all a b => by have := closed_mono σ a; have := closed_mono σ b; simp only [subst, closedN]; omega
  | .any a b => by have := closed_mono σ a; have := closed_mono σ b; simp only [subst, closedN]; omega

theorem live_le_closed : ∀ t : Tree, live t ≤ closedN t
  | .closed => Nat.le_refl _
  | .dead => Nat.le_refl _
  | .todo _ => Nat.le_refl _
  | .all a b => by
      have := live_le_closed a; have := live_le_closed b
      simp only [live, closedN]; split <;> omega
  | .any a b => by have := live_le_closed a; have := live_le_closed b; simp only [live, closedN]; omega

/-- The whole state. The tree is fact; the four functions are estimates. -/
structure State where
  tree : Tree
  work : Nat → Nat
  attack : Nat → Nat
  chanceLo : Nat → Nat
  chanceHi : Nat → Nat

def State.closed (s : State) : Nat := closedN s.tree
def State.verdict (s : State) : Status := val s.tree

/-- **Closed work and the verdict do not read the estimates.** Whatever the new estimates
are, both stay as they were. -/
theorem reestimate_keeps_facts (s : State) (w a l h : Nat → Nat) :
    let s' : State := { s with work := w, attack := a, chanceLo := l, chanceHi := h }
    s'.closed = s.closed ∧ s'.verdict = s.verdict := ⟨rfl, rfl⟩

/-- The "95 % done" trap, in small. Four lemmas of five are closed. The fifth is refuted.
Closed work stays 4; live work falls to 0; the plan is refuted. -/
def almost : Tree := .all (.all (.all (.all .closed .closed) .closed) .closed) (.todo 5)
example :
    let after := subst (fun _ => .dead) almost
    closedN almost = 4 ∧ live almost = 4 ∧ pn unit almost = fin 1 ∧ dn unit almost = fin 1 ∧
    closedN after = 4 ∧ live after = 0 ∧ val after = refuted ∧ pn unit after = inf := by decide

/-! ## 8. Scoring estimates -/

/-- **The Brier score is proper.** Of `n` forecasts made with the same stated chance `a/n`,
`k` came true. The total squared error is least when the stated chance is the real
frequency `k/n`: saying anything else costs `n (a − k)²` more (all scaled by `n²`). -/
theorem brier_proper (n k a : Int) (hn : 0 ≤ n) :
    k * (n - k) ^ 2 + (n - k) * k ^ 2 ≤ k * (n - a) ^ 2 + (n - k) * a ^ 2 := by
  have key : k * (n - a) ^ 2 + (n - k) * a ^ 2
      = k * (n - k) ^ 2 + (n - k) * k ^ 2 + n * ((a - k) * (a - k)) := by grind
  have sq : 0 ≤ (a - k) * (a - k) := by
    rcases Int.le_total 0 (a - k) with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have := Int.mul_nonneg hn sq
  omega

/-- Fails for the absolute error: with 7 of 10 true, saying "100 %" (a = 10) scores better
than the honest "70 %" (a = 7). A rule like this teaches an estimator to exaggerate. -/
example : (7 * (10 - 10) + (10 - 7) * 10 : Int) < 7 * (10 - 7) + (10 - 7) * 7 := by decide

/-- One run cannot tell calibration from overconfidence: after a single success, "100 %"
has a better Brier score (0) than "60 %" (16, on a scale of 10²). -/
example : ((10 - 10) ^ 2 : Int) < (10 - 6) ^ 2 := by decide

/-! ## 9. The Erdős 1084 run, replayed

Assumed: one plan was put into Lean (the four dropped ideas never became tree nodes), every
open lemma has weight 1 for proving and for refuting, and the glue is closed because the
skeleton compiled. The order follows the recorded finish times. -/

def plan5 (l1 l2 l3 l4 l5 : Tree) : Tree := .all (.all (.all (.all (.all .closed l1) l2) l3) l4) l5

def e0 : Tree := .todo 0                                              -- statement locked
def e1 : Tree := plan5 (.todo 1) (.todo 2) (.todo 3) (.todo 4) (.todo 5)  -- plan, 08:44:28
def e2 : Tree := plan5 (.todo 1) (.todo 2) .closed .closed (.todo 5)      -- lemmas 3, 4, 08:45:25
def e3 : Tree := plan5 (.todo 1) .closed .closed .closed .closed          -- lemmas 2, 5, 08:45:26
def e4 : Tree := plan5 .closed .closed .closed .closed .closed            -- lemma 1, 08:45:37

/-- (verdict, least lemmas to prove, least refutations to lose, closed lemmas incl. glue). -/
def row (t : Tree) : Status × Cost × Cost × Nat := (val t, pn unit t, dn unit t, closedN t)

example : row e0 = (unknown, fin 1, fin 1, 0) := by decide
example : row e1 = (unknown, fin 5, fin 1, 1) := by decide
example : row e2 = (unknown, fin 3, fin 1, 3) := by decide
example : row e3 = (unknown, fin 1, fin 1, 5) := by decide
example : row e4 = (proved, fin 0, inf, 6) := by decide

/-- The plan step is a search step, and so are the later ones. -/
example : subst (fun _ => e1) e0 = e1 := rfl

/-- What a refuted lemma 1 would have done at 08:45:26: verdict refuted, live work 0,
closed work still 5. It did not happen; this is the counterfactual the trail must be able
to show. -/
example :
    let bad := subst (fun _ => .dead) e3
    val bad = refuted ∧ live bad = 0 ∧ closedN bad = 5 ∧ pn unit bad = inf := by decide

/-- With lemma chances between 50 % and 100 % (out of 100 worlds), the plan at the plan step
is bounded only by 0 % and 100 %: the interval is honest and says nothing. -/
example : lo 100 (fun _ => 50) e1 = 0 ∧ hi 100 (fun _ => 100) e1 = 100 := by decide

end CentiLean

#print axioms CentiLean.Status.and_mono
#print axioms CentiLean.Status.or_mono
#print axioms CentiLean.all_refuted_left
#print axioms CentiLean.any_proved_left
#print axioms CentiLean.val_mono
#print axioms CentiLean.proved_stable
#print axioms CentiLean.refuted_stable
#print axioms CentiLean.pn_sound
#print axioms CentiLean.pn_attained
#print axioms CentiLean.dn_sound
#print axioms CentiLean.dn_attained
#print axioms CentiLean.pn_inf_iff
#print axioms CentiLean.dn_inf_iff
#print axioms CentiLean.pn_zero_iff
#print axioms CentiLean.pn_mono
#print axioms CentiLean.dn_mono
#print axioms CentiLean.prune_sound
#print axioms CentiLean.select_some
#print axioms CentiLean.pruned_is_worse
#print axioms CentiLean.prune_keeps_best
#print axioms CentiLean.interval_sound
#print axioms CentiLean.lo_mono
#print axioms CentiLean.hi_mono
#print axioms CentiLean.survive_not_lower
#print axioms CentiLean.hit_refutes
#print axioms CentiLean.closed_mono
#print axioms CentiLean.live_le_closed
#print axioms CentiLean.reestimate_keeps_facts
#print axioms CentiLean.brier_proper
