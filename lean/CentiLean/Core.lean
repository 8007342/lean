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
 9. The Erdős 1084 run, replayed (first version)

Second version, after the review (`centilean-review.md`):
10. What the review showed: its counterexamples, compiled
11. Lemmas by id, plans, and a goal that can be replanned
12. History in the state: effort, attempts, blunders, and run invariants
13. A fair choice of the next lemma; continue, replan or stop
14. The chance with a budget; the measured adversary
15. Four runs, replayed

Repairs after the second review (`centilean-review-v2.md`):
16. Multi-goal and nested DAG reachability, and suspect holding

Sections 1 to 9 are true of trees and are kept. Their `select`, `closedN`, `live`, `pn` and
`dn` are not what a reader is shown any more: see `View` in section 12.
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

/-- Superseded by `pick` (section 13): this rule never learns from a failed attempt
(`select_after_failure`). Which open lemma to work on. In a plan (AND) take the lemma that is cheapest to refute:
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

/-- Closed leaves of the tree. It counts a lemma once per plan that uses it (section 10,
`repaired`); `closedWork` (section 11) counts by id. -/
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

/-! # Second version: after the review

`openspec/changes/proof-provenance/centilean-review.md` attacked sections 1 to 9. Its
counterexamples are kept here as compiled examples (section 10). Sections 11 to 15 are the
repair: lemmas by id, a goal that can be replanned, history in the state, a fair choice of the
next lemma, and what a budget does to the chance. Sections 1 to 9 are unchanged and remain
true of trees; section 10 says what they do not give. -/

namespace CentiLean
open Tree Status Cost

/-! ## 10. What the review showed -/

def noAny : Tree → Bool
  | .any _ _ => false
  | .all a b => noAny a && noAny b
  | _ => true

/-- (Review F3.) With weight 1 the disproof number of every undecided single plan is 1.
It is a constant, not a reading. -/
theorem dn_single_plan : ∀ t, noAny t = true → val t = unknown → dn unit t = fin 1
  | .closed, _, h => by simp [val] at h
  | .dead, _, h => by simp [val] at h
  | .todo _, _, _ => rfl
  | .any _ _, h, _ => by simp [noAny] at h
  | .all a b, hn, h => by
      simp only [noAny, Bool.and_eq_true] at hn
      simp only [val] at h
      have iha := dn_single_plan a hn.1
      have ihb := dn_single_plan b hn.2
      have pa := dn_inf_iff unit a
      have pb := dn_inf_iff unit b
      simp only [dn]
      cases ha : val a <;> cases hb : val b <;> simp [ha, hb, Status.and] at h <;>
        simp_all [Cost.min]

/-- Every field of the first version at once. -/
def fields (l h : Nat → Nat) (t : Tree) : Status × Nat × Nat × Cost × Cost × Nat × Nat :=
  (val t, closedN t, live t, pn unit t, dn unit t, lo 100 l t, hi 100 h t)

def Ta : Tree := .all (.all .closed .closed) (.todo 1)
def Tb : Tree := .any .dead (.any .dead (.any .dead Ta))

/-- (F1.) Fails: a plan, and the same plan after three refuted plans, agree in every field. -/
example (l h : Nat → Nat) : fields l h Ta = fields l h Tb := by
  simp [fields, Ta, Tb, val, closedN, live, pn, dn, lo, hi, Status.and, Status.or, Cost.min,
    Cost.add, unit]

/-- (F4.) Fails as progress: "nothing done" and "4 of 5 closed" agree on verdict, `pn`, `dn`;
writing the plan raised `pn` from 1 to 5. -/
example : (val e0, pn unit e0, dn unit e0) = (val e3, pn unit e3, dn unit e3) ∧
    pn unit (subst (fun _ => e1) e0) = fin 5 := by decide

/-- (F4.) A worse state reads better: one open lemma of real cost 50 against three of cost 1. -/
def X : Tree := .all (.all (.all (.all .closed .closed) .closed) .closed) (.todo 1)
def Y : Tree := .all (.todo 2) (.all (.todo 3) (.todo 4))
example : pn unit X = fin 1 ∧ pn unit Y = fin 3 ∧
    pn (fun i => if i = 1 then 50 else 1) X = fin 50 := by decide

/-- (F4.) The plan that is "the theorem again" has `pn = 1` and wins the selection. -/
def lazy : Tree :=
  .any (.todo 99) (.all (.all (.all (.all .closed .closed) .closed) (.todo 4)) (.todo 5))
example : pn unit lazy = fin 1 ∧ select unit unit lazy = some 99 := by decide

/-- (F3.) Two plans with different ids give `dn = 2`; if lemma 3 is lemma 1 restated (`Ω4`)
the second plan adds no chance. No check on ids can see this. -/
example : dn unit (.any (.todo 1) (.todo 3)) = fin 2 ∧
    freq Ω4 (.any (.todo 1) (.todo 3)) = freq Ω4 (.todo 1) := by decide

theorem subst_todo : ∀ t : Tree, subst Tree.todo t = t
  | .closed => rfl
  | .dead => rfl
  | .todo _ => rfl
  | .all a b => by simp [subst, subst_todo a, subst_todo b]
  | .any a b => by simp [subst, subst_todo a, subst_todo b]

/-- (F1.) Fails: `select` of section 4 does not learn. A failed attempt leaves the tree as it
was, so the same lemma is named again. -/
theorem select_after_failure (w r : Nat → Nat) (t : Tree) :
    select w r (subst Tree.todo t) = select w r t := by rw [subst_todo]

/-- (F1.) Starvation: the plan with two open lemmas is never tried. -/
def starve : Tree := .any (.all (.all .closed .closed) (.todo 1)) (.all (.todo 2) (.todo 3))
example : select unit unit starve = some 1 ∧
    select unit unit (subst Tree.todo (subst Tree.todo starve)) = some 1 := by decide

/-- (F2.) Fails: in the tree model a refuted plan at the root can never be replanned. -/
example (σ : Nat → Tree) : val (subst σ (subst (fun _ => .dead) e3)) = refuted :=
  refuted_stable σ _ (by decide)

/-- (F2.) Fails: `closedN` counts a reused lemma once per plan. A repaired plan that reuses
the four closed lemmas and the glue reads 10, with 5 distinct pieces. -/
def repaired : Tree :=
  .any (subst (fun _ => .dead) e3) (plan5 (.todo 6) .closed .closed .closed .closed)
example : closedN e3 = 5 ∧ closedN repaired = 10 := by decide

/-- (F5.) `holds` has no budget and no order of work: here a proof exists in the world `ω`,
and `select` works on a lemma that is unprovable there, before and after a failure. -/
example :
    let ω : World := fun i => i == 2
    let t : Tree := .any (.todo 1) (.todo 2)
    holds ω t = true ∧ ω 1 = false ∧ select unit unit t = some 1 ∧
    select unit unit (subst Tree.todo t) = some 1 := by decide

/-- (F5.) With one stated chance per class, nothing scores strictly better than the class's
own base rate. The first version's third condition for showing a chance could never be met. -/
theorem never_beats_base_rate (n k a : Int) (hn : 0 ≤ n) :
    ¬ (k * (n - a) ^ 2 + (n - k) * a ^ 2 < k * (n - k) ^ 2 + (n - k) * k ^ 2) :=
  Int.not_lt.mpr (brier_proper n k a hn)

/-- (F5.) The first version said a survived attack of power one half "adds 100 cL". Ten runs:
3 end checked, 3 have a true lemma and spend the budget, 4 have a false lemma. The attack
doubles the odds that the lemma is true (6:4 to 6:2). The odds of a checked run, which is
what cL is defined on, go from 3:7 to 3:5. That is not a doubling. -/
example :
    let Ω := List.range 10
    let win : Nat → Bool := fun x => x < 3
    let good : Nat → Bool := fun x => x < 6
    let hit : Nat → Bool := fun x => decide (6 ≤ x ∧ x < 8)
    (∀ x ∈ Ω, hit x = true → good x = false) ∧
    count good Ω = 6 ∧ count (fun x => good x && !hit x) Ω = 6 ∧
    count (fun x => !good x && !hit x) Ω = 2 ∧
    count win Ω = 3 ∧ count (fun x => win x && !hit x) Ω = 3 ∧
    count (fun x => !win x && !hit x) Ω = 5 ∧ 3 * 7 ≠ 2 * (3 * 5) := by decide

/-- (F5.) Thirteen lemmas, the size of the Erdős 269 plan, at 92 % each: lower bound 0. -/
example : lo 100 (fun _ => 92) (chain 13) = 0 ∧ lo 100 (fun _ => 93) (chain 13) = 9 := by decide

/-- (F6.) `pruned_is_worse` holds for every key, a constant one included. It says the rule is
consistent with itself, not that the key is a good one. -/
example (l : List Nat) (x y : Nat) (hx : x ∈ l) (hp : x ∉ kept (fun _ => 0) 0 l)
    (hy : y ∈ kept (fun _ => 0) 0 l) : False := by
  have := pruned_is_worse (fun _ => 0) 0 l x y hx hp hy; omega

/-! ## 11. Lemmas by id, plans, and a goal that can be replanned -/

/-- What is known about one lemma. `suspect`: a counterexample was computed and Lean has
not confirmed it. -/
inductive Fact where
  | todo | suspect | closed | refuted
  deriving DecidableEq, Repr

/-- A suspect is not a blunder: for the verdict it is an open lemma. -/
def kind : Fact → Status
  | .closed => proved
  | .refuted => refuted
  | _ => unknown

theorem kind_refuted (x : Fact) : kind x = refuted ↔ x = .refuted := by cases x <;> simp [kind]
theorem kind_proved (x : Fact) : kind x = proved ↔ x = .closed := by cases x <;> simp [kind]

abbrev Facts := Nat → Fact

def setFact (f : Facts) (i : Nat) (v : Fact) : Facts := fun j => if j = i then v else f j

/-- A plan is the list of lemma ids it needs. Its value: `proved` when all are closed,
`refuted` when one is refuted, otherwise `unknown` (alive). -/
def planVal (f : Facts) : List Nat → Status
  | [] => proved
  | i :: is => (kind (f i)).and (planVal f is)

theorem planVal_refuted_iff (f : Facts) :
    ∀ p : List Nat, planVal f p = refuted ↔ ∃ i, i ∈ p ∧ f i = .refuted
  | [] => by simp [planVal]
  | i :: is => by
      simp only [planVal, Status.and_refuted_iff, planVal_refuted_iff f is, List.mem_cons,
        kind_refuted]
      constructor
      · rintro (h | ⟨j, hj, hf⟩)
        · exact ⟨i, .inl rfl, h⟩
        · exact ⟨j, .inr hj, hf⟩
      · rintro ⟨j, (rfl | hj), hf⟩
        · exact .inl hf
        · exact .inr ⟨j, hj, hf⟩

theorem planVal_proved_iff (f : Facts) :
    ∀ p : List Nat, planVal f p = proved ↔ ∀ i, i ∈ p → f i = .closed
  | [] => by simp [planVal]
  | i :: is => by
      simp only [planVal, Status.and_proved_iff, planVal_proved_iff f is, List.mem_cons,
        kind_proved]
      constructor
      · rintro ⟨h1, h2⟩ j (rfl | hj)
        · exact h1
        · exact h2 j hj
      · intro h
        exact ⟨h i (.inl rfl), fun j hj => h j (.inr hj)⟩

/-- **A refuted lemma refutes the plans that use it**, and only those. -/
theorem plan_refuted {f : Facts} {p : List Nat} {i : Nat} (hi : i ∈ p) (h : f i = .refuted) :
    planVal f p = refuted := (planVal_refuted_iff f p).mpr ⟨i, hi, h⟩

theorem planVal_congr {f f' : Facts} (h : ∀ j, kind (f j) = kind (f' j)) :
    ∀ p : List Nat, planVal f p = planVal f' p
  | [] => rfl
  | i :: is => by simp [planVal, h i, planVal_congr h is]

/-- A goal: its own statement (lemma id `stmt`, so that it can be attacked too) and every
plan written for it so far. Refuted plans stay in the list. -/
structure Goal where
  stmt : Nat
  plans : List (List Nat)

def Goal.add (g : Goal) (p : List Nat) : Goal := { g with plans := p :: g.plans }

/-- `needsPlan` is not `statementRefuted`: the first says our plans ran out, the second that
Lean has checked a refutation of the statement itself. -/
inductive GoalStatus where
  | proved | statementRefuted | working | needsPlan
  deriving DecidableEq, Repr

def goalStatus (f : Facts) (g : Goal) : GoalStatus :=
  if f g.stmt = .refuted then .statementRefuted
  else if g.plans.any (fun p => decide (planVal f p = proved)) then .proved
  else if g.plans.any (fun p => decide (planVal f p = unknown)) then .working
  else .needsPlan

/-- **The goal is refuted only by a refutation of its own statement.** -/
theorem statementRefuted_iff (f : Facts) (g : Goal) :
    goalStatus f g = .statementRefuted ↔ f g.stmt = .refuted := by
  unfold goalStatus
  by_cases h : f g.stmt = .refuted
  · simp [h]
  · simp only [h, ↓reduceIte, iff_false]
    split
    · simp
    · split <;> simp

/-- **When every plan is refuted the goal needs a plan.** It is not refuted. -/
theorem all_plans_refuted (f : Facts) (g : Goal) (hs : f g.stmt ≠ .refuted)
    (h : ∀ p, p ∈ g.plans → planVal f p = refuted) : goalStatus f g = .needsPlan := by
  have a1 : (g.plans.any fun p => decide (planVal f p = proved)) = false :=
    Bool.eq_false_iff.mpr (fun hh => by
      rw [List.any_eq_true] at hh
      obtain ⟨p, hp, hd⟩ := hh
      simp [h p hp] at hd)
  have a2 : (g.plans.any fun p => decide (planVal f p = unknown)) = false :=
    Bool.eq_false_iff.mpr (fun hh => by
      rw [List.any_eq_true] at hh
      obtain ⟨p, hp, hd⟩ := hh
      simp [h p hp] at hd)
  simp [goalStatus, hs, a1, a2]

/-- **Replanning works**: a new plan that is alive brings the goal back to `working`. -/
theorem replan_reopens (f : Facts) (g : Goal) (p : List Nat)
    (hg : goalStatus f g = .needsPlan) (hp : planVal f p = unknown) :
    goalStatus f (g.add p) = .working := by
  unfold goalStatus at *
  simp only [Goal.add, List.any_cons]
  by_cases h1 : f g.stmt = .refuted
  · simp [h1] at hg
  · simp only [h1, ↓reduceIte] at hg ⊢
    by_cases h2 : (g.plans.any fun p => decide (planVal f p = proved)) = true
    · simp [h2] at hg
    · simp [h2, hp]

/-- A proved goal stays proved when a plan is added. -/
theorem add_keeps_proved (f : Facts) (g : Goal) (p : List Nat)
    (hg : goalStatus f g = .proved) : goalStatus f (g.add p) = .proved := by
  unfold goalStatus at *
  simp only [Goal.add, List.any_cons]
  by_cases h1 : f g.stmt = .refuted
  · simp [h1] at hg
  · simp only [h1, ↓reduceIte] at hg ⊢
    by_cases hA : (g.plans.any fun p => decide (planVal f p = proved)) = true
    · simp [hA]
    · by_cases hB : (g.plans.any fun p => decide (planVal f p = unknown)) = true
      · simp [hA, hB] at hg
      · simp [hA, hB] at hg

theorem goalStatus_congr {f f' : Facts} (h : ∀ j, kind (f j) = kind (f' j)) (g : Goal) :
    goalStatus f g = goalStatus f' g := by
  have e1 : (fun p => decide (planVal f p = proved)) = (fun p => decide (planVal f' p = proved)) := by
    funext p; rw [planVal_congr h]
  have e2 : (fun p => decide (planVal f p = unknown)) = (fun p => decide (planVal f' p = unknown)) := by
    funext p; rw [planVal_congr h]
  have e3 : (f g.stmt = .refuted) = (f' g.stmt = .refuted) := by
    rw [← kind_refuted, ← kind_refuted, h]
  unfold goalStatus
  simp only [e1, e2, e3]

/-- **A suspect changes no verdict.** Marking an open lemma as suspect leaves every plan and
the goal as they were. Only a Lean-checked refutation is a blunder. -/
theorem suspect_keeps_status (f : Facts) (g : Goal) (i : Nat) (h : f i = .todo) :
    goalStatus (setFact f i .suspect) g = goalStatus f g := by
  apply goalStatus_congr
  intro j
  unfold setFact
  by_cases hj : j = i
  · subst hj; simp [h, kind]
  · simp [hj]

/-! ### Work, counted once per lemma -/

theorem count_mono {α : Type} {p q : α → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, count p l ≤ count q l
  | [] => Nat.le_refl _
  | x :: xs => by
      have := count_mono h xs
      have hx := h x
      simp only [count]
      by_cases hp : p x = true
      · simp [hp, hx hp]; omega
      · simp [hp]; split <;> omega

theorem count_cons_ge {α : Type} (p : α → Bool) (x : α) (l : List α) :
    count p l ≤ count p (x :: l) := by simp only [count]; omega

theorem count_append {α : Type} (p : α → Bool) :
    ∀ a b : List α, count p (a ++ b) = count p a + count p b
  | [], b => by simp [count]
  | x :: xs, b => by simp [count, count_append p xs b]; omega

theorem count_split {α : Type} (p q : α → Bool) :
    ∀ l : List α, count p l = count (fun x => p x && q x) l + count (fun x => p x && !q x) l
  | [] => rfl
  | x :: xs => by
      have := count_split p q xs
      simp only [count]
      by_cases hp : p x = true <;> by_cases hq : q x = true <;> simp [hp, hq] <;> omega

def isClosed (f : Facts) (i : Nat) : Bool := decide (f i = .closed)
def isRefuted (f : Facts) (i : Nat) : Bool := decide (f i = .refuted)

/-- Lemma `i` is needed by a living plan:
- while `working`, any non-refuted (hence `unknown`) plan;
- once `proved`, only plans that are themselves `proved` (not open alternatives);
- when `needsPlan` or `statementRefuted`, no lemma is live. -/
def usedLive (f : Facts) (g : Goal) (i : Nat) : Bool :=
  match goalStatus f g with
  | .proved => g.plans.any (fun p => decide (planVal f p = proved) && decide (i ∈ p))
  | .working => g.plans.any (fun p => decide (planVal f p = unknown) && decide (i ∈ p))
  | .needsPlan | .statementRefuted => false

/-- Closed work reads the facts and the register of lemma ids (each id once; the ledger
refuses duplicates). It does not read the plans, so a lemma that two plans use counts once. -/
def closedWork (f : Facts) (reg : List Nat) : Nat := count (isClosed f) reg
def liveWork (f : Facts) (g : Goal) (reg : List Nat) : Nat :=
  count (fun i => isClosed f i && usedLive f g i) reg
/-- Closed lemmas that no living plan uses now. They are still true. -/
def idleWork (f : Facts) (g : Goal) (reg : List Nat) : Nat :=
  count (fun i => isClosed f i && !usedLive f g i) reg
def blunders (f : Facts) (reg : List Nat) : Nat := count (isRefuted f) reg
def plansRefuted (f : Facts) (g : Goal) : Nat :=
  count (fun p => decide (planVal f p = refuted)) g.plans
def plansAlive (f : Facts) (g : Goal) : Nat :=
  count (fun p => decide (planVal f p = unknown)) g.plans

theorem closed_eq_live_add_idle (f : Facts) (g : Goal) (reg : List Nat) :
    closedWork f reg = liveWork f g reg + idleWork f g reg := count_split _ _ reg

/-- **Adding an unproved plan never lowers live work**, and adding any plan to a proved goal
never lowers live work; reused lemmas move from idle to live. (Adding an already-proved shorter
plan to a working goal moves partial work of the abandoned plan from live to idle, while
closed work stays unchanged.) -/
theorem liveWork_add (f : Facts) (g : Goal) (p reg : List Nat)
    (hp : planVal f p ≠ proved ∨ goalStatus f g = .proved) :
    liveWork f g reg ≤ liveWork f (g.add p) reg := by
  apply count_mono
  intro i h
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  unfold usedLive at h2 ⊢
  cases hgs : goalStatus f g with
  | proved =>
      rw [hgs] at h2
      rw [add_keeps_proved f g p hgs]
      simp only [Goal.add, List.any_cons, Bool.or_eq_true]
      exact .inr h2
  | working =>
      rw [hgs] at h2
      have hnp : planVal f p ≠ proved := by rcases hp with h' | h'; exact h'; simp [hgs] at h'
      have hgs' : goalStatus f (g.add p) = .working := by
        unfold goalStatus at hgs ⊢
        simp only [Goal.add, List.any_cons]
        by_cases h1 : f g.stmt = .refuted
        · simp [h1] at hgs
        · simp only [h1, ↓reduceIte] at hgs ⊢
          by_cases hA : (g.plans.any fun q => decide (planVal f q = proved)) = true
          · simp [hA] at hgs
          · simp only [hA, Bool.false_eq_true, ↓reduceIte] at hgs
            by_cases hB : (g.plans.any fun q => decide (planVal f q = unknown)) = true
            · simp [hnp, hA, hB]
            · simp [hB] at hgs
      rw [hgs']
      simp only [Goal.add, List.any_cons, Bool.or_eq_true]
      exact .inr h2
  | needsPlan => simp [hgs] at h2
  | statementRefuted => simp [hgs] at h2

/-- Second review H1: once plan `[2]` proves the goal, an open lemma `1` in an alternative
plan `[1, 3]` is no longer live (`usedLive = false`), and `3` (used only by the abandoned plan)
is idle rather than live. -/
example :
    let f : Facts := fun i => if i = 2 ∨ i = 3 then .closed else .todo
    let g : Goal := ⟨0, [[2], [1, 3]]⟩
    let reg := [1, 2, 3]
    goalStatus f g = .proved ∧
    usedLive f g 1 = false ∧ usedLive f g 2 = true ∧ usedLive f g 3 = false ∧
    (closedWork f reg, liveWork f g reg, idleWork f g reg) = (2, 1, 1) := by decide

/-- Second review M1: an empty plan `[]` proves any goal vacuously (`planVal f [] = proved`),
showing why `p ≠ []` must be an explicit invariant on plans. -/
example :
    let f : Facts := fun _ => .todo
    let g : Goal := ⟨0, [[]]⟩
    planVal f [] = proved ∧ goalStatus f g = .proved ∧ closedWork f [] = 0 := by decide

/-- Second review M1: a duplicate id in `reg` double-counts closed work, showing why
`s.reg.Nodup` must be an explicit invariant on `Run`. -/
example :
    let f : Facts := fun i => if i = 1 then .closed else .todo
    closedWork f [1, 1] = 2 ∧ closedWork f [1] = 1 := by decide

/-- The review's case, repaired. Plan `[1,2,3,4,5]` with 2 to 5 closed; lemma 1 is refuted.
Closed 4, live 0, idle 4: the four are true and unused. A new plan restates lemma 1 as 6 and
reuses the rest: closed 4 (not 8), live 4, idle 0, and the goal is `working` again. -/
example :
    let f : Facts := fun i => if i = 1 then .refuted else if 2 ≤ i ∧ i ≤ 5 then .closed else .todo
    let reg := [1, 2, 3, 4, 5, 6]
    let g : Goal := ⟨0, [[1, 2, 3, 4, 5]]⟩
    let g' := g.add [6, 2, 3, 4, 5]
    goalStatus f g = .needsPlan ∧
    (closedWork f reg, liveWork f g reg, idleWork f g reg) = (4, 0, 4) ∧
    goalStatus f g' = .working ∧
    (closedWork f reg, liveWork f g' reg, idleWork f g' reg) = (4, 4, 0) ∧
    (blunders f reg, plansRefuted f g', plansAlive f g') = (1, 1, 1) := by decide

/-! ## 12. History in the state -/

def bump (a : Nat → Nat) (i : Nat) : Nat → Nat := fun j => if j = i then a j + 1 else a j

/-- The state of a run. `spent`, `budget` and `cap` are in the units the run registered
(tokens; failed attempts per lemma). -/
structure Run where
  facts : Facts
  goal : Goal
  reg : List Nat
  attempts : Nat → Nat
  spent : Nat
  budget : Nat
  cap : Nat

def Run.failed (s : Run) (i c : Nat) : Run :=
  { s with attempts := bump s.attempts i, spent := s.spent + c }
def Run.settle (s : Run) (i : Nat) (v : Fact) (c : Nat) : Run :=
  { s with facts := setFact s.facts i v, spent := s.spent + c }
def Run.replan (s : Run) (p fresh : List Nat) (c : Nat) : Run :=
  { s with goal := s.goal.add p, reg := s.reg ++ fresh, spent := s.spent + c }

/-- Well-formedness of a run: no duplicate lemma ids in `reg`, no empty plan (which would
prove a goal vacuously), and every planned lemma is registered. -/
structure ValidRun (s : Run) : Prop where
  nodup : s.reg.Nodup
  nonemptyPlans : ∀ p, p ∈ s.goal.plans → p ≠ []
  registered : ∀ p, p ∈ s.goal.plans → ∀ i, i ∈ p → i ∈ s.reg

/-- The steps of a run. A failed attempt is a step. Only an unsettled lemma (open or
suspect) changes its fact. A new plan must be non-empty, and every fresh id must be new,
unique, and open (`todo`) so replanning cannot double-count or manufacture closed work. -/
inductive Step : Run → Run → Prop where
  | failed (s : Run) (i c : Nat) : Step s (s.failed i c)
  | settle (s : Run) (i : Nat) (v : Fact) (c : Nat)
      (h : s.facts i = .todo ∨ s.facts i = .suspect) : Step s (s.settle i v c)
  | replan (s : Run) (p fresh : List Nat) (c : Nat)
      (hp : p ≠ [])
      (hnd : fresh.Nodup)
      (hdisj : ∀ i, i ∈ fresh → i ∉ s.reg)
      (hfresh : ∀ i, i ∈ fresh → s.facts i = .todo)
      (hcov : ∀ i, i ∈ p → i ∈ s.reg ∨ i ∈ fresh) : Step s (s.replan p fresh c)

theorem nodup_append {α : Type} : ∀ {a b : List α}, a.Nodup → b.Nodup →
    (∀ x, x ∈ b → x ∉ a) → (a ++ b).Nodup
  | [], _, _, hb, _ => hb
  | x :: xs, b, ha, hb, hdisj => by
      rw [List.cons_append, List.nodup_cons]
      rw [List.nodup_cons] at ha
      refine ⟨?_, nodup_append ha.2 hb (fun y hy hmem => hdisj y hy (List.mem_cons_of_mem x hmem))⟩
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact ha.1 h1
      · exact hdisj x h2 (List.mem_cons_self ..)

/-- **Run invariants are preserved by every step.** -/
theorem validRun_step {s s' : Run} (hv : ValidRun s) (h : Step s s') : ValidRun s' := by
  cases h with
  | failed i c => exact ⟨hv.nodup, hv.nonemptyPlans, hv.registered⟩
  | settle i v c _ => exact ⟨hv.nodup, hv.nonemptyPlans, hv.registered⟩
  | replan p fresh c hp hnd hdisj _ hcov =>
      refine ⟨nodup_append hv.nodup hnd hdisj, ?_, ?_⟩
      · intro q hq
        simp only [Run.replan, Goal.add] at hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp
        · exact hv.nonemptyPlans q hq'
      · intro q hq i hi
        simp only [Run.replan, Goal.add] at hq ⊢
        rw [List.mem_append]
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hcov i hi
        · exact .inl (hv.registered q hq' i hi)

theorem count_eq_zero_of_all_false {α : Type} (p : α → Bool) :
    ∀ l : List α, (∀ x, x ∈ l → p x = false) → count p l = 0
  | [], _ => rfl
  | x :: xs, h => by
      simp only [count, h x (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact count_eq_zero_of_all_false p xs (fun y hy => h y (List.mem_cons_of_mem x hy))

/-- **Replanning cannot manufacture closed work or blunders**: fresh ids start open. -/
theorem replan_keeps_closed (s : Run) (p fresh : List Nat) (c : Nat)
    (hfresh : ∀ i, i ∈ fresh → s.facts i = .todo) :
    closedWork s.facts (s.replan p fresh c).reg = closedWork s.facts s.reg := by
  simp only [Run.replan, closedWork, count_append]
  have hz : count (isClosed s.facts) fresh = 0 :=
    count_eq_zero_of_all_false _ fresh (fun i hi => by simp [isClosed, hfresh i hi])
  omega

theorem replan_keeps_blunders (s : Run) (p fresh : List Nat) (c : Nat)
    (hfresh : ∀ i, i ∈ fresh → s.facts i = .todo) :
    blunders s.facts (s.replan p fresh c).reg = blunders s.facts s.reg := by
  simp only [Run.replan, blunders, count_append]
  have hz : count (isRefuted s.facts) fresh = 0 :=
    count_eq_zero_of_all_false _ fresh (fun i hi => by simp [isRefuted, hfresh i hi])
  omega

theorem setFact_keep {f : Facts} {i : Nat} (v w : Fact) (h : f i = .todo ∨ f i = .suspect)
    (hw : w = .closed ∨ w = .refuted) {j : Nat} (hj : f j = w) : setFact f i v j = w := by
  unfold setFact
  by_cases e : j = i
  · subst e; rcases h with h | h <;> rcases hw with hw | hw <;> simp_all
  · simp [e, hj]

/-- **A proved goal stays proved under every step**, provided its own statement is not
later refuted (consistency of the checker). -/
theorem goal_proved_stable {s s' : Run} (h : Step s s') (hp : goalStatus s.facts s.goal = .proved)
    (hns : s'.facts s'.goal.stmt ≠ .refuted) : goalStatus s'.facts s'.goal = .proved := by
  cases h with
  | failed i c => exact hp
  | replan p fresh c _ _ _ _ _ => exact add_keeps_proved s.facts s.goal p hp
  | settle i v c hu =>
      simp only [Run.settle] at hns ⊢
      unfold goalStatus at hp ⊢
      by_cases h1 : s.facts s.goal.stmt = .refuted
      · simp [h1] at hp
      · simp only [h1, ↓reduceIte] at hp
        by_cases hA : (s.goal.plans.any fun p => decide (planVal s.facts p = proved)) = true
        · have hA' : (s.goal.plans.any fun p => decide (planVal (setFact s.facts i v) p = proved)) = true := by
            rw [List.any_eq_true] at hA ⊢
            obtain ⟨p, hpm, hpd⟩ := hA
            refine ⟨p, hpm, ?_⟩
            simp only [decide_eq_true_eq, planVal_proved_iff] at hpd ⊢
            intro j hj
            exact setFact_keep v .closed hu (.inl rfl) (hpd j hj)
          simp only [hns, ↓reduceIte, hA']
        · by_cases hB : (s.goal.plans.any fun p => decide (planVal s.facts p = unknown)) = true
          · simp [hA, hB] at hp
          · simp [hA, hB] at hp

/-- **History only grows.** No step lowers the effort spent, any attempt count, closed
work, the number of blunders or the number of refuted plans. -/
theorem history_mono {s s' : Run} (h : Step s s') :
    s.spent ≤ s'.spent ∧ (∀ i, s.attempts i ≤ s'.attempts i) ∧
    closedWork s.facts s.reg ≤ closedWork s'.facts s'.reg ∧
    blunders s.facts s.reg ≤ blunders s'.facts s'.reg ∧
    plansRefuted s.facts s.goal ≤ plansRefuted s'.facts s'.goal := by
  cases h with
  | failed i c =>
      refine ⟨Nat.le_add_right _ _, ?_, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
      intro j; simp only [Run.failed, bump]; split <;> omega
  | settle i v c hu =>
      refine ⟨Nat.le_add_right _ _, fun _ => Nat.le_refl _, ?_, ?_, ?_⟩
      · apply count_mono; intro j hj
        simp only [isClosed, decide_eq_true_eq] at hj ⊢
        exact setFact_keep v .closed hu (.inl rfl) hj
      · apply count_mono; intro j hj
        simp only [isRefuted, decide_eq_true_eq] at hj ⊢
        exact setFact_keep v .refuted hu (.inr rfl) hj
      · apply count_mono; intro p hp
        simp only [decide_eq_true_eq, planVal_refuted_iff] at hp ⊢
        obtain ⟨j, hj, hf⟩ := hp
        exact ⟨j, hj, setFact_keep v .refuted hu (.inr rfl) hf⟩
  | replan p fresh c _ _ _ _ _ =>
      refine ⟨Nat.le_add_right _ _, fun _ => Nat.le_refl _, ?_, ?_, ?_⟩
      · simp only [Run.replan, closedWork, count_append]; omega
      · simp only [Run.replan, blunders, count_append]; omega
      · exact count_cons_ge _ p s.goal.plans

def sumOver (a : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: is => a i + sumOver a is

/-- What a reader is shown. No `pn`, no `dn`, no chance. -/
structure View where
  status : GoalStatus
  closed : Nat
  live : Nat
  openLive : Nat
  suspects : Nat
  plansAlive : Nat
  plansRefuted : Nat
  blunders : Nat
  failed : Nat
  spent : Nat
  budget : Nat
  deriving DecidableEq, Repr

def view (s : Run) : View where
  status := goalStatus s.facts s.goal
  closed := closedWork s.facts s.reg
  live := liveWork s.facts s.goal s.reg
  openLive := count (fun i => decide (s.facts i = .todo) && usedLive s.facts s.goal i) s.reg
  suspects := count (fun i => decide (s.facts i = .suspect) && usedLive s.facts s.goal i) s.reg
  plansAlive := plansAlive s.facts s.goal
  plansRefuted := plansRefuted s.facts s.goal
  blunders := blunders s.facts s.reg
  failed := sumOver s.attempts s.reg
  spent := s.spent
  budget := s.budget

theorem count_eq_filter_length {α : Type} (p : α → Bool) :
    ∀ l : List α, count p l = (l.filter p).length
  | [] => rfl
  | x :: xs => by
      simp only [count, List.filter]
      cases p x <;> simp [count_eq_filter_length p xs]; omega

/-- Once a goal is proved, no open lemma and no suspect counts as live, even if an unproved
alternative plan remains in `goal.plans`. -/
theorem openLive_eq_zero_of_proved (s : Run) (h : goalStatus s.facts s.goal = .proved) :
    (view s).openLive = 0 := by
  apply count_eq_zero_of_all_false
  intro i _
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  by_cases ht : s.facts i = .todo
  · right
    unfold usedLive
    rw [h]
    apply Bool.eq_false_iff.mpr
    intro ha
    rw [List.any_eq_true] at ha
    obtain ⟨p, _, hp⟩ := ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, planVal_proved_iff] at hp
    have hc := hp.1 i hp.2
    simp [ht] at hc
  · exact .inl ht

theorem suspects_eq_zero_of_proved (s : Run) (h : goalStatus s.facts s.goal = .proved) :
    (view s).suspects = 0 := by
  apply count_eq_zero_of_all_false
  intro i _
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  by_cases hs : s.facts i = .suspect
  · right
    unfold usedLive
    rw [h]
    apply Bool.eq_false_iff.mpr
    intro ha
    rw [List.any_eq_true] at ha
    obtain ⟨p, _, hp⟩ := ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, planVal_proved_iff] at hp
    have hc := hp.1 i hp.2
    simp [hs] at hc
  · exact .inl hs

theorem openLive_eq_zero_of_statementRefuted (s : Run)
    (h : goalStatus s.facts s.goal = .statementRefuted) : (view s).openLive = 0 := by
  apply count_eq_zero_of_all_false
  intro i _
  simp [usedLive, h]

/-- The review's `Ta` and `Tb` in this model: the same living plan, once fresh and once after
three refuted plans. -/
def ra : Run :=
  ⟨fun i => if i = 2 ∨ i = 3 then .closed else .todo, ⟨0, [[1, 2, 3]]⟩, [1, 2, 3], fun _ => 0, 30, 100, 3⟩
def rb : Run :=
  ⟨fun i => if i = 2 ∨ i = 3 then .closed else if 4 ≤ i ∧ i ≤ 6 then .refuted else .todo,
   ⟨0, [[1, 2, 3], [4], [5], [6]]⟩, [1, 2, 3, 4, 5, 6], fun _ => 0, 90, 100, 3⟩

/-- **States that differ only in history are told apart**: the same status, closed and live
work and open lemmas, and different blunders, refuted plans and effort spent. -/
example : (view ra).status = (view rb).status ∧ (view ra).closed = (view rb).closed ∧
    (view ra).live = (view rb).live ∧ (view ra).openLive = (view rb).openLive ∧
    view ra ≠ view rb ∧ (view rb).blunders = 3 ∧ (view rb).plansRefuted = 3 ∧
    (view ra).spent = 30 ∧ (view rb).spent = 90 := by decide

/-- A failed attempt is visible (against `select_after_failure`). -/
example : view (ra.failed 1 5) ≠ view ra ∧ (view (ra.failed 1 5)).failed = 1 := by decide

/-! ## 13. A fair choice of the next lemma -/

/-- The key of a lemma: its estimate plus its failed attempts. The estimate may be the old
proof number of its plan; the theorems below hold for every estimate. -/
def key (est att : Nat → Nat) (i : Nat) : Nat := est i + att i

/-- Work on the candidate with the least key. -/
def pick (est att : Nat → Nat) (ids : List Nat) : Option Nat := best (key est att) ids

def failOnce (est : Nat → Nat) (ids : List Nat) (att : Nat → Nat) : Nat → Nat :=
  match pick est att ids with
  | some i => bump att i
  | none => att

/-- The attempt counts after `n` rounds in which the picked lemma fails every time. -/
def failN (est : Nat → Nat) (ids : List Nat) : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, att => att
  | n + 1, att => failN est ids n (failOnce est ids att)

/-- How many failures the other candidates can absorb before their keys pass `K`. -/
def pot (K : Nat) (k : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: is => (K + 1 - k i) + pot K k is

theorem pot_anti (K : Nat) {k k' : Nat → Nat} (h : ∀ i, k i ≤ k' i) :
    ∀ ids : List Nat, pot K k' ids ≤ pot K k ids
  | [] => Nat.le_refl _
  | i :: is => by have := pot_anti K h is; have := h i; simp only [pot]; omega

theorem pot_le (K : Nat) (k : Nat → Nat) : ∀ ids : List Nat, pot K k ids ≤ ids.length * (K + 1)
  | [] => by simp [pot]
  | i :: is => by
      have := pot_le K k is
      simp only [pot, List.length, Nat.succ_mul]; omega

theorem pot_bump (est att : Nat → Nat) (K i : Nat) (hk : key est att i ≤ K) :
    ∀ ids : List Nat, i ∈ ids → pot K (key est (bump att i)) ids + 1 ≤ pot K (key est att) ids
  | [], h => by simp at h
  | x :: xs, h => by
      have hmono : ∀ j, key est att j ≤ key est (bump att i) j := by
        intro j; simp only [key, bump]; split <;> omega
      have hrest := pot_anti K hmono xs
      have hx := hmono x
      simp only [pot]
      by_cases e : x = i
      · subst e
        have : key est (bump att x) x = key est att x + 1 := by simp [key, bump]; omega
        omega
      · have hi : i ∈ xs := by
          rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm e
          · exact h
        have := pot_bump est att K i hk xs hi
        omega

theorem best_some_of_mem {α : Type} (key : α → Nat) :
    ∀ (l : List α) (x : α), x ∈ l → ∃ y, best key l = some y
  | [], _, h => by simp at h
  | z :: zs, _, _ => by
      simp only [best]
      cases best key zs with
      | none => exact ⟨z, rfl⟩
      | some y => by_cases h : key y < key z <;> simp [h]

/-- **Fairness.** Let `j` be a candidate. However the others fail, `j` is picked after at most
`pot` failures elsewhere: the sum, over the candidates, of how far each key is below `j`'s,
plus one. So no lemma is repeated for ever while another waits, and no living plan starves. -/
theorem fair (est : Nat → Nat) (ids : List Nat) (j : Nat) (hj : j ∈ ids) :
    ∀ (n : Nat) (att : Nat → Nat),
      (∀ m, m < n → pick est (failN est ids m att) ids ≠ some j) →
      n ≤ pot (key est att j) (key est att) ids
  | 0, _, _ => Nat.zero_le _
  | n + 1, att, h => by
      have h0 := h 0 (Nat.succ_pos n)
      simp only [failN] at h0
      obtain ⟨i, hi⟩ := best_some_of_mem (key est att) ids j hj
      have hpick : pick est att ids = some i := hi
      have hij : i ≠ j := by intro e; subst e; exact h0 hpick
      have hmem : i ∈ ids := best_mem _ ids i hi
      have hle : key est att i ≤ key est att j := best_le _ ids i hi j hj
      have hstep : failOnce est ids att = bump att i := by simp [failOnce, hpick]
      have hkey : key est (bump att i) j = key est att j := by
        simp [key, bump, Ne.symm hij]
      have ih := fair est ids j hj n (bump att i) (by
        intro m hm
        have := h (m + 1) (Nat.succ_lt_succ hm)
        simpa [failN, hstep] using this)
      rw [hkey] at ih
      have := pot_bump est att (key est att j) i hle ids hmem
      omega

/-- A bound that needs no arithmetic on the keys: at most (candidates) × (key of `j` + 1). -/
theorem fair_bound (est : Nat → Nat) (ids : List Nat) (j : Nat) (hj : j ∈ ids)
    (n : Nat) (att : Nat → Nat)
    (h : ∀ m, m < n → pick est (failN est ids m att) ids ≠ some j) :
    n ≤ ids.length * (key est att j + 1) :=
  Nat.le_trans (fair est ids j hj n att h) (pot_le _ _ ids)

/-- The review's `starve`, repaired. Lemma 1 (estimate 1: its plan has one open lemma) and
lemmas 2 and 3 (estimate 2). After two failures on lemma 1 the other plan is tried. -/
example :
    let est : Nat → Nat := fun i => if i = 1 then 1 else 2
    let ids := [1, 2, 3]
    pick est (fun _ => 0) ids = some 1 ∧
    pick est (failN est ids 1 (fun _ => 0)) ids = some 1 ∧
    pick est (failN est ids 2 (fun _ => 0)) ids = some 2 ∧
    pot (key est (fun _ => 0) 2) (key est (fun _ => 0)) ids = 4 := by decide

/-- The review's own fix, "let `select` read estimate + attempts", is not enough for the
tree rule: inside a plan `select` reads the refutation weights, so a lemma whose proving
weight has grown to 100 is still named first. Hence `pick`, which reads one key. -/
example : select (fun i => if i = 1 then 100 else 1) unit (.all (.todo 1) (.todo 2)) = some 1 := by
  decide

/-- Lemmas a prover may be given now: open, not suspect, needed by a living plan, under
their attempt cap. -/
def candidates (s : Run) : List Nat :=
  s.reg.filter (fun i => decide (s.facts i = .todo) && usedLive s.facts s.goal i &&
    decide (s.attempts i < s.cap))

def suspectsOf (s : Run) : List Nat :=
  s.reg.filter (fun i => decide (s.facts i = .suspect) && usedLive s.facts s.goal i)

inductive Advice where
  | handToChecker | statementSuspect | writePlan | budgetSpent
  | settle (i : Nat) | work (i : Nat) | replan
  deriving DecidableEq, Repr

/-- `view.suspects` agrees with `suspectsOf`: both count only suspects in living plans. -/
theorem view_suspects_eq_length (s : Run) : (view s).suspects = (suspectsOf s).length :=
  count_eq_filter_length _ s.reg

/-- Continue, replan or stop. It reads the history: terminal outcomes first, then budget
against spent (also when `needsPlan`), then suspects, then the fair choice under the cap. -/
def advise (est : Nat → Nat) (s : Run) : Advice :=
  match goalStatus s.facts s.goal with
  | .proved => .handToChecker
  | .statementRefuted => .statementSuspect
  | .needsPlan =>
    if s.budget ≤ s.spent then .budgetSpent else .writePlan
  | .working =>
    if s.budget ≤ s.spent then .budgetSpent
    else match suspectsOf s with
      | i :: _ => .settle i
      | [] => match pick est s.attempts (candidates s) with
        | some i => .work i
        | none => .replan

/-- **A prover is paid only for a lemma that is open, not suspect, needed by a living plan
and under its cap, while budget is left and no suspect waits.** -/
theorem advise_work (est : Nat → Nat) (s : Run) (i : Nat) (h : advise est s = .work i) :
    s.facts i = .todo ∧ usedLive s.facts s.goal i = true ∧ s.attempts i < s.cap ∧
    s.spent < s.budget ∧ i ∈ s.reg ∧ suspectsOf s = [] := by
  unfold advise at h
  split at h <;> try (simp at h)
  · split at h <;> simp at h
  · split at h
    · simp at h
    · next hb =>
      split at h
      · simp at h
      · next hs =>
        split at h
        · next j hj =>
          simp only [Advice.work.injEq] at h; subst h
          have hm := best_mem _ _ _ hj
          simp only [candidates, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hm
          exact ⟨hm.2.1.1, hm.2.1.2, hm.2.2, by omega, hm.1, hs⟩
        · simp at h

theorem advise_work_view_suspects_zero (est : Nat → Nat) (s : Run) (i : Nat)
    (h : advise est s = .work i) : (view s).suspects = 0 := by
  rw [view_suspects_eq_length, (advise_work est s i h).2.2.2.2.2]; rfl

/-- **Budget exhaustion stops an unfinished run**, whether working or needing a plan. -/
theorem advise_budgetSpent (est : Nat → Nat) (s : Run)
    (h1 : goalStatus s.facts s.goal ≠ .proved)
    (h2 : goalStatus s.facts s.goal ≠ .statementRefuted)
    (hb : s.budget ≤ s.spent) : advise est s = .budgetSpent := by
  unfold advise
  cases hg : goalStatus s.facts s.goal with
  | proved => exact absurd hg h1
  | statementRefuted => exact absurd hg h2
  | needsPlan => simp [hb]
  | working => simp [hb]

/-- With every plan refuted and budget still left, the advice is to write a plan. -/
theorem advise_writePlan (est : Nat → Nat) (s : Run) (hs : s.facts s.goal.stmt ≠ .refuted)
    (hb : s.spent < s.budget)
    (h : ∀ p, p ∈ s.goal.plans → planVal s.facts p = refuted) : advise est s = .writePlan := by
  have hnb : ¬ s.budget ≤ s.spent := by omega
  simp [advise, all_plans_refuted s.facts s.goal hs h, hnb]

/-- A lemma that reached its cap is not offered again; with nothing else to offer: replan.
Exhausted budget overrides `needsPlan` (second review H3). -/
example :
    let s : Run := { ra with attempts := fun _ => 3 }
    advise (fun _ => 1) ra = .work 1 ∧ advise (fun _ => 1) s = .replan ∧
    advise (fun _ => 1) { ra with spent := 100 } = .budgetSpent ∧
    advise (fun _ => 1) ({ ra with spent := 100 }.settle 1 .refuted 0) = .budgetSpent ∧
    advise (fun _ => 1) (ra.settle 1 .suspect 0) = .settle 1 ∧
    advise (fun _ => 1) (ra.settle 1 .refuted 0) = .writePlan ∧
    advise (fun _ => 1) (ra.settle 1 .closed 0) = .handToChecker := by decide

/-! ## 14. The chance, with a budget, and the measured adversary -/

/-- **What a budget leaves of `interval_sound`: the upper bound.** `win ω` says the run ends
checked within its budget in world `ω`. A run can end checked only if a proof exists, and
that is all that is assumed. The lower bound does not survive (section 10, `holds`). -/
theorem win_le_hi (Ω : List World) (h : Nat → Nat) (hh : ∀ i, freq Ω (.todo i) ≤ h i)
    (t : Tree) (win : World → Bool) (hw : ∀ ω, win ω = true → holds ω t = true) :
    count win Ω ≤ hi Ω.length h t :=
  Nat.le_trans (count_mono hw Ω)
    (interval_sound Ω (fun _ => 0) h (fun _ => Nat.zero_le _) hh t).2

/-- The review's measurement, by source lemma: (false variants planted, caught by
`plausible`, numeric candidates, candidates Lean confirmed with the tactic list). The tactic
list on the bare negation caught none in any row. -/
def measured : List (Nat × Nat × Nat × Nat) :=
  [(2, 2, 2, 2), (2, 1, 2, 1), (5, 0, 5, 0), (2, 0, 0, 0), (7, 0, 5, 5), (3, 0, 3, 3),
   (3, 0, 3, 0), (4, 0, 4, 4), (2, 0, 2, 0), (6, 0, 0, 0)]

/-- The totals the document quotes: 36 planted, 3, 26 candidates, 15 confirmed; so 11
suspects and 10 missed. A confirmed hit is never more than a candidate. -/
example :
    (measured.map (·.1)).sum = 36 ∧ (measured.map (·.2.1)).sum = 3 ∧
    (measured.map (·.2.2.1)).sum = 26 ∧ (measured.map (·.2.2.2)).sum = 15 ∧
    26 - 15 = 11 ∧ 36 - 26 = 10 ∧ measured.all (fun r => r.2.2.2 ≤ r.2.2.1) := by decide

/-! ## 15. Four runs, replayed in the second model

Units: tokens for `spent` and `budget`; failed compile attempts for `failed`. Assumed: a
lemma's failed attempts are its recorded compile attempts minus one; 1084 registered no
token budget (shown as 0) and a cap of 12 attempts; the other three registered 2,000,000
tokens and 20 attempts. -/

def mkRun (closed : List Nat) (plans : List (List Nat)) (reg : List Nat) (att : Nat → Nat)
    (spent budget cap : Nat) : Run :=
  ⟨fun i => if i ∈ closed then .closed else .todo, ⟨0, plans⟩, reg, att, spent, budget, cap⟩

def reg5 : List Nat := [1, 2, 3, 4, 5]
def att1084 (upto : Nat) : Nat → Nat := fun i =>
  if i = 3 ∧ 1 ≤ upto then 2 else if i = 1 ∧ 2 ≤ upto then 1 else 0

-- Erdős 1084: statement, plan, lemmas 3 and 4, lemmas 2 and 5, lemma 1.
example : view (mkRun [] [] [] (fun _ => 0) 0 0 12) =
    ⟨.needsPlan, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by decide
example : view (mkRun [] [reg5] reg5 (fun _ => 0) 55806 0 12) =
    ⟨.working, 0, 0, 5, 0, 1, 0, 0, 0, 55806, 0⟩ := by decide
example : view (mkRun [3, 4] [reg5] reg5 (att1084 1) 139273 0 12) =
    ⟨.working, 2, 2, 3, 0, 1, 0, 0, 2, 139273, 0⟩ := by decide
example : view (mkRun [2, 3, 4, 5] [reg5] reg5 (att1084 1) 221777 0 12) =
    ⟨.working, 4, 4, 1, 0, 1, 0, 0, 2, 221777, 0⟩ := by decide
example : view (mkRun reg5 [reg5] reg5 (att1084 2) 265403 0 12) =
    ⟨.proved, 5, 5, 0, 0, 0, 0, 0, 3, 265403, 0⟩ := by decide

-- Erdős 889: the plan and all five proofs arrived in one span.
example : view (mkRun reg5 [reg5] reg5 (fun _ => 0) 58629 2000000 20) =
    ⟨.proved, 5, 5, 0, 0, 0, 0, 0, 0, 58629, 2000000⟩ := by decide

-- Erdős 269, as far as its journal goes: plan of 13, then lemmas 5 and 9.
def reg13 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
example : view (mkRun [] [reg13] reg13 (fun _ => 0) 82460 2000000 20) =
    ⟨.working, 0, 0, 13, 0, 1, 0, 0, 0, 82460, 2000000⟩ := by decide
example : view (mkRun [5, 9] [reg13] reg13 (fun _ => 0) 169658 2000000 20) =
    ⟨.working, 2, 2, 11, 0, 1, 0, 0, 0, 169658, 2000000⟩ := by decide

-- Erdős 835, as far as its journal goes: plan of 10, then lemma 7.
def reg10 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
example : view (mkRun [] [reg10] reg10 (fun _ => 0) 107982 2000000 20) =
    ⟨.working, 0, 0, 10, 0, 1, 0, 0, 0, 107982, 2000000⟩ := by decide
example : view (mkRun [7] [reg10] reg10 (fun _ => 0) 154521 2000000 20) =
    ⟨.working, 1, 1, 9, 0, 1, 0, 0, 0, 154521, 2000000⟩ := by decide

/-- The counterfactual of section 9, in this model: lemma 1 of 1084 refuted at 08:45:26.
The goal needs a plan (it is not refuted); the four closed lemmas are idle, not lost. -/
example :
    let s := (mkRun [2, 3, 4, 5] [reg5] reg5 (att1084 1) 221777 0 12).settle 1 .refuted 0
    (view s).status = .needsPlan ∧ (view s).closed = 4 ∧ (view s).live = 0 ∧
    idleWork s.facts s.goal s.reg = 4 ∧ (view s).blunders = 1 ∧ (view s).plansRefuted = 1 := by
  decide

/-! ## 16. Multi-goal and nested DAG reachability, and suspect holding

Added after the second review (`centilean-review-v2.md`, H1 and H2) and the swarm live-work
specification (`openspec/changes/swarm-live-work/`). Each goal id `g` may have plans whose
parts are themselves goals with sub-plans, and several roots may share parts. -/

abbrev PlanMap := Nat → List (List Nat)

/-- Status of a plan in a nested DAG, given a node-status evaluator `ev`.
Empty plans are rejected (`unknown`, never vacuously proved). -/
def dagPlanVal (ev : Nat → Status) : List Nat → Status
  | [] => unknown
  | [u] => ev u
  | u :: us => (ev u).and (dagPlanVal ev us)

/-- Bounded-depth node status: direct refutation refutes the node; direct proof or any
proved plan closes it; otherwise it stays `unknown` (all plans refuted means `needsPlan`,
not that the sub-goal itself is false). -/
def nodeStatus (f : Facts) (plans : PlanMap) : Nat → Nat → Status
  | 0, g => kind (f g)
  | fuel + 1, g =>
      if f g = .refuted then refuted
      else if f g = .closed then proved
      else if (plans g).any (fun p => decide (dagPlanVal (nodeStatus f plans fuel) p = proved)) then proved
      else unknown

/-- Whether a node is itself `suspect` or contains a `suspect` inside any viable
(non-refuted, non-proved) sub-plan within `fuel` steps. -/
def hasSuspectIn (f : Facts) (plans : PlanMap) : Nat → Nat → Bool
  | 0, g => decide (f g = .suspect)
  | fuel + 1, g =>
      if f g = .suspect then true
      else if nodeStatus f plans (fuel + 1) g ≠ unknown then false
      else (plans g).any (fun p =>
        decide (dagPlanVal (nodeStatus f plans fuel) p = unknown) &&
        p.any (hasSuspectIn f plans fuel))

/-- Reachability of live work in a multi-goal / nested DAG (`swarm-live-work` §1):
start at unproved roots, and descend only through viable (`unknown`) plans of live unproved
goals. Direct attempts at a live goal stay allowed (`root` and `part` both keep the goal). -/
inductive Live (f : Facts) (plans : PlanMap) (fuel : Nat) (roots : List Nat) : Nat → Prop where
  | root {r : Nat} (hr : r ∈ roots) (hu : nodeStatus f plans fuel r = unknown) :
      Live f plans fuel roots r
  | part {g u : Nat} {p : List Nat} (hg : Live f plans fuel roots g)
      (hp : p ∈ plans g) (hv : dagPlanVal (nodeStatus f plans fuel) p = unknown)
      (hu : u ∈ p) (hunp : nodeStatus f plans fuel u = unknown) :
      Live f plans fuel roots u

/-- Work that may be dispatched to a prover: reachable from an unproved root through viable,
suspect-free plans, with no suspect on the node itself or inside its viable sub-plans. -/
inductive Dispatchable (f : Facts) (plans : PlanMap) (fuel : Nat) (roots : List Nat) : Nat → Prop where
  | root {r : Nat} (hr : r ∈ roots) (hu : nodeStatus f plans fuel r = unknown)
      (hs : hasSuspectIn f plans fuel r = false) :
      Dispatchable f plans fuel roots r
  | part {g u : Nat} {p : List Nat} (hg : Dispatchable f plans fuel roots g)
      (hp : p ∈ plans g) (hv : dagPlanVal (nodeStatus f plans fuel) p = unknown)
      (hns : ∀ w, w ∈ p → hasSuspectIn f plans fuel w = false)
      (hu : u ∈ p) (hunp : nodeStatus f plans fuel u = unknown) :
      Dispatchable f plans fuel roots u

/-- **Only unproved nodes are live.** -/
theorem live_implies_unknown {f : Facts} {plans : PlanMap} {fuel : Nat} {roots : List Nat} {u : Nat}
    (h : Live f plans fuel roots u) : nodeStatus f plans fuel u = unknown := by
  cases h with
  | root _ hu => exact hu
  | part _ _ _ _ hunp => exact hunp

/-- **Once every root is settled, no work anywhere in the DAG is live.** -/
theorem not_live_of_all_roots_decided {f : Facts} {plans : PlanMap} {fuel : Nat} {roots : List Nat}
    (hall : ∀ r, r ∈ roots → nodeStatus f plans fuel r ≠ unknown) :
    ∀ u, ¬ Live f plans fuel roots u := by
  intro u h
  induction h with
  | root hr hu => exact hall _ hr hu
  | part _ _ _ _ _ ih => exact ih

/-- **Every dispatchable node is live.** -/
theorem dispatchable_implies_live {f : Facts} {plans : PlanMap} {fuel : Nat} {roots : List Nat} {u : Nat}
    (h : Dispatchable f plans fuel roots u) : Live f plans fuel roots u := by
  induction h with
  | root hr hu _ => exact .root hr hu
  | part _ hp hv _ hu hunp ih => exact .part ih hp hv hu hunp

/-- **A dispatchable node has no suspect on itself or in its viable sub-plans.** -/
theorem dispatchable_no_suspect {f : Facts} {plans : PlanMap} {fuel : Nat} {roots : List Nat} {u : Nat}
    (h : Dispatchable f plans fuel roots u) : hasSuspectIn f plans fuel u = false := by
  cases h with
  | root _ _ hs => exact hs
  | part _ _ _ hns hu _ => exact hns _ hu

/-- **Suspect sibling isolation (second review H2):** in a single-root goal `G` whose only
plan is `[A, B]` (with `B ≠ G`), marking `A` as suspect holds `B` from prover dispatch. -/
theorem suspect_holds_sibling {f : Facts} {plans : PlanMap} {fuel : Nat} {G A B : Nat}
    (hBG : B ≠ G) (hG : plans G = [[A, B]]) (hA : f A = .suspect)
    (hOther : ∀ g, g ≠ G → ∀ p, p ∈ plans g → B ∉ p) :
    ¬ Dispatchable f plans fuel [G] B := by
  intro h
  cases h with
  | root hr _ _ =>
      simp only [List.mem_singleton] at hr
      exact hBG hr
  | @part g _ p _ hp _ hns hu _ =>
      by_cases e : g = G
      · subst e
        rw [hG] at hp
        simp only [List.mem_singleton] at hp
        subst hp
        have hAs : hasSuspectIn f plans fuel A = true := by
          cases fuel <;> simp [hasSuspectIn, hA]
        have := hns A (List.mem_cons_self ..)
        simp [hAs] at this
      · exact hOther g e p hp hu

/-- **Nested suspect isolation (second review H2):** if `G`'s only plan is `[A, B]` and `A`'s
viable sub-plan `[X, Y]` contains a suspect `X`, then `B` is held from prover dispatch too. -/
theorem nested_suspect_holds_sibling {f : Facts} {plans : PlanMap} {fuel : Nat} {G A B X Y : Nat}
    (hBG : B ≠ G) (hG : plans G = [[A, B]]) (hA : plans A = [[X, Y]])
    (hAu : nodeStatus f plans (fuel + 1) A = unknown)
    (hXY : dagPlanVal (nodeStatus f plans fuel) [X, Y] = unknown)
    (hX : f X = .suspect)
    (hOther : ∀ g, g ≠ G → ∀ p, p ∈ plans g → B ∉ p) :
    ¬ Dispatchable f plans (fuel + 1) [G] B := by
  intro h
  cases h with
  | root hr _ _ =>
      simp only [List.mem_singleton] at hr
      exact hBG hr
  | @part g _ p _ hp _ hns hu _ =>
      by_cases e : g = G
      · subst e
        rw [hG] at hp
        simp only [List.mem_singleton] at hp
        subst hp
        have hXs : hasSuspectIn f plans fuel X = true := by
          cases fuel <;> simp [hasSuspectIn, hX]
        have hAs : hasSuspectIn f plans (fuel + 1) A = true := by
          unfold hasSuspectIn
          by_cases hAs0 : f A = .suspect
          · simp [hAs0]
          · simp [hAs0, hAu, hA, hXY, hXs]
        have := hns A (List.mem_cons_self ..)
        simp [hAs] at this
      · exact hOther g e p hp hu

/-- The `swarm-live-work` §1 multi-goal test case:
`G = (A ∧ B) ∨ C` (`1 = (3 ∧ 4) ∨ 5`), `H = A ∧ D` (`2 = 3 ∧ 6`).
- State 1 (all open): `A`, `B`, `C`, `D` are all live.
- State 2 (`C` closed): `G` is proved, `B` is NOT live, while shared `A` and `D` stay live via `H`.
- State 3 (`C` and `H` closed): none of `A`, `B`, `D` is live. -/
def ghPlans : PlanMap
  | 1 => [[3, 4], [5]]
  | 2 => [[3, 6]]
  | _ => []

theorem gh_state2_A_live :
    Live (fun i => if i = 5 then .closed else .todo) ghPlans 2 [1, 2] 3 := by
  refine .part (.root (r := 2) (by decide) (by decide)) (p := [3, 6]) (by decide) (by decide) (by decide) (by decide)

theorem gh_state2_B_not_live :
    ¬ Live (fun i => if i = 5 then .closed else .todo) ghPlans 2 [1, 2] 4 := by
  intro h
  cases h with
  | root hr _ => simp at hr
  | @part g _ p hg hp _ hu _ =>
      have hg1 : g = 1 := by
        cases g with
        | zero => simp [ghPlans] at hp
        | succ k =>
            cases k with
            | zero => rfl
            | succ k' =>
                cases k' with
                | zero => simp [ghPlans] at hp; subst hp; simp at hu
                | succ _ => simp [ghPlans] at hp
      subst hg1
      have := live_implies_unknown hg
      simp [nodeStatus, ghPlans, dagPlanVal, kind] at this

theorem gh_state3_none_live :
    ∀ u, ¬ Live (fun i => if i = 5 ∨ i = 2 then .closed else .todo) ghPlans 2 [1, 2] u := by
  apply not_live_of_all_roots_decided
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> decide

end CentiLean

#print axioms CentiLean.dn_single_plan
#print axioms CentiLean.select_after_failure
#print axioms CentiLean.never_beats_base_rate
#print axioms CentiLean.plan_refuted
#print axioms CentiLean.statementRefuted_iff
#print axioms CentiLean.all_plans_refuted
#print axioms CentiLean.replan_reopens
#print axioms CentiLean.add_keeps_proved
#print axioms CentiLean.suspect_keeps_status
#print axioms CentiLean.closed_eq_live_add_idle
#print axioms CentiLean.liveWork_add
#print axioms CentiLean.validRun_step
#print axioms CentiLean.replan_keeps_closed
#print axioms CentiLean.replan_keeps_blunders
#print axioms CentiLean.goal_proved_stable
#print axioms CentiLean.history_mono
#print axioms CentiLean.openLive_eq_zero_of_proved
#print axioms CentiLean.suspects_eq_zero_of_proved
#print axioms CentiLean.openLive_eq_zero_of_statementRefuted
#print axioms CentiLean.view_suspects_eq_length
#print axioms CentiLean.fair
#print axioms CentiLean.fair_bound
#print axioms CentiLean.advise_work
#print axioms CentiLean.advise_work_view_suspects_zero
#print axioms CentiLean.advise_budgetSpent
#print axioms CentiLean.advise_writePlan
#print axioms CentiLean.win_le_hi
#print axioms CentiLean.live_implies_unknown
#print axioms CentiLean.not_live_of_all_roots_decided
#print axioms CentiLean.dispatchable_implies_live
#print axioms CentiLean.dispatchable_no_suspect
#print axioms CentiLean.suspect_holds_sibling
#print axioms CentiLean.nested_suspect_holds_sibling
#print axioms CentiLean.gh_state2_A_live
#print axioms CentiLean.gh_state2_B_not_live
#print axioms CentiLean.gh_state3_none_live
