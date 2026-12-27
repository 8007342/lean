import LeanBoard.PNP.Intersection
import LeanBoard.PNP.UnionTest

/-!
# Hostile tests for "NP is closed under union and intersection"

* `automaton_mem_P`: a rule that reads the word once with finitely many states gives a problem in P. So we have many
  true members of P, and so of NP, to test with.
* `union_of_singletons`: the test `union_two_singletons` of `UnionTest.lean` without its two conditions. The union is a
  third problem, neither of the two.
* `inter_new`: the same for the intersection.
* `cut_is_needed`: without the cut, a certificate that is too long tricks the checker for the union.
* `not_empty`: the union of two problems in NP need not say yes for every word.
-/

namespace ComplexityClasses.UnionAttack

open Turing

/-- **Finitely many states are enough for P**: read the word once, and answer by the last state. -/
theorem automaton_mem_P {Q : Type} [Fintype Q] (next : Q → Bool → Q) (q₀ : Q) (yes : Q → Bool) :
    (fun x : List Bool => yes (x.foldl next q₀)) ∈ P := by
  have h : ∀ (x : List Bool) (q : Q),
      scan (β := Bool) (fun _ _ => []) next (fun q => [yes q]) q x = [yes (x.foldl next q)] := fun x => by
    induction x with
    | nil => exact fun q => rfl
    | cons b x ih => exact fun q => ih (next q b)
  exact scanInPolyTime (fun _ _ => []) next (fun q => [yes q]) q₀ fun x => (h x q₀).symm

/-- The states for "the word is exactly `[c]`": `none` at the start, then `some true` if it is so up to now. -/
private def oneNext (c : Bool) : Option Bool → Bool → Option Bool
  | none, b => some (b == c)
  | some _, _ => some false

/-- "Is the word exactly `[c]`?" is in P. -/
theorem singleton_mem_P (c : Bool) : (fun x : List Bool => x == [c]) ∈ P := by
  have dead : ∀ x : List Bool, (x.foldl (oneNext c) (some false) == some true) = false := fun x => by
    induction x with
    | nil => rfl
    | cons b x ih => exact ih
  have e : (fun x : List Bool => x == [c]) = fun x => (x.foldl (oneNext c) none == some true) := funext fun x => by
    rcases x with _ | ⟨b, _ | ⟨b', x⟩⟩
    · rfl
    · cases b <;> cases c <;> rfl
    · exact (by simp : ((b :: b' :: x) == [c]) = false).trans (dead x).symm
  rw [e]
  exact automaton_mem_P (oneNext c) none (· == some true)

/-- **Two true members of NP, and their union is neither of them.** -/
theorem union_of_singletons :
    (fun x : List Bool => x == [true]) ∈ NP ∧ (fun x : List Bool => x == [false]) ∈ NP ∧
    (fun x : List Bool => x == [true] || x == [false]) ∈ NP ∧
    (fun x : List Bool => x == [true] || x == [false]) ≠ (fun x => x == [true]) ∧
    (fun x : List Bool => x == [true] || x == [false]) ≠ fun x => x == [false] := by
  have hA := p_in_np (singleton_mem_P true)
  have hB := p_in_np (singleton_mem_P false)
  refine ⟨hA, hB, (UnionTest.union_two_singletons hA hB).1, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrFun h [false]) (by decide)
  · exact absurd (congrFun h [true]) (by decide)

/-- The union does not say yes for every word. -/
theorem not_empty : ¬ ∀ x : List Bool, (x == [true] || x == [false]) = true := fun h => absurd (h []) (by decide)

/-- "Is there a bit `c` in the word?" is in P. -/
theorem has_mem_P (c : Bool) : (fun x : List Bool => x.any (· == c)) ∈ P := by
  have h : ∀ (x : List Bool) (q : Bool), x.foldl (fun q b => q || b == c) q = (q || x.any (· == c)) := fun x => by
    induction x with
    | nil => exact fun q => by simp
    | cons b x ih => exact fun q => by rw [List.foldl_cons, ih, List.any_cons, Bool.or_assoc]
  have e : (fun x : List Bool => x.any (· == c)) = fun x => id (x.foldl (fun q b => q || b == c) false) :=
    funext fun x => by rw [h]; simp
  rw [e]
  exact automaton_mem_P _ false id

/-- **The intersection of two true members of NP is neither of them**: words with a 1 and a 0 in them. -/
theorem inter_new : (fun x : List Bool => x.any (· == true) && x.any (· == false)) ∈ NP ∧
    (fun x : List Bool => x.any (· == true) && x.any (· == false)) ≠ (fun x => x.any (· == true)) ∧
    (fun x : List Bool => x.any (· == true) && x.any (· == false)) ≠ fun x => x.any (· == false) := by
  refine ⟨NP_inter (p_in_np (has_mem_P true)) (p_in_np (has_mem_P false)), fun h => ?_, fun h => ?_⟩
  · exact absurd (congrFun h [true]) (by decide)
  · exact absurd (congrFun h [false]) (by decide)

/-- **The cut is needed.** Let `onlyTwo` be the checker for `A`, with certificates of length 1 at most, and let `B`
always say no, with certificates of length 2 at most. For the empty word no certificate that counts is accepted. But
the checker without the cut accepts one that is short enough for the union, with its bound `1 + 1 + 2`. The checker
with the cut rejects it. -/
theorem cut_is_needed :
    (¬ ∃ w : List Bool, w.length ≤ 1 ∧ onlyTwo ([], w) = true) ∧
    (∃ w : List Bool, w.length ≤ 1 + 1 + 2 ∧ branchVerifier onlyTwo (fun _ => false) ([], w) = true) ∧
    ¬ ∃ w : List Bool, unionChecker 1 onlyTwo 2 (fun _ => false) ([], w) = true := by
  refine ⟨?_, ⟨[false, true, true], by decide, rfl⟩, ?_⟩
  · rintro ⟨w, hw, h⟩
    have : w.length = 2 := by simpa [onlyTwo] using h
    omega
  · rintro ⟨_ | ⟨_ | _, w⟩, h⟩
    · exact absurd h (by simp [unionChecker, branchVerifier])
    · have h1 : (w.take 1).length = 2 := by simpa [unionChecker, branchVerifier, cutChecker, onlyTwo] using h
      have h2 : (w.take 1).length ≤ 1 := List.length_take_le _ _
      omega
    · exact absurd h (by simp [unionChecker, branchVerifier, cutChecker])

end ComplexityClasses.UnionAttack
