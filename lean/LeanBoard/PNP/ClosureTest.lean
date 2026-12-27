import LeanBoard.PNP.ClosureHardness

/-!
# Tests of the closure of NP under reductions

The certificate that is too long, the empty certificate, the identity reduction, and the two problems with one answer.
-/

namespace ComplexityClasses

/-- A checker that accepts only certificates with exactly two symbols, for a problem that allows at most one. -/
def onlyTwo (a : List Bool × List Bool) : Bool := a.2.length == 2

/-- **The trap.** `onlyTwo` accepts a certificate that is too long for the bound 1, although no certificate that counts
is accepted. A checker for `A` that passed it on would say yes where the answer is no. -/
example : (∃ w, onlyTwo ([], w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ (1 : Polynomial ℕ).eval 0 ∧ onlyTwo ([], w) = true := by
  refine ⟨⟨[true, true], rfl⟩, ?_⟩
  rintro ⟨w, hw, h⟩
  simp only [Polynomial.eval_one] at hw
  have : w.length = 2 := by simpa [onlyTwo] using h
  omega

/-- The checker that cuts falls into no trap: it rejects every certificate here, however long. -/
example (f : List Bool → List Bool) (x w : List Bool) : cutChecker f 1 onlyTwo (x, w) = false := by
  have : (w.take 1).length ≤ 1 := List.length_take_le _ _
  simp only [cutChecker, onlyTwo, Polynomial.eval_one, beq_eq_false_iff_ne]
  omega

/-- A certificate that is short enough is passed on unchanged, and so is the empty one. -/
example (f : List Bool → List Bool) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (x w : List Bool)
    (hw : w.length ≤ p.eval (f x).length) : cutChecker f p R (x, w) = R (f x, w) := by
  simp [cutChecker, List.take_of_length_le hw]

example (f : List Bool → List Bool) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (x : List Bool) :
    cutChecker f p R (x, []) = R (f x, []) := by simp [cutChecker]

/-- The identity reduction gives back what one has. -/
example {A : DecisionProblem} (hA : A ∈ NP) : A ∈ NP := NP_of_reduces_to_NP (PolyTimeManyOneReduces.refl A) hA

/-- An NP-hard problem has a yes-answer and a no-answer, as soon as NP contains the two problems with one answer. So the
definition does not hold for every problem. -/
theorem NPHard.exists_yes_no {B : DecisionProblem} (hB : NPHard B) (h₁ : (fun _ => true) ∈ NP)
    (h₀ : (fun _ => false) ∈ NP) : (∃ x, B x = true) ∧ ∃ x, B x = false := by
  obtain ⟨f, -, hf⟩ := hB _ h₁
  obtain ⟨g, -, hg⟩ := hB _ h₀
  exact ⟨⟨f [], (hf []).mp rfl⟩, ⟨g [], by simpa using hg []⟩⟩

end ComplexityClasses
