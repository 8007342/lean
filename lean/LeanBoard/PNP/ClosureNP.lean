import LeanBoard.PNP.Counting
import LeanBoard.PNP.FirstWord
import LeanBoard.PNP.Trim

/-!
# What reduces to a problem in NP is in NP

`A` reduces to `B` by `f`, and `B` is in NP with the checker `R` and the polynomial `p`. The checker for `A` gets `x`
and a certificate `w`, computes `f x`, and asks `R` about `f x` and `w`.

The length of the certificate needs care. For `A` the bound must be a polynomial in the length of `x`, and that can be
more than `p |f x|`, the bound for `B`. A certificate between the two bounds does not count for `B`, yet `R` might
accept it. So the checker for `A` first cuts `w` to its first `p |f x|` symbols. It then asks `R` only about
certificates that count, and it does not change those that are short enough.

Others proved this in Lean 4 before us: `np_of_reduces` in open-math-agents, see
`research/lean/composition-prior-art.md`. We read its
statement and the first two lines of its proof.
-/

namespace ComplexityClasses

open Turing

/-- The checker for `A`: compute `f x`, cut the certificate to the length that counts for `B`, ask the checker for `B`.
-/
def cutChecker (f : List Bool → List Bool) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (a : List Bool × List Bool) : Bool :=
  R (f a.1, a.2.take (p.eval (f a.1).length))

/-- The checker for `A` runs in polynomial time: four machines in a row. -/
theorem cutChecker_isPolyTime {f : List Bool → List Bool} (hf : IsPolyTimeStringFunction f) (p : Polynomial ℕ)
    {R : List Bool × List Bool → Bool} (hR : IsPolyTimeVerifier R) : IsPolyTimeVerifier (cutChecker f p R) := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hR
  obtain ⟨h, ⟨M⟩, hh⟩ := exists_count p
  have e : cutChecker f p R = R ∘ (fun a : Counted => (a.1, a.2.1.take a.2.2)) ∘ h ∘
      (fun a : List Bool × List Bool => ((f a.1, a.2, 0) : Counted)) := by
    funext a
    simp [cutChecker, hh]
  rw [e]
  exact ⟨compInPolyTime (compInPolyTime (compInPolyTime (firstInPolyTime F) M) trimInPolyTime) G⟩

/-- The output of a polynomial-time function is at most polynomially longer than its input. -/
theorem exists_output_bound {f : List Bool → List Bool} (hf : IsPolyTimeStringFunction f) :
    ∃ q : Polynomial ℕ, ∀ x, (f x).length ≤ q.eval x.length := by
  obtain ⟨F⟩ := hf
  refine ⟨Polynomial.X + Polynomial.C (machinePushBound F.tm) * F.time, fun x => ?_⟩
  have h := output_length_le F.tm (F.outputsFun x)
  simp only [List.length_map] at h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  exact h

/-- **What reduces to a problem in NP is in NP.** If `A` reduces to `B` in polynomial time and the yes-answers of `B`
can be checked in polynomial time with short certificates, then the same holds for `A`. -/
theorem NP_of_reduces_to_NP {A B : DecisionProblem} (hAB : PolyTimeManyOneReduces A B) (hB : B ∈ NP) : A ∈ NP := by
  obtain ⟨f, hf, h⟩ := hAB
  obtain ⟨p, R, hR, hBR⟩ := hB
  obtain ⟨q, hq⟩ := exists_output_bound hf
  refine ⟨p.comp q, cutChecker f p R, cutChecker_isPolyTime hf p hR, fun x => ?_⟩
  rw [h x, hBR (f x)]
  constructor
  · rintro ⟨w, hw, hRw⟩
    refine ⟨w, ?_, ?_⟩
    · rw [Polynomial.eval_comp]
      exact hw.trans (polynomial_eval_mono p (hq x))
    · simpa [cutChecker, List.take_of_length_le hw] using hRw
  · rintro ⟨w, -, hRw⟩
    exact ⟨w.take (p.eval (f x).length), List.length_take_le _ _, hRw⟩

end ComplexityClasses
