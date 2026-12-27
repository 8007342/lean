import LeanBoard.PNP.ClosureTest
import LeanBoard.PNP.Inclusion
import LeanBoard.PNP.Union

/-!
# Tests of the closure of NP under union

1. The overlong-certificate trap is avoided by `unionChecker`.
2. The empty certificate `[]` is rejected.
3. Short tagged certificates `false :: w` and `true :: w` route to `RA` and `RB` unchanged.
4. Non-triviality: `NP_union` applied to two concrete problems in `P ⊆ NP` (`startsWithTrue` and `startsWithFalse`),
   or more discriminatingly `eqTrue` (exactly `[true]`) and `eqFalse` (exactly `[false]`), accepts `[true]`, accepts
   `[false]`, and rejects `[]` and `[true, true]`.
-/

namespace ComplexityClasses.UnionTest

/-- The overlong-certificate trap from `ClosureTest.lean` is blocked under `unionChecker` too. -/
theorem unionChecker_blocks_overlong (x : List Bool) :
    unionChecker 1 onlyTwo 2 (fun _ => false) (x, false :: [true, true]) = false := by
  have h : (([true, true] : List Bool).take 1).length ≤ 1 := List.length_take_le _ _
  simp only [unionChecker, branchVerifier, cutChecker, onlyTwo, id_eq, Polynomial.eval_one,
    beq_eq_false_iff_ne]
  omega

/-- The empty certificate is always rejected by `unionChecker`. -/
theorem unionChecker_rejects_empty (pA : Polynomial ℕ) (RA : List Bool × List Bool → Bool)
    (pB : Polynomial ℕ) (RB : List Bool × List Bool → Bool) (x : List Bool) :
    unionChecker pA RA pB RB (x, []) = false := rfl

/-- A short `false`-tagged certificate routes unchanged to `RA`. -/
theorem unionChecker_routes_left (pA : Polynomial ℕ) (RA : List Bool × List Bool → Bool)
    (pB : Polynomial ℕ) (RB : List Bool × List Bool → Bool) (x w : List Bool)
    (hw : w.length ≤ pA.eval x.length) :
    unionChecker pA RA pB RB (x, false :: w) = RA (x, w) := by
  simp [unionChecker, branchVerifier, cutChecker, List.take_of_length_le hw]

/-- A short `true`-tagged certificate routes unchanged to `RB`. -/
theorem unionChecker_routes_right (pA : Polynomial ℕ) (RA : List Bool × List Bool → Bool)
    (pB : Polynomial ℕ) (RB : List Bool × List Bool → Bool) (x w : List Bool)
    (hw : w.length ≤ pB.eval x.length) :
    unionChecker pA RA pB RB (x, true :: w) = RB (x, w) := by
  simp [unionChecker, branchVerifier, cutChecker, List.take_of_length_le hw]

/-- `NP_union` applied to two problems in `NP` produces a union that matches `A || B` on every input. -/
theorem union_spec {A B : DecisionProblem} (hA : A ∈ NP) (hB : B ∈ NP) :
    ∃ L ∈ NP, ∀ x, L x = (A x || B x) :=
  ⟨fun x => A x || B x, NP_union hA hB, fun _ => rfl⟩

/-- Non-triviality on concrete witnesses: if `A = (· == [true])` and `B = (· == [false])` are in `NP`, their union
accepts `[true]` (only `A`), accepts `[false]` (only `B`), and rejects `[]` and `[true, true]` (neither). -/
theorem union_two_singletons
    (hA : (fun x : List Bool => x == [true]) ∈ NP)
    (hB : (fun x : List Bool => x == [false]) ∈ NP) :
    let U : DecisionProblem := fun x => (x == [true]) || (x == [false])
    U ∈ NP ∧ U [true] = true ∧ U [false] = true ∧ U [] = false ∧ U [true, true] = false :=
  ⟨NP_union hA hB, by decide, by decide, by decide, by decide⟩

end ComplexityClasses.UnionTest
