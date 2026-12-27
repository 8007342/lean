import LeanBoard.PNP.Wrapper

/-!
# P is contained in NP

The checker for `L` ignores the certificate and answers `L x`. The bound for the length of the certificate is the polynomial 0,
so the only certificate allowed is the empty string.
-/

namespace ComplexityClasses

/-- Every problem in P is in NP. -/
theorem p_in_np : P ⊆ NP := by
  intro L hL
  change IsPolyTime L at hL
  rcases hL with ⟨decider⟩
  change ∃ p : Polynomial ℕ, ∃ R : (List Bool × List Bool) → Bool,
    IsPolyTimeVerifier R ∧
      ∀ x, L x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true
  refine ⟨0, fun pair => L pair.1, ?_, ?_⟩
  · change Nonempty (Turing.TM2ComputableInPolyTime
      (Computability.encodingProd
        (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
      Computability.encodingBoolBool.encode
      (fun pair : List Bool × List Bool => L pair.1))
    exact ⟨pairTM_firstProjectionInPolyTime decider⟩
  · intro x
    constructor
    · intro hx
      exact ⟨[], by simp, hx⟩
    · rintro ⟨w, _, hR⟩
      simpa using hR

end ComplexityClasses
