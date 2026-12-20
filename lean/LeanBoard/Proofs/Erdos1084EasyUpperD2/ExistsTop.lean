import LeanBoard.Defs.Erdos1084

/-!
A nonempty finite set in the plane has a top point: none of its points is higher, and none is
equally high and further right.

Paper proof. Maximise the pair (second coordinate, first coordinate) in lexicographic order.
In Lean: `Finset.exists_max_image s (fun p => toLex (p 1, p 0)) hs` gives `p`; for `q ∈ s`
combine `not_lt.mpr` with `Prod.Lex.toLex_lt_toLex`. (Or use `Finset.exists_max_image` twice.)
-/

namespace Erdos1084

open scoped EuclideanGeometry

theorem exists_top {s : Finset (ℝ^ 2)} (hs : s.Nonempty) :
    ∃ p ∈ s, ∀ q ∈ s, ¬(p 1 < q 1 ∨ (p 1 = q 1 ∧ p 0 < q 0)) := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image s (fun p : ℝ^ 2 => toLex (p 1, p 0)) hs
  refine ⟨p, hp, fun q hq h => ?_⟩
  have hle : toLex (q 1, q 0) ≤ toLex (p 1, p 0) := hmax q hq
  have hlt : toLex (p 1, p 0) < toLex (q 1, q 0) := by
    rcases h with h | ⟨h, h'⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨h, h'⟩)
  exact absurd hlt (not_lt.mpr hle)

end Erdos1084
