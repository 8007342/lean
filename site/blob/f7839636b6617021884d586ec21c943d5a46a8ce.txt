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
  sorry

end Erdos1084
