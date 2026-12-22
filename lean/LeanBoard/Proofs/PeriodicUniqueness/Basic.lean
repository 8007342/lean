import LeanBoard.Defs.ClayNavierStokes

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

/-- The unit box, one period of a periodic field. -/
def box (n : ℕ) : Set (Space n) := {x | ∀ i, x i ∈ Ico (0 : ℝ) 1}

end ClayNavierStokes
