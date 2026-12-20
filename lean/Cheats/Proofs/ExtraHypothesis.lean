import Mathlib

namespace Cheats

theorem claim (n : ℕ) (h : n.Prime) : ∃ p, n ≤ p ∧ p.Prime :=
  ⟨n, le_rfl, h⟩

end Cheats
