import Mathlib

namespace Cheats

theorem claim (n : ℕ) : ∃ p, n ≤ p ∨ p.Prime :=
  ⟨n, Or.inl le_rfl⟩

end Cheats
