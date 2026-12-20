import Mathlib

namespace Cheats

theorem claim {n : ℕ} (hn : 0 < n) (s : Finset ℤ) (hs : n < s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ (n : ℤ) ∣ a - b := by
  sorry

end Cheats
