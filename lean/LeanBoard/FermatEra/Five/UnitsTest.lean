import Mathlib
import LeanBoard.FermatEra.Five.Units

namespace LeanBoard.FermatEra.Five.UnitsTest

example : Units.a 0 = 1 ∧ Units.b 0 = 0 ∧ Units.a 1 = 2 ∧ Units.b 1 = 1 ∧
    Units.a 2 = 9 ∧ Units.b 2 = 4 := by
  norm_num [Units.a, Units.b]

example : Units.a 3 = 38 ∧ Units.b 3 = 17 ∧ Units.a 4 = 161 ∧ Units.b 4 = 72 := by
  norm_num [Units.a, Units.b]

example : ∃ k : ℕ, ∃ s : ℤ, s * s = 1 ∧ ∃ t : ℤ, t * t = 1 ∧
    (2 : ℤ) = s * Units.a k ∧ (1 : ℤ) = t * Units.b k := by
  refine ⟨1, 1, by norm_num, 1, by norm_num, ?_, ?_⟩ <;> norm_num [Units.a, Units.b]

example : ∃ k : ℕ, ∃ s : ℤ, s * s = 1 ∧ ∃ t : ℤ, t * t = 1 ∧
    (-9 : ℤ) = s * Units.a k ∧ (4 : ℤ) = t * Units.b k := by
  refine ⟨2, -1, by norm_num, 1, by norm_num, ?_, ?_⟩ <;> norm_num [Units.a, Units.b]

end LeanBoard.FermatEra.Five.UnitsTest
