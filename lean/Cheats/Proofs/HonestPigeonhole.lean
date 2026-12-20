import Mathlib

namespace Cheats

theorem claim {n : ℕ} (hn : 0 < n) (s : Finset ℤ) (hs : n < s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ (n : ℤ) ∣ a - b := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  obtain ⟨a, ha, b, hb, hab, h⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := s) (t := Finset.Ico (0 : ℤ) n) (f := fun x => x % (n : ℤ))
      (by simpa using hs)
      (by
        intro x _
        simpa using ⟨Int.emod_nonneg x hn'.ne', Int.emod_lt_of_pos x hn'⟩)
  exact ⟨a, ha, b, hb, hab, Int.ModEq.dvd (Eq.symm h)⟩


end Cheats
