import LeanBoard.Defs.LTiles
import LeanBoard.Tromino.Rectangles

/-!
# The readable definitions and those of the proof say the same

`LeanBoard/Defs/LTiles.lean` is written for readers. The proofs by Antigravity (Google) use the definitions in
`LeanBoard/Tromino/Tiling.lean`. Here both are shown to be equivalent. Written by Claude (Anthropic).
-/

namespace LeanBoard.Tromino

theorem isL_iff (t : Finset (ℕ × ℕ)) : LTiles.IsL t ↔ IsLTromino t := by
  have e1 : ∀ r c, (LTiles.block r c).erase (r, c) = {(r, c + 1), (r + 1, c), (r + 1, c + 1)} := fun r c => by
    ext ⟨x, y⟩; simp [LTiles.block]
  have e2 : ∀ r c, (LTiles.block r c).erase (r, c + 1) = {(r, c), (r + 1, c), (r + 1, c + 1)} := fun r c => by
    ext ⟨x, y⟩; simp [LTiles.block]; omega
  have e3 : ∀ r c, (LTiles.block r c).erase (r + 1, c) = {(r, c), (r, c + 1), (r + 1, c + 1)} := fun r c => by
    ext ⟨x, y⟩; simp [LTiles.block]; omega
  have e4 : ∀ r c, (LTiles.block r c).erase (r + 1, c + 1) = {(r, c), (r, c + 1), (r + 1, c)} := fun r c => by
    ext ⟨x, y⟩; simp [LTiles.block]; omega
  refine exists_congr fun r => exists_congr fun c => ?_
  rw [← e1, ← e2, ← e3, ← e4]
  simp [LTiles.block]

theorem covers_iff (m n : ℕ) (hole : ℕ × ℕ) (T : Finset (Finset (ℕ × ℕ))) :
    LTiles.Covers m n hole T ↔ IsTiling m n hole T := by
  rw [isTiling_iff_existsUnique]
  simp only [LTiles.Covers, isL_iff]

theorem alwaysCovered_iff (m n : ℕ) :
    LTiles.AlwaysCovered m n ↔ ∀ hole ∈ rect m n, ∃ T, IsTiling m n hole T := by
  simp only [LTiles.AlwaysCovered, covers_iff]
  exact ⟨fun h hole hh => h hole.1 (mem_rect.1 hh).1 hole.2 (mem_rect.1 hh).2,
    fun h r hr c hc => h (r, c) (mem_rect.2 ⟨hr, hc⟩)⟩

end LeanBoard.Tromino
