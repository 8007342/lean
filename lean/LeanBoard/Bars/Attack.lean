import LeanBoard.Bars.Colours

/-!
# Hostile tests for "bars on a board"

They are about the trusted definition `CanTile` in `Defs/BarTiling.lean`. Only `area_is_not_enough` and the last part of
`overlap` use the theorem. The others use the definition alone.

* `mixed`: 3 rows and 2 columns, bars of 2 squares: one flat and two upright. Only one side is divisible by 2.
* `sticks_out`: a bar of 2 squares covers the board with one square, but it sticks out. So "no bar sticks out" is
  needed.
* `overlap`: two bars of 2 squares cover the board with 1 row and 3 columns, but one square twice. So "exactly one" is
  needed.
* `too_long`: bars that are longer than both sides do not fit at all.
* `one_square`: for `k = 1` a flat and an upright bar at the same place are the same bar. So nothing is counted twice.
* `empty_board`: an empty board is tiled by no bars, whatever `k` is.
* `area_is_not_enough`: 6 rows and 6 columns, bars of 4 squares. 36 is divisible by 4, but it does not work.
* `colours_six`: the two colours that the second proof compares on that board: 10 squares and 8 squares.
-/

open BarTiling

namespace LeanBoard.Bars.Attack

/-- A flat bar. -/
def flat (k r c : ℕ) : Set (ℕ × ℕ) := {p | p.1 = r ∧ c ≤ p.2 ∧ p.2 < c + k}

/-- An upright bar. -/
def upright (k r c : ℕ) : Set (ℕ × ℕ) := {p | p.2 = c ∧ r ≤ p.1 ∧ p.1 < r + k}

lemma isBar_flat (k r c : ℕ) : IsBar k (flat k r c) := ⟨r, c, Or.inl rfl⟩

lemma isBar_upright (k r c : ℕ) : IsBar k (upright k r c) := ⟨r, c, Or.inr rfl⟩

theorem mixed : CanTile 3 2 2 := by
  refine ⟨{flat 2 0 0, upright 2 1 0, upright 2 1 1}, ?_, ?_, ?_⟩
  · rintro B (rfl | rfl | rfl)
    exacts [isBar_flat _ _ _, isBar_upright _ _ _, isBar_upright _ _ _]
  · rintro B (rfl | rfl | rfl) p hp <;> simp only [flat, upright, Set.mem_ofPred_eq] at hp <;> omega
  · intro r hr c hc
    rcases Nat.eq_zero_or_pos r with h | h
    · refine ⟨flat 2 0 0, ⟨by simp, by simp only [flat, Set.mem_ofPred_eq]; omega⟩, ?_⟩
      rintro B ⟨rfl | rfl | rfl, hp⟩ <;> simp only [flat, upright, Set.mem_ofPred_eq] at hp <;> first | rfl | omega
    · refine ⟨upright 2 1 c, ⟨?_, rfl, by change 1 ≤ r; omega, by change r < 1 + 2; omega⟩, ?_⟩
      · interval_cases c <;> simp
      · rintro B ⟨rfl | rfl | rfl, hp⟩ <;> simp only [flat, upright, Set.mem_ofPred_eq] at hp
        · omega
        · rw [hp.1]
        · rw [hp.1]

theorem sticks_out : IsBar 2 (flat 2 0 0) ∧ (0, 0) ∈ flat 2 0 0 ∧ (0, 1) ∈ flat 2 0 0 ∧ ¬ CanTile 1 1 2 := by
  refine ⟨isBar_flat _ _ _, by simp [flat], by simp [flat], ?_⟩
  rintro ⟨T, hbar, hin, hone⟩
  obtain ⟨B, ⟨hB, h0⟩, -⟩ := hone 0 one_pos 0 one_pos
  obtain ⟨r, c, rfl | rfl⟩ := hbar B hB
  · have := hin _ hB (r, c + 1) (by simp)
    omega
  · have := hin _ hB (r + 1, c) (by simp)
    omega

/-- Everything but "exactly one" holds for these two bars. -/
theorem overlap : let T : Set (Set (ℕ × ℕ)) := {flat 2 0 0, flat 2 0 1}
    (∀ B ∈ T, IsBar 2 B) ∧ (∀ B ∈ T, ∀ p ∈ B, p.1 < 1 ∧ p.2 < 3) ∧ (∀ r < 1, ∀ c < 3, ∃ B ∈ T, (r, c) ∈ B) ∧
      ((0, 1) ∈ flat 2 0 0 ∧ (0, 1) ∈ flat 2 0 1) ∧ ¬ CanTile 1 3 2 := by
  refine ⟨?_, ?_, ?_, by simp [flat], fun h => ?_⟩
  · rintro B (rfl | rfl)
    exacts [isBar_flat _ _ _, isBar_flat _ _ _]
  · rintro B (rfl | rfl) p hp <;> simp only [flat, Set.mem_ofPred_eq] at hp <;> omega
  · intro r hr c hc
    rcases Nat.lt_or_ge c 2 with h | h
    · exact ⟨flat 2 0 0, by simp, by simp only [flat, Set.mem_ofPred_eq]; omega⟩
    · exact ⟨flat 2 0 1, by simp, by simp only [flat, Set.mem_ofPred_eq]; omega⟩
  · have := (canTile_iff_dvd 1 3 2).1 h
    omega

theorem too_long {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) (hak : a < k) (hbk : b < k) : ¬ CanTile a b k := by
  rintro ⟨T, hbar, hin, hone⟩
  obtain ⟨B, ⟨hB, h0⟩, -⟩ := hone 0 ha 0 hb
  obtain ⟨r, c, rfl | rfl⟩ := hbar B hB
  · have := hin _ hB (r, c + (k - 1))
      ⟨rfl, by change c ≤ c + (k - 1); omega, by change c + (k - 1) < c + k; omega⟩
    omega
  · have := hin _ hB (r + (k - 1), c)
      ⟨rfl, by change r ≤ r + (k - 1); omega, by change r + (k - 1) < r + k; omega⟩
    omega

theorem one_square (r c : ℕ) : flat 1 r c = {(r, c)} ∧ upright 1 r c = {(r, c)} := by
  constructor <;> ext ⟨p, q⟩ <;> simp only [flat, upright, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq] <;>
    omega

theorem empty_board (b k : ℕ) : CanTile 0 b k ∧ CanTile b 0 k :=
  ⟨⟨∅, by simp, by simp, by simp⟩, ⟨∅, by simp, by simp, by simp⟩⟩

theorem area_is_not_enough : 4 ∣ 6 * 6 ∧ ¬ CanTile 6 6 4 :=
  ⟨by norm_num, fun h => by have := (canTile_iff_dvd 6 6 4).1 h; omega⟩

theorem colours_six : colourCount 4 6 6 1 = 10 ∧ colourCount 4 6 6 3 = 8 := by decide

end LeanBoard.Bars.Attack
