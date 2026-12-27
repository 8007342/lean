import LeanBoard.Knight.Tour

/-!
# Tests for the knight's tours

Four lists that break exactly one rule each, all made from the tour `five` on the board with 5 rows and 5 columns:

* `wrong_move`: two squares change places. Every square is there once, but some steps are no knight's moves.
* `square_twice`: one more step, by a correct move, to a square that was visited before.
* `square_left_out`: the last square is missing.
* `off_the_board`: the same list on a board with only 4 columns.

And:

* `five_not_closed`: the tour `five` itself is not closed.
* `one_square`: a board with one square has a tour, and no closed one.
* `empty_board`: an empty board has no closed tour. So the definition does not call the empty list closed.
* `no_tour_three`: the board with 3 rows and 3 columns has no tour at all. From its middle no move is possible.
* `moves`: which squares a knight reaches from `(2, 2)` on this board of 5 rows and 5 columns.
-/

open KnightTour

namespace LeanBoard.Knight.Test

/-- `five` with its second and third square exchanged. -/
def swapped : List (ℕ × ℕ) := (0, 0) :: (0, 4) :: (1, 2) :: five.drop 3

theorem wrong_move : (∀ s ∈ swapped, s.1 < 5 ∧ s.2 < 5) ∧ (∀ r < 5, ∀ c < 5, swapped.count (r, c) = 1) ∧
    ¬ IsTour 5 5 swapped := by decide +kernel

theorem square_twice : (five ++ [(0, 1)]).IsChain KnightMove ∧ (∀ r < 5, ∀ c < 5, 1 ≤ (five ++ [(0, 1)]).count (r, c)) ∧
    (five ++ [(0, 1)]).count (0, 1) = 2 ∧ ¬ IsTour 5 5 (five ++ [(0, 1)]) := by decide +kernel

theorem square_left_out : five.dropLast.IsChain KnightMove ∧ five.dropLast.Nodup ∧ five.dropLast.length = 24 ∧
    ¬ IsTour 5 5 five.dropLast := by decide +kernel

theorem off_the_board : five.IsChain KnightMove ∧ (∀ r < 5, ∀ c < 4, five.count (r, c) = 1) ∧ ¬ IsTour 5 4 five := by
  decide +kernel

theorem five_not_closed : ¬ IsClosedTour 5 5 five := fun h => no_closed_tour (by decide) ⟨_, h⟩

theorem one_square : IsTour 1 1 [(0, 0)] ∧ ¬ ∃ L, IsClosedTour 1 1 L :=
  ⟨by decide +kernel, no_closed_tour (by decide)⟩

theorem empty_board (n : ℕ) : IsTour 0 n [] ∧ ¬ ∃ L, IsClosedTour 0 n L := by
  refine ⟨⟨by simp, by simp, by simp⟩, ?_⟩
  rintro ⟨L, hL, a, -, ha, -⟩
  have := (hL.1 a (List.mem_of_mem_head? ha)).1
  omega

/-- In a chain of at least two squares, every square has a neighbour. -/
lemma exists_neighbour (l : List (ℕ × ℕ)) : ∀ a b, (a :: b :: l).IsChain KnightMove → ∀ s ∈ a :: b :: l,
    ∃ t ∈ a :: b :: l, KnightMove s t ∨ KnightMove t s := by
  induction l with
  | nil =>
      intro a b h s hs
      have h1 := (List.isChain_cons_cons.1 h).1
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨b, by simp, Or.inl h1⟩
      · rw [List.mem_singleton.1 hs]
        exact ⟨a, by simp, Or.inr h1⟩
  | cons c l ih =>
      intro a b h s hs
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨b, by simp, Or.inl h1⟩
      · obtain ⟨t, ht, h3⟩ := ih b c h2 s hs
        exact ⟨t, List.mem_cons_of_mem _ ht, h3⟩

theorem no_tour_three : ¬ ∃ L, IsTour 3 3 L := by
  rintro ⟨L, hL⟩
  have hlen := tour_length hL
  have hmid : (1, 1) ∈ L := List.count_pos_iff.1 (by rw [hL.2.1 1 (by norm_num) 1 (by norm_num)]; exact one_pos)
  match L, hlen with
  | a :: b :: l, _ =>
    obtain ⟨⟨r, c⟩, ht, h⟩ := exists_neighbour l a b hL.2.2 _ hmid
    obtain ⟨hr, hc⟩ := hL.1 _ ht
    simp only at hr hc
    revert h
    have : ∀ r < 3, ∀ c < 3, ¬ (KnightMove (1, 1) (r, c) ∨ KnightMove (r, c) (1, 1)) := by decide +kernel
    exact this r hr c hc

theorem moves : (Finset.range 5 ×ˢ Finset.range 5).filter (KnightMove (2, 2)) =
    {(0, 1), (0, 3), (1, 0), (1, 4), (3, 0), (3, 4), (4, 1), (4, 3)} := by decide +kernel

end LeanBoard.Knight.Test
