import LeanBoard.Knight.Glue

/-!
# The small boards, and all large ones

First 18 tours, written out: 12 closed ones and 6 that need not be closed. A program of ours found them by a random
search. Lean checks every square and every move of each. Then the large boards follow by gluing.

* `closed_of_even`: a closed tour, if both sides are at least 5 and the number of squares is even.
* `open_of_odd`: a tour, if both sides are odd and at least 5.
* `closed_tour_iff`: **if both sides are at least 5, there is a closed tour exactly if the number of squares is even,
  and there is always a tour.**

Boards with a side smaller than 5 are not treated here.
-/

open KnightTour

namespace LeanBoard.Knight

instance (m n : ℕ) (L : List (ℕ × ℕ)) : Decidable (Covers m n L) := by
  unfold Covers
  infer_instance

theorem closed_six_five : Closed 6 5 := by
  refine ⟨
    [(1, 2), (0, 4), (2, 3), (4, 4), (5, 2), (4, 0), (3, 2), (2, 4), (0, 3), (1, 1), (3, 0), (5, 1), (4, 3),
      (3, 1), (5, 0), (4, 2), (5, 4), (3, 3), (1, 4), (0, 2), (1, 0), (2, 2), (0, 1), (2, 0), (4, 1), (5, 3),
      (3, 4), (1, 3), (2, 1)], ?_⟩
  decide +kernel

theorem closed_six_six : Closed 6 6 := by
  refine ⟨
    [(1, 2), (0, 4), (2, 5), (4, 4), (5, 2), (4, 0), (3, 2), (2, 0), (4, 1), (5, 3), (4, 5), (2, 4), (0, 5),
      (1, 3), (0, 1), (2, 2), (1, 0), (3, 1), (5, 0), (4, 2), (3, 0), (5, 1), (4, 3), (5, 5), (3, 4), (1, 5),
      (0, 3), (1, 1), (2, 3), (0, 2), (1, 4), (3, 5), (5, 4), (3, 3), (2, 1)], ?_⟩
  decide +kernel

theorem closed_six_seven : Closed 6 7 := by
  refine ⟨
    [(1, 2), (2, 0), (0, 1), (1, 3), (0, 5), (2, 6), (4, 5), (5, 3), (4, 1), (3, 3), (5, 2), (4, 0), (3, 2),
      (5, 1), (3, 0), (1, 1), (0, 3), (1, 5), (3, 6), (5, 5), (3, 4), (4, 6), (5, 4), (4, 2), (5, 0), (3, 1),
      (1, 0), (2, 2), (4, 3), (2, 4), (1, 6), (0, 4), (2, 5), (0, 6), (1, 4), (3, 5), (5, 6), (4, 4), (2, 3),
      (0, 2), (2, 1)], ?_⟩
  decide +kernel

theorem closed_six_eight : Closed 6 8 := by
  refine ⟨
    [(1, 2), (0, 4), (1, 6), (3, 7), (5, 6), (4, 4), (5, 2), (4, 0), (3, 2), (2, 0), (0, 1), (1, 3), (0, 5),
      (1, 7), (2, 5), (0, 6), (2, 7), (4, 6), (5, 4), (3, 5), (4, 7), (5, 5), (3, 6), (5, 7), (4, 5), (2, 4),
      (0, 3), (1, 1), (3, 0), (5, 1), (4, 3), (3, 1), (5, 0), (4, 2), (2, 3), (1, 5), (0, 7), (2, 6), (3, 4),
      (5, 3), (4, 1), (3, 3), (1, 4), (2, 2), (1, 0), (0, 2), (2, 1)], ?_⟩
  decide +kernel

theorem closed_six_nine : Closed 6 9 := by
  refine ⟨
    [(1, 2), (2, 0), (0, 1), (1, 3), (0, 5), (1, 7), (3, 8), (5, 7), (4, 5), (5, 3), (4, 1), (3, 3), (5, 4),
      (4, 6), (5, 8), (3, 7), (1, 8), (0, 6), (2, 5), (0, 4), (1, 6), (0, 8), (2, 7), (4, 8), (5, 6), (3, 5),
      (1, 4), (2, 6), (0, 7), (2, 8), (4, 7), (5, 5), (3, 4), (1, 5), (3, 6), (4, 4), (5, 2), (4, 0), (3, 2),
      (2, 4), (0, 3), (1, 1), (3, 0), (5, 1), (4, 3), (2, 2), (1, 0), (0, 2), (2, 3), (3, 1), (5, 0), (4, 2),
      (2, 1)], ?_⟩
  decide +kernel

theorem closed_eight_five : Closed 8 5 := by
  refine ⟨
    [(1, 2), (0, 4), (2, 3), (1, 1), (0, 3), (2, 4), (4, 3), (6, 4), (7, 2), (6, 0), (4, 1), (2, 0), (0, 1),
      (1, 3), (3, 4), (5, 3), (7, 4), (6, 2), (7, 0), (5, 1), (3, 2), (4, 4), (6, 3), (7, 1), (5, 0), (3, 1),
      (1, 0), (0, 2), (1, 4), (2, 2), (3, 0), (4, 2), (5, 4), (3, 3), (5, 2), (7, 3), (6, 1), (4, 0), (2, 1)], ?_⟩
  decide +kernel

theorem closed_eight_seven : Closed 8 7 := by
  refine ⟨
    [(1, 2), (2, 0), (0, 1), (1, 3), (0, 5), (2, 6), (1, 4), (0, 6), (2, 5), (0, 4), (1, 6), (3, 5), (5, 6),
      (7, 5), (6, 3), (7, 1), (5, 0), (3, 1), (1, 0), (0, 2), (2, 3), (1, 5), (3, 6), (4, 4), (6, 5), (4, 6),
      (3, 4), (5, 5), (7, 6), (6, 4), (7, 2), (6, 0), (5, 2), (7, 3), (6, 1), (4, 0), (3, 2), (1, 1), (0, 3),
      (2, 4), (4, 5), (5, 3), (7, 4), (6, 6), (5, 4), (3, 3), (4, 1), (6, 2), (7, 0), (5, 1), (4, 3), (2, 2),
      (3, 0), (4, 2), (2, 1)], ?_⟩
  decide +kernel

theorem closed_eight_eight : Closed 8 8 := by
  refine ⟨
    [(1, 2), (2, 0), (0, 1), (1, 3), (0, 5), (1, 7), (3, 6), (5, 7), (7, 6), (6, 4), (7, 2), (6, 0), (4, 1),
      (6, 2), (7, 0), (5, 1), (3, 0), (1, 1), (0, 3), (2, 2), (1, 0), (0, 2), (1, 4), (0, 6), (2, 7), (1, 5),
      (0, 7), (2, 6), (4, 7), (6, 6), (7, 4), (5, 5), (6, 7), (7, 5), (6, 3), (7, 1), (5, 0), (3, 1), (4, 3),
      (2, 4), (4, 5), (3, 7), (1, 6), (0, 4), (2, 5), (4, 6), (3, 4), (5, 3), (3, 2), (4, 0), (6, 1), (7, 3),
      (6, 5), (7, 7), (5, 6), (4, 4), (5, 2), (3, 3), (5, 4), (3, 5), (2, 3), (4, 2), (2, 1)], ?_⟩
  decide +kernel

theorem closed_eight_nine : Closed 8 9 := by
  refine ⟨
    [(1, 2), (0, 4), (1, 6), (0, 8), (2, 7), (4, 8), (6, 7), (7, 5), (6, 3), (7, 1), (5, 0), (3, 1), (1, 0),
      (0, 2), (1, 4), (0, 6), (1, 8), (3, 7), (5, 8), (7, 7), (5, 6), (6, 8), (7, 6), (6, 4), (7, 2), (6, 0),
      (5, 2), (7, 3), (6, 1), (4, 0), (3, 2), (1, 1), (0, 3), (2, 4), (0, 5), (1, 7), (3, 8), (5, 7), (7, 8),
      (6, 6), (7, 4), (6, 2), (7, 0), (5, 1), (3, 0), (2, 2), (4, 3), (3, 5), (4, 7), (2, 8), (0, 7), (2, 6),
      (4, 5), (5, 3), (4, 1), (2, 0), (0, 1), (1, 3), (2, 5), (3, 3), (5, 4), (4, 6), (6, 5), (4, 4), (3, 6),
      (5, 5), (3, 4), (1, 5), (2, 3), (4, 2), (2, 1)], ?_⟩
  decide +kernel

theorem closed_ten_five : Closed 10 5 := by
  refine ⟨
    [(1, 2), (0, 4), (2, 3), (0, 2), (1, 4), (3, 3), (5, 4), (7, 3), (9, 4), (8, 2), (9, 0), (7, 1), (9, 2),
      (8, 4), (6, 3), (4, 4), (5, 2), (6, 4), (8, 3), (9, 1), (7, 0), (5, 1), (3, 0), (1, 1), (0, 3), (2, 4),
      (4, 3), (3, 1), (1, 0), (2, 2), (0, 1), (2, 0), (3, 2), (1, 3), (3, 4), (4, 2), (5, 0), (6, 2), (4, 1),
      (6, 0), (8, 1), (9, 3), (7, 4), (5, 3), (7, 2), (8, 0), (6, 1), (4, 0), (2, 1)], ?_⟩
  decide +kernel

theorem closed_ten_seven : Closed 10 7 := by
  refine ⟨
    [(1, 2), (2, 0), (0, 1), (1, 3), (0, 5), (2, 6), (1, 4), (0, 6), (2, 5), (0, 4), (1, 6), (3, 5), (5, 6),
      (7, 5), (9, 6), (8, 4), (7, 6), (9, 5), (8, 3), (9, 1), (7, 0), (5, 1), (3, 0), (1, 1), (0, 3), (1, 5),
      (3, 6), (2, 4), (3, 2), (4, 0), (6, 1), (8, 0), (9, 2), (7, 1), (9, 0), (8, 2), (9, 4), (8, 6), (6, 5),
      (4, 6), (3, 4), (5, 5), (6, 3), (4, 4), (2, 3), (0, 2), (1, 0), (2, 2), (4, 3), (3, 1), (5, 0), (4, 2),
      (5, 4), (6, 2), (4, 1), (6, 0), (5, 2), (7, 3), (8, 1), (9, 3), (7, 4), (6, 6), (8, 5), (6, 4), (7, 2),
      (5, 3), (4, 5), (3, 3), (2, 1)], ?_⟩
  decide +kernel

theorem closed_ten_nine : Closed 10 9 := by
  refine ⟨
    [(1, 2), (0, 4), (1, 6), (0, 8), (2, 7), (4, 8), (6, 7), (8, 8), (9, 6), (8, 4), (9, 2), (8, 0), (6, 1),
      (4, 0), (3, 2), (2, 0), (0, 1), (1, 3), (0, 5), (1, 7), (3, 8), (5, 7), (7, 8), (9, 7), (7, 6), (9, 5),
      (8, 7), (6, 8), (4, 7), (2, 8), (0, 7), (1, 5), (0, 3), (1, 1), (3, 0), (5, 1), (7, 0), (9, 1), (7, 2),
      (6, 0), (8, 1), (9, 3), (8, 5), (6, 6), (5, 8), (7, 7), (9, 8), (8, 6), (9, 4), (7, 3), (6, 5), (4, 6),
      (2, 5), (0, 6), (1, 8), (3, 7), (5, 6), (7, 5), (8, 3), (6, 4), (5, 2), (7, 1), (9, 0), (8, 2), (7, 4),
      (5, 3), (4, 1), (6, 2), (5, 0), (3, 1), (1, 0), (2, 2), (3, 4), (2, 6), (4, 5), (2, 4), (4, 3), (5, 5),
      (3, 6), (4, 4), (6, 3), (4, 2), (5, 4), (3, 5), (2, 3), (0, 2), (1, 4), (3, 3), (2, 1)], ?_⟩
  decide +kernel

theorem open_five_five : Open 5 5 := by
  refine ⟨
    [(1, 1), (0, 3), (2, 4), (4, 3), (3, 1), (1, 0), (0, 2), (1, 4), (3, 3), (4, 1), (2, 2), (3, 0), (4, 2),
      (3, 4), (1, 3), (0, 1), (2, 0), (3, 2), (4, 0), (2, 1), (0, 0), (1, 2), (0, 4), (2, 3), (4, 4)], ?_⟩
  decide +kernel

theorem open_five_seven : Open 5 7 := by
  refine ⟨
    [(0, 2), (1, 0), (3, 1), (4, 3), (3, 5), (1, 6), (0, 4), (2, 3), (4, 2), (3, 0), (1, 1), (0, 3), (1, 5),
      (3, 6), (4, 4), (2, 5), (0, 6), (1, 4), (2, 6), (4, 5), (2, 4), (0, 5), (1, 3), (3, 2), (4, 0), (2, 1),
      (0, 0), (1, 2), (3, 3), (4, 1), (2, 0), (0, 1), (2, 2), (3, 4), (4, 6)], ?_⟩
  decide +kernel

theorem open_five_nine : Open 5 9 := by
  refine ⟨
    [(0, 6), (1, 8), (3, 7), (4, 5), (3, 3), (4, 1), (2, 0), (0, 1), (1, 3), (0, 5), (1, 7), (3, 8), (4, 6),
      (2, 5), (0, 4), (1, 2), (0, 0), (2, 1), (4, 0), (3, 2), (4, 4), (3, 6), (4, 8), (2, 7), (0, 8), (1, 6),
      (2, 4), (4, 3), (3, 1), (1, 0), (0, 2), (1, 4), (3, 5), (4, 7), (2, 8), (0, 7), (2, 6), (3, 4), (1, 5),
      (2, 3), (4, 2), (3, 0), (2, 2), (0, 3), (1, 1)], ?_⟩
  decide +kernel

theorem open_seven_seven : Open 7 7 := by
  refine ⟨
    [(6, 6), (4, 5), (2, 6), (0, 5), (1, 3), (0, 1), (2, 0), (4, 1), (6, 0), (5, 2), (6, 4), (5, 6), (3, 5),
      (1, 6), (0, 4), (2, 5), (0, 6), (1, 4), (3, 3), (1, 2), (0, 0), (2, 1), (4, 0), (6, 1), (5, 3), (6, 5),
      (4, 6), (5, 4), (6, 2), (5, 0), (3, 1), (1, 0), (0, 2), (2, 3), (4, 2), (3, 0), (1, 1), (3, 2), (4, 4),
      (6, 3), (5, 1), (4, 3), (2, 2), (0, 3), (2, 4), (3, 6), (1, 5), (3, 4), (5, 5)], ?_⟩
  decide +kernel

theorem open_seven_nine : Open 7 9 := by
  refine ⟨
    [(2, 8), (0, 7), (1, 5), (0, 3), (1, 1), (3, 0), (5, 1), (6, 3), (5, 5), (6, 7), (4, 8), (3, 6), (1, 7),
      (3, 8), (5, 7), (6, 5), (4, 6), (5, 8), (6, 6), (4, 7), (6, 8), (5, 6), (6, 4), (4, 3), (6, 2), (5, 0),
      (3, 1), (1, 0), (0, 2), (1, 4), (0, 6), (1, 8), (2, 6), (0, 5), (2, 4), (4, 5), (3, 7), (1, 6), (0, 8),
      (2, 7), (3, 5), (5, 4), (4, 2), (6, 1), (4, 0), (2, 1), (0, 0), (1, 2), (0, 4), (2, 3), (4, 4), (2, 5),
      (3, 3), (5, 2), (6, 0), (4, 1), (5, 3), (3, 4), (2, 2), (0, 1), (2, 0), (3, 2), (1, 3)], ?_⟩
  decide +kernel

theorem open_nine_nine : Open 9 9 := by
  refine ⟨
    [(2, 2), (0, 1), (2, 0), (4, 1), (6, 0), (8, 1), (7, 3), (8, 5), (7, 7), (5, 8), (3, 7), (1, 8), (0, 6),
      (1, 4), (0, 2), (1, 0), (3, 1), (5, 0), (7, 1), (8, 3), (6, 2), (7, 0), (8, 2), (7, 4), (8, 6), (7, 8),
      (6, 6), (8, 7), (6, 8), (4, 7), (2, 8), (0, 7), (2, 6), (0, 5), (1, 7), (3, 8), (5, 7), (7, 6), (8, 8),
      (6, 7), (4, 8), (5, 6), (7, 5), (5, 4), (3, 5), (1, 6), (0, 8), (2, 7), (4, 6), (6, 5), (8, 4), (7, 2),
      (8, 0), (6, 1), (5, 3), (4, 5), (6, 4), (4, 3), (5, 1), (3, 0), (1, 1), (0, 3), (2, 4), (1, 2), (0, 0),
      (2, 1), (3, 3), (5, 2), (4, 0), (3, 2), (1, 3), (2, 5), (0, 4), (2, 3), (4, 2), (6, 3), (4, 4), (3, 6),
      (1, 5), (3, 4), (5, 5)], ?_⟩
  decide +kernel

/-- With the boards of 5 to 9 columns, all numbers of columns from 5 on follow: glue 5 columns to the right. -/
lemma closed_rows {m : ℕ} (h5 : Closed m 5) (h6 : Closed m 6) (h7 : Closed m 7) (h8 : Closed m 8) (h9 : Closed m 9)
    (n : ℕ) (hn : 5 ≤ n) : Closed m n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 10
    · interval_cases n <;> assumption
    · have := (ih (n - 5) (by omega) (by omega)).glue (by omega) le_rfl h5
      rwa [Nat.sub_add_cancel (by omega)] at this

lemma closed_six_rows (n : ℕ) (hn : 5 ≤ n) : Closed 6 n :=
  closed_rows closed_six_five closed_six_six closed_six_seven closed_six_eight closed_six_nine n hn

lemma closed_eight_rows (n : ℕ) (hn : 5 ≤ n) : Closed 8 n :=
  closed_rows closed_eight_five closed_six_eight.swap closed_eight_seven closed_eight_eight closed_eight_nine n hn

lemma closed_ten_rows (n : ℕ) (hn : 5 ≤ n) : Closed 10 n :=
  closed_rows closed_ten_five (closed_six_rows 10 (by norm_num)).swap closed_ten_seven
    (closed_eight_rows 10 (by norm_num)).swap closed_ten_nine n hn

/-- An even number of rows: glue boards with 6, 8 or 10 rows below each other. -/
lemma closed_even_rows {n : ℕ} (hn : 5 ≤ n) (m : ℕ) (hm : 5 ≤ m) (he : Even m) : Closed m n := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨k, rfl⟩ := he
    by_cases h : k + k < 12
    · obtain rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 := by omega
      · exact closed_six_rows n hn
      · exact closed_eight_rows n hn
      · exact closed_ten_rows n hn
    · have h1 := ih (k + k - 6) (by omega) (by omega) ⟨k - 3, by omega⟩
      have h2 := h1.swap.glue (by omega) (by norm_num) (closed_six_rows n hn).swap
      rw [Nat.sub_add_cancel (by omega)] at h2
      exact h2.swap

theorem closed_of_even {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n) (h : Even (m * n)) : Closed m n := by
  rcases Nat.even_mul.1 h with h | h
  · exact closed_even_rows hn m hm h
  · exact (closed_even_rows hm n hn h).swap

/-- An odd number of columns: glue closed tours with 6 columns to the right. -/
lemma open_rows {m : ℕ} (hm : 5 ≤ m) (h5 : Open m 5) (h7 : Open m 7) (h9 : Open m 9) (n : ℕ) (hn : 5 ≤ n)
    (ho : Odd n) : Open m n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨k, rfl⟩ := ho
    by_cases h : 2 * k + 1 < 11
    · obtain rfl | rfl | rfl : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      · exact h5
      · exact h7
      · exact h9
    · have h1 := (ih (2 * k + 1 - 6) (by omega) (by omega) ⟨k - 3, by omega⟩).glue (by omega) (by norm_num)
        (closed_six_rows m hm).swap
      rwa [Nat.sub_add_cancel (by omega)] at h1

theorem open_of_odd {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n) (hmo : Odd m) (hno : Odd n) : Open m n := by
  have h5 := open_rows (by norm_num) open_five_five open_five_seven open_five_nine n hn hno
  have h7 := open_rows (by norm_num) open_five_seven.swap open_seven_seven open_seven_nine n hn hno
  have h9 := open_rows (by norm_num) open_five_nine.swap open_seven_nine.swap open_nine_nine n hn hno
  exact (open_rows hn h5.swap h7.swap h9.swap m hm hmo).swap

/-- **Boards with both sides at least 5.** There is a closed knight's tour exactly if the number of squares is even. And
there is always a tour. -/
theorem closed_tour_iff {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n) :
    ((∃ L, IsClosedTour m n L) ↔ Even (m * n)) ∧ ∃ L, IsTour m n L := by
  refine ⟨⟨fun h => ?_, fun h => (closed_of_even hm hn h).isClosedTour⟩, ?_⟩
  · by_contra ho
    exact no_closed_tour (Nat.not_even_iff_odd.1 ho) h
  · rcases Nat.even_or_odd (m * n) with h | h
    · obtain ⟨L, hL⟩ := (closed_of_even hm hn h).isClosedTour
      exact ⟨L, hL.1⟩
    · obtain ⟨h1, h2⟩ := Nat.odd_mul.1 h
      exact (open_of_odd hm hn h1 h2).isTour

end LeanBoard.Knight
