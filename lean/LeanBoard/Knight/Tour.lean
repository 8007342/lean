import LeanBoard.Defs.KnightTour

/-!
# Knight's tours

A knight's move always changes the colour of the square. We give the squares signs: `+1` if row plus column is even,
like the corner `(0, 0)`, and `-1` if not. So the signs along a tour alternate.

* `no_closed_tour`: on a board with an odd number of squares the first and the last square of a tour have the same
  colour. So no knight's move leads from the last one to the first.
* `ends_even`: on such a board the signs along the tour add up to the sign of the first square. On the board they add up
  to 1. So a tour starts, and ends, on the colour of the corner. `more_even` says that this colour has one square more.
* `closed_six`, `open_five`: two tours, written out. Lean checks every square and every move.
-/

open KnightTour

namespace LeanBoard.Knight

instance : DecidableRel KnightMove := fun s t => by
  unfold KnightMove
  infer_instance

instance (m n : ℕ) (L : List (ℕ × ℕ)) : Decidable (IsTour m n L) := by
  unfold IsTour
  infer_instance

/-- The sign of a square, for its colour. -/
def sign (s : ℕ × ℕ) : ℤ := (-1) ^ (s.1 + s.2)

lemma sign_eq_one_iff (s : ℕ × ℕ) : sign s = 1 ↔ Even (s.1 + s.2) := neg_one_pow_eq_one_iff_even (by norm_num)

lemma sign_ne_zero (s : ℕ × ℕ) : sign s ≠ 0 := pow_ne_zero _ (by norm_num)

/-- **A knight's move changes the colour.** -/
lemma sign_move {s t : ℕ × ℕ} (h : KnightMove s t) : sign t = -sign s := by
  have h1 : ((s.1 + s.2) + (t.1 + t.2)) % 2 = 1 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases abs_eq (by norm_num) |>.1 h1 with h1 | h1 <;>
      rcases abs_eq (by norm_num) |>.1 h2 with h2 | h2 <;> omega
  have h2 : sign s * sign t = -1 := by
    rw [sign, sign, ← pow_add]
    exact Odd.neg_one_pow (Nat.odd_iff.2 h1)
  have h3 : sign s * sign s = 1 := by
    rw [sign, ← pow_add]
    exact Even.neg_one_pow ⟨_, rfl⟩
  linear_combination sign s * h2 - sign t * h3

/-- Along a list of moves: the sign of the last square, and the sum of all signs. -/
lemma sign_chain (l : List (ℕ × ℕ)) : ∀ a, (a :: l).IsChain KnightMove →
    (∀ b, (a :: l).getLast? = some b → sign b = (-1) ^ l.length * sign a) ∧
      ((a :: l).map sign).sum = if Even l.length then sign a else 0 := by
  induction l with
  | nil => intro a _; simp
  | cons c l ih =>
      intro a h
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
      have hc := sign_move h1
      obtain ⟨h3, h4⟩ := ih c h2
      constructor
      · intro b hb
        rw [List.getLast?_cons_cons] at hb
        rw [h3 b hb, hc, List.length_cons, pow_succ]
        ring
      · rw [List.map_cons, List.sum_cons, h4, hc, List.length_cons]
        by_cases he : Even l.length <;> simp [he, Nat.even_add_one]

lemma tour_nodup {m n : ℕ} {L : List (ℕ × ℕ)} (h : IsTour m n L) : L.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro s
  by_cases hs : s ∈ L
  · exact (h.2.1 s.1 (h.1 s hs).1 s.2 (h.1 s hs).2).le
  · rw [List.count_eq_zero_of_not_mem hs]
    exact Nat.zero_le 1

lemma tour_toFinset {m n : ℕ} {L : List (ℕ × ℕ)} (h : IsTour m n L) :
    L.toFinset = Finset.range m ×ˢ Finset.range n := by
  ext s
  rw [List.mem_toFinset, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨h.1 s, fun hs => List.count_pos_iff.1 ?_⟩
  rw [h.2.1 s.1 hs.1 s.2 hs.2]
  exact one_pos

/-- A tour has as many squares as the board. -/
lemma tour_length {m n : ℕ} {L : List (ℕ × ℕ)} (h : IsTour m n L) : L.length = m * n := by
  rw [← List.toFinset_card_of_nodup (tour_nodup h), tour_toFinset h, Finset.card_product, Finset.card_range,
    Finset.card_range]

/-- **No closed tour on a board with an odd number of squares.** -/
theorem no_closed_tour {m n : ℕ} (hmn : Odd (m * n)) : ¬ ∃ L, IsClosedTour m n L := by
  rintro ⟨L, hL, a, b, ha, hb, hab⟩
  have hlen := tour_length hL
  match L, ha with
  | c :: l, ha =>
    obtain rfl : c = a := by simpa using ha
    rw [List.length_cons] at hlen
    have he : Even l.length := by
      rw [← hlen, Nat.odd_add_one, Nat.not_odd_iff_even] at hmn
      exact hmn
    have h1 := (sign_chain l c hL.2.2).1 b hb
    rw [he.neg_one_pow, one_mul] at h1
    have h2 := sign_move hab
    have h3 := sign_ne_zero c
    omega

/-- On a board with an odd number of squares the signs add up to 1. -/
lemma sum_board {m n : ℕ} (hmn : Odd (m * n)) : ∑ s ∈ Finset.range m ×ˢ Finset.range n, sign s = 1 := by
  obtain ⟨hm, hn⟩ := Nat.odd_mul.1 hmn
  simp only [sign, pow_add]
  rw [Finset.sum_product, ← Finset.sum_mul_sum, neg_one_geom_sum, neg_one_geom_sum]
  simp [Nat.not_even_iff_odd.2 hm, Nat.not_even_iff_odd.2 hn]

/-- **On a board with an odd number of squares, every tour starts and ends on the colour of the corner `(0, 0)`.** -/
theorem ends_even {m n : ℕ} {L : List (ℕ × ℕ)} (hmn : Odd (m * n)) (hL : IsTour m n L) {s : ℕ × ℕ}
    (hs : L.head? = some s ∨ L.getLast? = some s) : Even (s.1 + s.2) := by
  have hlen := tour_length hL
  have hsum : (L.map sign).sum = 1 := by
    rw [← List.sum_toFinset _ (tour_nodup hL), tour_toFinset hL, sum_board hmn]
  match L with
  | [] => simp at hs
  | a :: l =>
    rw [List.length_cons] at hlen
    have he : Even l.length := by
      rw [← hlen, Nat.odd_add_one, Nat.not_odd_iff_even] at hmn
      exact hmn
    obtain ⟨h1, h2⟩ := sign_chain l a hL.2.2
    rw [h2, ite_eq_left he] at hsum
    rw [← sign_eq_one_iff]
    rcases hs with hs | hs
    · obtain rfl : a = s := by simpa using hs
      exact hsum
    · rw [h1 s hs, he.neg_one_pow, one_mul, hsum]

/-- On such a board the colour of the corner has one square more than the other. -/
theorem more_even {m n : ℕ} (hmn : Odd (m * n)) :
    ((Finset.range m ×ˢ Finset.range n).filter fun s => Even (s.1 + s.2)).card =
      ((Finset.range m ×ˢ Finset.range n).filter fun s => ¬ Even (s.1 + s.2)).card + 1 := by
  have h := sum_board hmn
  have neg : ∀ s : ℕ × ℕ, ¬ Even (s.1 + s.2) → sign s = -1 := fun s hs => (Nat.not_even_iff_odd.1 hs).neg_one_pow
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun s => Even (s.1 + s.2)),
    Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) fun s hs => (sign_eq_one_iff s).2 (Finset.mem_filter.1 hs).2,
    Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) fun s hs => neg s (Finset.mem_filter.1 hs).2] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at h
  omega

/-- A closed tour on the board with 6 rows and 6 columns. -/
def six : List (ℕ × ℕ) :=
  [(0, 0), (2, 1), (4, 0), (3, 2), (4, 4), (5, 2), (3, 3), (1, 4), (0, 2), (1, 0), (3, 1), (5, 0),
    (4, 2), (5, 4), (3, 5), (2, 3), (1, 5), (0, 3), (1, 1), (3, 0), (5, 1), (4, 3), (5, 5), (3, 4),
    (2, 2), (0, 1), (2, 0), (4, 1), (5, 3), (4, 5), (2, 4), (0, 5), (1, 3), (2, 5), (0, 4), (1, 2)]

/-- A tour on the board with 5 rows and 5 columns. -/
def five : List (ℕ × ℕ) :=
  [(0, 0), (1, 2), (0, 4), (2, 3), (4, 4), (3, 2), (4, 0), (2, 1), (3, 3), (1, 4), (0, 2), (1, 0), (3, 1),
    (4, 3), (2, 4), (0, 3), (1, 1), (3, 0), (4, 2), (3, 4), (1, 3), (0, 1), (2, 2), (4, 1), (2, 0)]

theorem closed_six : IsClosedTour 6 6 six :=
  ⟨by decide +kernel, (0, 0), (1, 2), by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem open_five : IsTour 5 5 five := by decide +kernel

end LeanBoard.Knight
