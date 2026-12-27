import LeanBoard.Knight.Glue

/-!
# Boards without a closed knight's tour

A closed tour is walked round and round here: `p 0, p 1, p 2, …`, without end (`exists_walk`). Then:

* `no_closed_of_certificate`: a way to see that a board has no closed tour. Take some sets of squares. The walk has to
  leave each of them and to come back, so it crosses the border of each at least twice. Give every square a weight,
  such that every knight's move crosses at most as many borders as its two squares weigh together. Each square is in
  two moves of the tour. So the number of sets is at most the sum of all weights. If it is larger, there is no closed
  tour. A special case: if one takes away `k` squares and more than `k` pieces are left, there is no closed tour.
* `no_closed_one`, `no_closed_two`: boards with 1 or 2 rows.
* `no_closed_four`: boards with 4 rows, by two colourings.
* `no_closed_three_four`, `no_closed_three_six`, `no_closed_three_eight`: three small boards with 3 rows.
-/

open KnightTour

namespace LeanBoard.Knight

/-- A closed tour as a walk without end, which repeats after `N` moves. -/
structure Walk (m n N : ℕ) (p : ℕ → ℕ × ℕ) : Prop where
  pos : 0 < N
  move : ∀ i, KnightMove (p i) (p (i + 1))
  period : ∀ i, p (i + N) = p i
  board : ∀ i, (p i).1 < m ∧ (p i).2 < n
  all : ∀ s : ℕ × ℕ, s.1 < m → s.2 < n → ∃ i, p i = s
  sum : ∀ g : ℕ × ℕ → ℤ, ∑ i ∈ Finset.range N, g (p i) = ∑ s ∈ Finset.range m ×ˢ Finset.range n, g s

theorem exists_walk {m n : ℕ} (h : ∃ L, IsClosedTour m n L) : ∃ N p, Walk m n N p := by
  obtain ⟨L, hL, a, b, ha, hb, hab⟩ := h
  have hN : 0 < L.length := by
    rcases L with _ | ⟨c, l⟩
    · simp at ha
    · simp
  have hlt : ∀ i, i % L.length < L.length := fun i => Nat.mod_lt i hN
  have hsum : ∀ g : ℕ × ℕ → ℤ, ∑ i ∈ Finset.range L.length, g (L[i % L.length]'(hlt i)) = (L.map g).sum := fun g => by
    rw [Finset.sum_range, ← Fin.sum_univ_fun_getElem]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.mod_eq_of_lt i.2]
  refine ⟨L.length, fun i => L[i % L.length]'(hlt i), hN, fun i => ?_, fun i => ?_, fun i => ?_, fun s h1 h2 => ?_,
    fun g => ?_⟩
  · by_cases h : i % L.length + 1 < L.length
    · have e : (i + 1) % L.length = i % L.length + 1 := by rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega),
        Nat.mod_eq_of_lt h]
      simp only [e]
      exact List.isChain_iff_getElem.1 hL.2.2 _ h
    · have h1 : i % L.length = L.length - 1 := by have := hlt i; omega
      have e : (i + 1) % L.length = 0 := by
        rw [← Nat.mod_add_mod, h1, Nat.sub_add_cancel hN, Nat.mod_self]
      simp only [e, h1]
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj] at hb
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hN, Option.some_inj] at ha
      rw [ha, hb]
      exact hab
  · simp only [Nat.add_mod_right]
  · exact hL.1 _ (List.getElem_mem _)
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem (List.count_pos_iff.1 (by rw [hL.2.1 s.1 h1 s.2 h2]; exact one_pos))
    exact ⟨i, by simp only [Nat.mod_eq_of_lt hi, e]⟩
  · rw [hsum, ← tour_toFinset hL, List.sum_toFinset _ (tour_nodup hL)]

namespace Walk

variable {m n N : ℕ} {p : ℕ → ℕ × ℕ}

/-- The sum over the next squares is the same. -/
lemma sum_next (w : Walk m n N p) (g : ℕ × ℕ → ℤ) :
    ∑ i ∈ Finset.range N, g (p (i + 1)) = ∑ i ∈ Finset.range N, g (p i) := by
  have h1 := Finset.sum_range_succ (fun i => g (p i)) N
  have h2 := Finset.sum_range_succ' (fun i => g (p i)) N
  have h3 : p N = p 0 := by simpa using w.period 0
  rw [h3] at h1
  linarith

lemma period_mul (w : Walk m n N p) (i k : ℕ) : p (i + k * N) = p i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← add_assoc, w.period, ih]

/-- What holds for the first `N` moves holds for all. -/
lemma forall_of_lt (w : Walk m n N p) {P : ℕ × ℕ → ℕ × ℕ → Prop} (h : ∀ i < N, P (p i) (p (i + 1))) (i : ℕ) :
    P (p i) (p (i + 1)) := by
  have h1 := h (i % N) (Nat.mod_lt _ w.pos)
  have e : i % N + i / N * N = i := by rw [mul_comm]; exact Nat.mod_add_div i N
  have h2 := w.period_mul (i % N) (i / N)
  have h3 := w.period_mul (i % N + 1) (i / N)
  rw [e] at h2
  rw [show i % N + 1 + i / N * N = i + 1 by omega] at h3
  rwa [h2, h3]

end Walk

/-- 1 if exactly one of the two squares is in the set `S`, so that the move crosses its border, and 0 if not. -/
def cross (S : List (ℕ × ℕ)) (s t : ℕ × ℕ) : ℤ := if S.contains s = S.contains t then 0 else 1

/-- A closed tour crosses the border of a set at least twice, if there are squares inside and outside. -/
lemma two_le_cross {m n N : ℕ} {p : ℕ → ℕ × ℕ} (w : Walk m n N p) {S : List (ℕ × ℕ)}
    (hin : ∃ r < m, ∃ c < n, S.contains (r, c) = true) (hout : ∃ r < m, ∃ c < n, S.contains (r, c) = false) :
    2 ≤ ∑ i ∈ Finset.range N, cross S (p i) (p (i + 1)) := by
  let f : ℕ × ℕ → ℤ := fun s => if S.contains s = true then 1 else 0
  -- the moves that leave `S`
  let u : ℕ → ℤ := fun i => if S.contains (p i) = true ∧ S.contains (p (i + 1)) = false then 1 else 0
  have e : ∀ i, cross S (p i) (p (i + 1)) = 2 * u i - (f (p i) - f (p (i + 1))) := fun i => by
    simp only [cross, u, f]
    cases S.contains (p i) <;> cases S.contains (p (i + 1)) <;> simp
  have hsum : ∑ i ∈ Finset.range N, cross S (p i) (p (i + 1)) = 2 * ∑ i ∈ Finset.range N, u i := by
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, Finset.sum_sub_distrib, w.sum_next f,
      ← Finset.mul_sum]
    ring
  have hu : ∀ i, 0 ≤ u i := fun i => by
    simp only [u]
    split <;> norm_num
  have h1 : 1 ≤ ∑ i ∈ Finset.range N, u i := by
    by_contra! hlt
    have h0 : ∑ i ∈ Finset.range N, u i = 0 := le_antisymm (by omega) (Finset.sum_nonneg fun i _ => hu i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hu i).1 h0
    have stay := w.forall_of_lt (P := fun s t => S.contains s = true → S.contains t = true) fun i hi hs => by
      by_contra ht
      have h3 := h2 i (Finset.mem_range.2 hi)
      simp only [u] at h3
      rw [Bool.not_eq_true] at ht
      simp only [hs, ht, and_self, ite_true] at h3
      exact one_ne_zero h3
    obtain ⟨r, hr, c, hc, hS⟩ := hin
    obtain ⟨r', hr', c', hc', hS'⟩ := hout
    obtain ⟨i, hi⟩ := w.all (r, c) hr hc
    obtain ⟨j, hj⟩ := w.all (r', c') hr' hc'
    have later : ∀ k, S.contains (p (i + k)) = true := fun k => by
      induction k with
      | zero => rw [add_zero, hi]; exact hS
      | succ k ih => exact stay (i + k) ih
    have h4 : i ≤ j + i * N := le_trans (Nat.le_mul_of_pos_right i w.pos) (Nat.le_add_left _ _)
    have h5 := later (j + i * N - i)
    rw [Nat.add_sub_cancel' h4, w.period_mul, hj, hS'] at h5
    exact Bool.false_ne_true h5
  rw [hsum]
  linarith

/-- **How to see that there is no closed tour.** Every set in the list `sets` has a square of the board inside and one
outside. Every knight's move on the board crosses at most as many borders as its two squares weigh together. And there
are more sets than all squares weigh together. -/
theorem no_closed_of_certificate {m n : ℕ} (y : ℕ × ℕ → ℤ) (sets : List (List (ℕ × ℕ)))
    (hin : ∀ S ∈ sets, ∃ r < m, ∃ c < n, S.contains (r, c) = true)
    (hout : ∀ S ∈ sets, ∃ r < m, ∃ c < n, S.contains (r, c) = false)
    (hmove : ∀ r < m, ∀ c < n, ∀ r' < m, ∀ c' < n, KnightMove (r, c) (r', c') →
      (sets.map fun S => cross S (r, c) (r', c')).sum ≤ y (r, c) + y (r', c'))
    (hsum : ∑ s ∈ Finset.range m ×ˢ Finset.range n, y s < sets.length) : ¬ ∃ L, IsClosedTour m n L := by
  intro h
  obtain ⟨N, p, w⟩ := exists_walk h
  have h1 : ∑ i ∈ Finset.range N, (sets.map fun S => cross S (p i) (p (i + 1))).sum ≤
      ∑ i ∈ Finset.range N, (y (p i) + y (p (i + 1))) := Finset.sum_le_sum fun i _ =>
    hmove _ (w.board i).1 _ (w.board i).2 _ (w.board (i + 1)).1 _ (w.board (i + 1)).2 (w.move i)
  rw [Finset.sum_add_distrib, w.sum_next y, w.sum y] at h1
  have h2 : 2 * (sets.length : ℤ) ≤ ∑ i ∈ Finset.range N, (sets.map fun S => cross S (p i) (p (i + 1))).sum := by
    clear h1 hsum hmove
    induction sets with
    | nil => simp
    | cons S l ih =>
        have h3 := ih (fun S hS => hin S (List.mem_cons_of_mem _ hS)) fun S hS => hout S (List.mem_cons_of_mem _ hS)
        have h4 := two_le_cross w (hin S List.mem_cons_self) (hout S List.mem_cons_self)
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
        push_cast
        linarith
  linarith

/-! ## One, two and four rows -/

/-- With one row there is no knight's move at all. -/
theorem no_closed_one (n : ℕ) : ¬ ∃ L, IsClosedTour 1 n L := by
  intro h
  obtain ⟨N, p, w⟩ := exists_walk h
  have h1 := (w.board 0).1
  have h2 := (w.board (0 + 1)).1
  have h3 := w.move 0
  unfold KnightMove at h3
  rw [show (p 0).1 = 0 by omega, show (p (0 + 1)).1 = 0 by omega] at h3
  norm_num at h3

/-- With two rows, the only move from the corner `(0, 0)` goes to `(1, 2)`. So a tour cannot come back another way. As a
certificate: the sets are the corner, and the corner with `(1, 2)`. Only `(1, 2)` has a weight, and it is 1. -/
theorem no_closed_two {n : ℕ} (hn : 2 ≤ n) : ¬ ∃ L, IsClosedTour 2 n L := by
  refine no_closed_of_certificate (fun s => if s = (1, 2) then 1 else 0) [[(0, 0)], [(0, 0), (1, 2)]] ?_ ?_ ?_ ?_
  · intro S hS
    refine ⟨0, by norm_num, 0, by omega, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl <;> decide
  · intro S hS
    refine ⟨0, by norm_num, 1, by omega, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl <;> decide
  · intro r hr c hc r' hr' c' hc' h
    have h1 : (c' = c + 2 ∨ c = c' + 2) ∧ r + r' = 1 := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases (abs_eq (by norm_num)).1 h1 with h1 | h1 <;> rcases (abs_eq (by norm_num)).1 h2 with h2 | h2 <;>
          simp only at h1 h2 <;> omega
      · rcases (abs_eq (by norm_num)).1 h1 with h1 | h1 <;> simp only at h1 <;> omega
    obtain ⟨h1, h2⟩ := h1
    have h3 : (r = 0 ∧ r' = 1) ∨ (r = 1 ∧ r' = 0) := by omega
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h1 with rfl | rfl
    · by_cases h0 : c = 0 <;> simp [cross, h0]
    · by_cases h0 : c' = 2 <;> simp [cross, h0]
    · by_cases h0 : c = 2 <;> simp [cross, h0]
    · by_cases h0 : c' = 0 <;> simp [cross, h0]
  · rw [Finset.sum_ite_eq' (Finset.range 2 ×ˢ Finset.range n) (1, 2) fun _ => (1 : ℤ)]
    split <;> norm_num

/-- `+1` in the two outer rows of four, and `-1` in the two inner ones. -/
def outer (s : ℕ × ℕ) : ℤ := if s.1 = 0 ∨ s.1 = 3 then 1 else -1

/-- **Four rows.** From the outer rows a knight can only go to the inner ones. There are as many outer squares as inner
ones, so a closed tour alternates between outer and inner. It alternates between the two colours of the chessboard as
well. So all outer squares have the same colour, which is false. -/
theorem no_closed_four {n : ℕ} (hn : 2 ≤ n) : ¬ ∃ L, IsClosedTour 4 n L := by
  intro h
  obtain ⟨N, p, w⟩ := exists_walk h
  have hle : ∀ i, outer (p i) + outer (p (i + 1)) ≤ 0 := fun i => by
    have h1 := (w.board i).1
    have h2 := (w.board (i + 1)).1
    have h3 := w.move i
    have h4 : (p i).1 + 1 = (p (i + 1)).1 ∨ (p (i + 1)).1 + 1 = (p i).1 ∨ (p i).1 + 2 = (p (i + 1)).1 ∨
        (p (i + 1)).1 + 2 = (p i).1 := by
      rcases h3 with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rcases (abs_eq (by norm_num)).1 h3 with h3 | h3 <;> omega
    unfold outer
    split_ifs <;> omega
  have hzero : ∑ i ∈ Finset.range N, (outer (p i) + outer (p (i + 1))) = 0 := by
    rw [Finset.sum_add_distrib, w.sum_next outer, w.sum outer, Finset.sum_product]
    simp [outer, Finset.sum_range_succ]
  have h1 := w.forall_of_lt (P := fun s t => outer s + outer t = 0) fun i hi =>
    (Finset.sum_eq_zero_iff_of_nonpos fun i _ => hle i).1 hzero i (Finset.mem_range.2 hi)
  have same : ∀ i, sign (p i) * outer (p i) = sign (p 0) * outer (p 0) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
        rw [sign_move (w.move i), ← ih]
        linear_combination (-sign (p i)) * h1 i
  obtain ⟨i, hi⟩ := w.all (0, 0) (by norm_num) (by omega)
  obtain ⟨j, hj⟩ := w.all (0, 1) (by norm_num) (by omega)
  have h2 := (same i).trans (same j).symm
  rw [hi, hj] at h2
  norm_num [sign, outer] at h2

/-! ## Three rows and 4, 6 or 8 columns -/

/-- All squares of a board but those in `R`. -/
def rest (m n : ℕ) (R : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((List.range (m * n)).map fun i => (i / n, i % n)).filter fun s => !R.contains s

/-- Take away `(0, 1)` and `(2, 1)`. Three pieces are left. -/
theorem no_closed_three_four : ¬ ∃ L, IsClosedTour 3 4 L :=
  no_closed_of_certificate (fun s => if s = (0, 1) ∨ s = (2, 1) then 1 else 0)
    [[(1, 3)], [(0, 0), (1, 2), (2, 0)], rest 3 4 [(0, 1), (2, 1), (1, 3), (0, 0), (1, 2), (2, 0)]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Take away `(0, 2)` and `(2, 2)`. Three pieces are left: `(1, 0)`, `(1, 4)` and all the others. -/
theorem no_closed_three_six : ¬ ∃ L, IsClosedTour 3 6 L :=
  no_closed_of_certificate (fun s => if s = (0, 2) ∨ s = (2, 2) then 1 else 0)
    [[(1, 0)], [(1, 4)], rest 3 6 [(0, 2), (2, 2), (1, 0), (1, 4)]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The weights for 3 rows and 8 columns. They add up to 6. -/
def weightEight (s : ℕ × ℕ) : ℤ :=
  (([[-1, 1, 1, 0, 0, 1, 1, -1], [-1, 0, 2, 0, 0, 2, 0, -1], [-1, 1, 1, 0, 0, 1, 1, -1]] : List (List ℤ)).getD s.1
    []).getD s.2 0

/-- Seven sets for 3 rows and 8 columns. In words: near the left side the squares
`(2, 1), (0, 0), (1, 2), (2, 0), (0, 1)` follow each other in every closed tour, because the corners have only two
moves. It is the same at the right side. This leaves so little choice that the tour never comes to the six squares of
the third set. -/
theorem no_closed_three_eight : ¬ ∃ L, IsClosedTour 3 8 L :=
  no_closed_of_certificate weightEight
    [[(0, 0), (0, 1), (1, 2), (1, 3), (2, 0), (2, 1)], [(0, 6), (0, 7), (1, 4), (1, 5), (2, 6), (2, 7)],
      [(0, 3), (0, 4), (1, 1), (1, 6), (2, 3), (2, 4)], [(0, 0), (2, 1)], [(0, 6), (2, 7)], [(0, 1), (2, 0)],
      [(0, 7), (2, 6)]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end LeanBoard.Knight
