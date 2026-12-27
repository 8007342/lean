import LeanBoard.Knight.Cycle
import LeanBoard.Knight.Large

/-!
# Which boards have a closed knight's tour

* `Three n`: a closed tour with 3 rows and `n` columns that can be glued. `Three.add_four`: a strip with 4 columns can
  be glued to the right of it. The strip itself has a tour, and no closed one.
* `three_ten`, `three_twelve`: two tours, written out. Lean checks every square and every move.
* `closed_iff`: **the whole answer.** Let `1 ≤ m ≤ n`. There is a closed tour exactly if none of these holds: `m · n` is
  odd; `m` is 1, 2 or 4; `m` is 3 and `n` is 4, 6 or 8.
* `closed_swap`: rows and columns may be exchanged. So `m ≤ n` is no restriction.

The theorem is known (A. J. Schwenk). We have not opened his paper. The proof here is our own.
-/

open KnightTour

namespace LeanBoard.Knight

/-- A closed tour with 3 rows and `n` columns that has the step between `(2, n - 2)` and the corner `(0, n - 1)`. -/
def Three (n : ℕ) : Prop :=
  ∃ T, Covers 3 n T ∧ T.IsChain KnightMove ∧ Has T (2, n - 2) (0, n - 1) ∧
    ∃ a b, T.head? = some a ∧ T.getLast? = some b ∧ KnightMove b a

theorem Three.isClosedTour {n : ℕ} (h : Three n) : ∃ L, IsClosedTour 3 n L := by
  obtain ⟨T, h1, h2, -, h4⟩ := h
  exact ⟨T, isTour_iff.2 ⟨h1, h2⟩, h4⟩

/-- A tour of the strip with 3 rows and 4 columns, from `(1, 0)` to `(2, 0)`. -/
def strip : List (ℕ × ℕ) :=
  [(1, 0), (0, 2), (2, 3), (1, 1), (0, 3), (2, 2), (0, 1), (1, 3), (2, 1), (0, 0), (1, 2), (2, 0)]

/-- **Glue 4 columns to the right.** -/
theorem Three.add_four {n : ℕ} (hn : 5 ≤ n) (h : Three n) : Three (n + 4) := by
  obtain ⟨T, h1, h2, h3, a, b, ha, hb, hab⟩ := h
  have c1 : Covers 3 4 strip := by decide +kernel
  have c2 : strip.IsChain KnightMove := by decide +kernel
  have c3 : Has strip (2, 2) (0, 3) := by decide +kernel
  have hx : KnightMove (2, n - 2) (shift n (1, 0)) := by
    refine Or.inl ⟨by norm_num [shift], ?_⟩
    simp only [shift]
    rw [show ((n - 2 : ℕ) : ℤ) - ((n + 0 : ℕ) : ℤ) = -2 by omega]
    norm_num
  have hy : KnightMove (0, n - 1) (shift n (2, 0)) := by
    refine Or.inr ⟨by norm_num [shift], ?_⟩
    simp only [shift]
    rw [show ((n - 1 : ℕ) : ℤ) - ((n + 0 : ℕ) : ℤ) = -1 by omega]
    norm_num
  obtain ⟨T', g1, g2, g3, g4, g5, -⟩ := glue_lists (M := strip.map (shift n)) h2 h3
    ((List.isChain_map _).2 (c2.imp fun _ _ => move_shift n)) rfl rfl hx hy
  refine ⟨T', (h1.append c1).perm g1, g2, ?_, a, b, g3.trans ha, g4.trans hb, hab⟩
  have h := g5 _ _ (c3.map (shift n))
  simp only [shift] at h
  rwa [show n + 2 = n + 4 - 2 by omega, show n + 3 = n + 4 - 1 by omega] at h

/-- A closed tour with 3 rows and 10 columns. -/
def tourTen : List (ℕ × ℕ) :=
  [(0, 0), (2, 1), (0, 2), (1, 0), (2, 2), (1, 4), (0, 6), (1, 8), (2, 6), (0, 5), (2, 4), (0, 3), (1, 1), (2, 3),
    (1, 5), (0, 7), (1, 9), (2, 7), (0, 8), (2, 9), (1, 7), (0, 9), (2, 8), (1, 6), (0, 4), (2, 5), (1, 3), (0, 1),
    (2, 0), (1, 2)]

/-- A closed tour with 3 rows and 12 columns. -/
def tourTwelve : List (ℕ × ℕ) :=
  [(0, 0), (2, 1), (0, 2), (1, 0), (2, 2), (1, 4), (0, 6), (1, 8), (0, 10), (2, 11), (1, 9), (0, 11), (2, 10), (0, 9),
    (1, 11), (2, 9), (1, 7), (2, 5), (0, 4), (2, 3), (1, 1), (0, 3), (2, 4), (1, 6), (2, 8), (1, 10), (0, 8), (2, 7),
    (1, 5), (0, 7), (2, 6), (0, 5), (1, 3), (0, 1), (2, 0), (1, 2)]

theorem three_ten : Three 10 :=
  ⟨tourTen, by decide +kernel, by decide +kernel, by decide +kernel, _, _, rfl, rfl, by decide +kernel⟩

theorem three_twelve : Three 12 :=
  ⟨tourTwelve, by decide +kernel, by decide +kernel, by decide +kernel, _, _, rfl, rfl, by decide +kernel⟩

/-- Three rows, and an even number of columns from 10 on. -/
theorem three_even (k : ℕ) (hk : 5 ≤ k) : Three (2 * k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : k < 7
    · obtain rfl | rfl : k = 5 ∨ k = 6 := by omega
      · exact three_ten
      · exact three_twelve
    · have h1 := (ih (k - 2) (by omega) (by omega)).add_four (by omega)
      rwa [show 2 * (k - 2) + 4 = 2 * k by omega] at h1

/-- **Which boards have a closed knight's tour**, for `1 ≤ m ≤ n`. -/
theorem closed_iff {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : (∃ L, IsClosedTour m n L) ↔
    ¬ (Odd (m * n) ∨ m = 1 ∨ m = 2 ∨ m = 4 ∨ (m = 3 ∧ (n = 4 ∨ n = 6 ∨ n = 8))) := by
  constructor
  · rintro h (ho | rfl | rfl | rfl | ⟨rfl, rfl | rfl | rfl⟩)
    · exact no_closed_tour ho h
    · exact no_closed_one n h
    · exact no_closed_two hmn h
    · exact no_closed_four (by omega) h
    · exact no_closed_three_four h
    · exact no_closed_three_six h
    · exact no_closed_three_eight h
  · intro h
    push Not at h
    obtain ⟨ho, h1, h2, h4, h3⟩ := h
    have he : Even (m * n) := ho
    by_cases h5 : 5 ≤ m
    · exact (closed_of_even h5 (by omega) he).isClosedTour
    · obtain rfl : m = 3 := by omega
      obtain ⟨k, rfl⟩ : 2 ∣ n := ((Nat.even_mul.1 he).resolve_left (by decide)).two_dvd
      have h6 := h3 rfl
      exact (three_even k (by omega)).isClosedTour

/-- Rows and columns may be exchanged. -/
theorem closed_swap {m n : ℕ} (h : ∃ L, IsClosedTour m n L) : ∃ L, IsClosedTour n m L := by
  obtain ⟨L, hL, a, b, ha, hb, hab⟩ := h
  obtain ⟨h1, h2⟩ := isTour_iff.1 hL
  exact ⟨L.map Prod.swap, isTour_iff.2 ⟨h1.swap, (List.isChain_map _).2 (h2.imp fun _ _ => move_swap)⟩, a.swap, b.swap,
    by rw [List.head?_map, ha]; rfl, by rw [List.getLast?_map, hb]; rfl, move_swap hab⟩

end LeanBoard.Knight
