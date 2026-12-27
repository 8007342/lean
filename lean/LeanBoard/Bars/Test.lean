import LeanBoard.Bars.Tiling

/-!
# Tests for De Bruijn's `1 × k` bar-tiling theorem

* `tileable_k_eq_one`: every `a × b` rectangle is tileable by `1 × 1` bars.
* `tileable_empty_a`, `tileable_empty_b`: empty boards (`a = 0` or `b = 0`) are tileable.
* `explicit_2x3_by_3`, `explicit_2x4_by_2`: hand-built `Finset (Bar k)` tilings proving the
  definition works directly without invoking `debruijn_bar_tiling`.
* `tileable_4_6_2`, `tileable_6_4_4`: positive cases from the theorem.
* `not_tileable_6_6_4`: killer area-divisible counterexample (`4 ∣ 36` yet `¬ TileableByBars 6 6 4`).
* `color_counts_6x6`: the `6 × 6` board has `9, 10, 9, 8` squares of diagonal colors `0, 1, 2, 3 mod 4`.
* `not_tileable_5_5_3`, `not_tileable_3_5_2`: additional impossible boards.
* `zero_bar_empty_only`: `k = 0` tiles only empty rectangles.
-/

namespace LeanBoard.Bars.Test

/-- Every `a × b` rectangle can be tiled by `1 × 1` bars. -/
theorem tileable_k_eq_one (a b : ℕ) : TileableByBars a b 1 :=
  (debruijn_bar_tiling le_rfl).2 (Or.inl (one_dvd a))

/-- An empty board with `a = 0` rows is tileable by `1 × k` bars for every `k ≥ 1`. -/
theorem tileable_empty_a (b k : ℕ) (hk : 1 ≤ k) : TileableByBars 0 b k :=
  (debruijn_bar_tiling hk).2 (Or.inl (dvd_zero k))

/-- An empty board with `b = 0` columns is tileable by `1 × k` bars for every `k ≥ 1`. -/
theorem tileable_empty_b (a k : ℕ) (hk : 1 ≤ k) : TileableByBars a 0 k :=
  (debruijn_bar_tiling hk).2 (Or.inr (dvd_zero k))

/-- Hand-built tiling of a `2 × 3` rectangle by two horizontal `1 × 3` bars. -/
theorem explicit_2x3_by_3 : TileableByBars 2 3 3 := by
  refine ⟨{Bar.horiz 0 0, Bar.horiz 1 0}, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · decide
    · decide
    · exact absurd rfl hxy
  · decide

/-- Hand-built mixed tiling of a `2 × 4` rectangle (two vertical and two horizontal `1 × 2` bars). -/
theorem explicit_2x4_by_2 : TileableByBars 2 4 2 := by
  refine ⟨{Bar.vert 0 0, Bar.vert 0 1, Bar.horiz 0 2, Bar.horiz 1 2}, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | decide
  · decide

theorem tileable_4_6_2 : TileableByBars 4 6 2 :=
  (debruijn_bar_tiling (by norm_num)).2 (Or.inl (by norm_num))

theorem tileable_6_4_4 : TileableByBars 6 4 4 :=
  (debruijn_bar_tiling (by norm_num)).2 (Or.inr (by norm_num))

/-- Killer counterexample: area `36` is divisible by `4`, yet a `6 × 6` board cannot be tiled by `1 × 4` bars. -/
theorem not_tileable_6_6_4 : 4 ∣ 6 * 6 ∧ ¬ TileableByBars 6 6 4 := by
  refine ⟨by norm_num, fun h => ?_⟩
  rcases (debruijn_bar_tiling (by norm_num)).1 h with h1 | h2
  · norm_num at h1
  · norm_num at h2

/-- Diagonal stripe counts on the `6 × 6` board modulo `4`: `(9, 10, 9, 8)`. -/
theorem color_counts_6x6 :
    ((rect 6 6).filter (fun p => (p.1 + p.2) % 4 = 0)).card = 9 ∧
    ((rect 6 6).filter (fun p => (p.1 + p.2) % 4 = 1)).card = 10 ∧
    ((rect 6 6).filter (fun p => (p.1 + p.2) % 4 = 2)).card = 9 ∧
    ((rect 6 6).filter (fun p => (p.1 + p.2) % 4 = 3)).card = 8 := by
  decide

theorem not_tileable_5_5_3 : ¬ TileableByBars 5 5 3 := by
  intro h
  rcases (debruijn_bar_tiling (by norm_num)).1 h with h1 | h2
  · norm_num at h1
  · norm_num at h2

theorem not_tileable_3_5_2 : ¬ TileableByBars 3 5 2 := by
  intro h
  rcases (debruijn_bar_tiling (by norm_num)).1 h with h1 | h2
  · norm_num at h1
  · norm_num at h2

theorem zero_bar_empty_only : ¬ TileableByBars 1 1 0 ∧ TileableByBars 0 5 0 := by
  simp [tileable_zero_iff]

end LeanBoard.Bars.Test
