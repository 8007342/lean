import LeanBoard.Defs.BarTiling

/-!
# Statement: bars on a board

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Stated for this project, with the definition in `LeanBoard/Defs/BarTiling.lean`.

Known mathematics, not new. N. G. de Bruijn, 1969, and D. A. Klarner, 1969. We opened neither paper. We know them from
F. Ardila and R. Stanley, "Tilings", arXiv math/0501170. The hard half ("only if") was proved in Lean before us, for
every board and for more general tiles: `dvd_width_or_dvd_height_of_isPerfectlyTileableBy` in
https://github.com/google-deepmind/formal-papers, `PaperLib/Combinatorics/BoardTiling/RectTiling.lean`, December 2026.
More in section 1 of `research/lean/bars-polynomial-prior-art.md`.
-/

namespace BarTiling

/-- **Bars on a board** (N. G. de Bruijn and D. A. Klarner, both 1969). Take a board with `a` rows and `b` columns,
and bars of `k` squares in a line. The bars may lie flat or stand upright. **They can cover the board, without gaps
and without overlaps and without sticking out, exactly if `k` divides `a` or `k` divides `b`.** (`k ∣ a` is read "`k`
divides `a`".)

One half is easy: if `k` divides one side, lay all bars along that side. The other half is the surprise. A board with 6
rows and 6 columns has 36 squares, and 36 is divisible by 4. But bars of 4 squares cannot cover it, because 4 does not
divide 6. However one mixes flat and upright bars, it does not work.

Mixed tilings do exist where one side is divisible: 3 rows and 2 columns, with one flat bar of 2 squares and two upright
ones. Our tests prove these examples (`LeanBoard/Bars/Attack.lean`).

The theorem also holds for `k = 0`: bars without squares cover only an empty board, and 0 divides only 0. -/
theorem bar_tiling (a b k : ℕ) : CanTile a b k ↔ k ∣ a ∨ k ∣ b := by
  sorry

end BarTiling
