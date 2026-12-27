import LeanBoard.Defs.BarTiling
import LeanBoard.Bars.Colours

/-!
# Bars on a board

The proof is by Antigravity (Google), in `LeanBoard/Bars/Tiling.lean`, with roots of unity. This is the known proof.
Claude (Anthropic) attacked it, wrote the definition in `Defs/BarTiling.lean`, and proved that both definitions say
the same. A second proof of the hard half, which only counts colours, is in `LeanBoard/Bars/Colours.lean`. The hostile
tests are in `LeanBoard/Bars/Attack.lean`.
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
theorem bar_tiling (a b k : ℕ) : CanTile a b k ↔ k ∣ a ∨ k ∣ b :=
  LeanBoard.Bars.canTile_iff_dvd a b k

end BarTiling
