# Attack on "only squares live on graph paper"

- **Date:** 27 December 2026. **Attacker:** Claude (Anthropic). **Proof by:** Antigravity (Google), `work/4181-scho` at `3ffc4b03`.
- **Files:** `lean/LeanBoard/Scherrer/{Polygon,Test}.lean`. We read both line by line.
- **Prior art:** `scherrer-prior-art.md`. The theorem is known, not new.

## Verdict: it stands

No gap found. The trusted pair says more than the first version: corners may be fractions, and stars are included.

**Built:** all files and the trusted pair, one by one with `lean`. Not run here: `lake build` and `check_proofs.lua`.
**Axioms** (`#print axioms` for the main theorems and all tests in `Attack.lean`): only `propext`, `Classical.choice`, `Quot.sound`. No `sorry` outside the statement file, no `admit`, `native_decide` or added axiom.

## What we tried

| Attack | Result |
|---|---|
| **Does the definition with cosine and sine catch every regular polygon?** | Yes, all ordinary ones: any centre, any size, any turn, both directions. It leaves out the stars. |
| **Does it catch anything else?** | No. The points are `n` different ones at equal steps on a circle of positive radius. |
| **Is the direction `σ` needed?** | No. Counting backwards gives the other direction. It does no harm. |
| **Stars** | The theorem is true for them, and now proved. The corners of a star are those of an ordinary polygon in another order. |
| **From the last corner to the first** | Correct. `edges_of_polygon` treats this step as its own case and uses that a full turn changes nothing. |
| **The descent for 5** | Correct. The new sides are `e(k+1) + e(k+4)`, which is `e(k)` times `2 cos 72°`, a number between 0 and 1. So they are whole, not zero and shorter. |
| **The descent for 7 and more** | Correct. The factor is `2 sin(180°/n)`, less than 1 exactly from 7 on. The proof shows that the new sides are not zero. |
| **3 and 6** | Correct. The sine of the turn would be a fraction, but it is half the root of 3. |

## The weak place in the tests

The tests in space use squared distances and not the definition, which is for the plane only. For the triangle that is enough: three equal sides. For the hexagon the file did not show that the figure is regular.
**New: `space_hexagon`.** All distances between the six corners are those of a regular hexagon in the plane, one that meets the trusted definition. So the two are congruent.

## The trusted form

We weighed two forms, and chose a third.

| Form | For a reader with school geometry |
|---|---|
| cosine and sine | One must know the circle formula and check centre, radius, start angle and direction. |
| the turn written out | Shorter, but still needs the turn by `360°/n`, and leaves out the stars. |
| **distances only (chosen)** | At least three corners, all different, on one circle, all sides equally long. This is what a school book says. |

It is in `lean/LeanBoard/Defs/RegularPolygon.lean`, and **it needs a lock too**. Two theorems in `Scherrer/Regular.lean` tie it to the other forms:

- `isRegularPolygon_iff`: it means exactly "one point, turned again and again by the same angle, back after `n` turns and not before".
- `circle_isRegular`: every polygon given by cosine and sine meets it.

The tests in `Scherrer/Attack.lean`:

| Test | What it shows |
|---|---|
| `square_ok`, `tilted_ok` | two squares on the grid meet the definition |
| `four_is_square` | `n = 4` does mean a square: equal sides, equal diagonals, a right angle |
| `back_and_forth` | without "all different", going to and fro between two points would count as a hexagon |
| `rectangle_out`, `rhombus_out` | "equal sides" and "on a circle" are both needed |
| `star_ok` | the star with five points is included |
| `irrational_ok` | for every `n ≥ 3` there is a regular polygon with real corners, so "fractions" is needed |

## Fractions, and a second proof

- `eq_four_of_rational` (`Scherrer/Regular.lean`): multiply by a common denominator, renumber the corners of a star, and use Antigravity's theorem. The trusted proof uses this one.
- `eq_four_by_niven` (`Scherrer/Niven.lean`): the same statement by Niven's theorem from Mathlib, the short way from `scherrer-prior-art.md`. Cosine and sine of the turn are both fractions, so one of them is 0. It covers fractions and stars at once. It shares only `isRegularPolygon_iff` with the first proof.

## Remarks

- The step from distances to turns, the fractions, the stars and the second proof are by the attacker. **Nobody has attacked them yet.**
- A page should say that the pictures of ever smaller polygons belong to the proof that the trusted file uses.
- The name "Scherrer's theorem" alone is not quite right: Lucas had the triangle and the hexagon in 1878. The docstring names both.
- In `Polygon.lean` we only broke one line that was too long.
