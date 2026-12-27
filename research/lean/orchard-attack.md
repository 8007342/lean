# Attack on "hidden squares of any size in the orchard"

- **Date:** 27 December 2026. **Attacker:** Claude (Anthropic). **Proof by:** Antigravity (Google), `work/4168-orch` at `c2af29ad`.
- **Files:** `lean/LeanBoard/Orchard/{Hidden,Test}.lean`. We read both line by line.

## Verdict: it stands

No gap found. The hostile tests are in `lean/LeanBoard/Orchard/Attack.lean`, and more than was asked is in `Cube.lean`.

**Built:** all files and the trusted pair, one by one with `lean`. Not run here: `lake build` and `check_proofs.lua`.
**Axioms** (`#print axioms` for the theorems and tests): only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `admit`, `native_decide` or added axiom.

## Is "hidden" what a reader expects?

| Question | Answer |
|---|---|
| **A nearer tree on the same line?** | Yes. `blocked_iff_between`: a tree is hidden exactly if some tree lies strictly between the eye and it. This uses Mathlib's own word `Sbtw`, with real numbers. |
| **The form with real numbers** | `blocked_iff_exists_ratio` is right: `0 < t < 1` and `(a, b) = (t x, t y)`. |
| **`a < x` and `b < y`** | One of the two would be enough, because `a y = b x`. Both do no harm and are easier to check. |
| **Is the first tree on a line visible?** | Yes: `front_tree`. So "hidden" is never empty talk: some tree in front is seen. |
| **Trees without width** | Yes, trees are points. With thick trunks (Pólya's orchard) more is hidden. That is another question. The docstring says it. |
| **A tree on an axis** | The definition says "not hidden" for every tree on an axis (`axis_not_counted`). With trees on the axes, `(0, 5)` would stand behind `(0, 1)`. The theorem asks for `x, y ≥ 1`, so this never matters. Trees on the axes could not hide any other tree (`axes_do_not_matter`). |
| **`k = 0`** | Empty: nothing to hide. For `k = 1` the tree `(2, 2)` will do. |

## "Before (14, 20)"

`no_hidden_two_square_before_14_20` compares the sum `x + y` of the first corner, and its docstring says so. "Before" alone would be too wide for a page.
**New: `nearest_two_square`.** By the straight distance `(14, 20)` is the nearest too, with `14² + 20² = 596`, and only its mirror picture `(20, 14)` is as near. So a page may say "the nearest". A quick count by a script, not a proof, gives `(14, 35)` as the next one, a good deal farther out.

## More than was asked

| Theorem in `Cube.lean` | What it says |
|---|---|
| `exists_hidden_cube` | In every number `d` of directions there is a hidden cube with `k` trees along each side. |
| `hidden_square_with_bound` | The first corner is at most at the product of the first `k²` primes, in both coordinates. For `k = 2` this is 210 (`bound_two`), and the nearest is at 14 and 20. So the bound is far from the best. For `k = 3` it is already 223,092,870. |
| `hidden_square_far_out` | Beyond every distance there are more of them. |
| `hidden_rectangle` | Rectangles too. |

## Remarks

1. The share of visible trees, `6/π²`, is not proved here. The docstring says so and names Hardy and Wright, theorem 332. We give that number from memory and did not open the book. Please check it.
2. The proof with `d = 2` in `Cube.lean` does not use Antigravity's proof of the square. It is a second proof by the same idea.
3. Prior art is left open in the statement: one line, to be filled from `work/4170-osrc`.
