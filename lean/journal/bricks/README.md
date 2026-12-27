# Bricks in boxes: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `bricks`.

- **Known before starting:** yes, N. G. de Bruijn, 1969. We could not open the paper. We know the theorem from arXiv math/0501170 and from Wikipedia.
- **Proved in a prover before us:** one direction, in every dimension, twice, in Lean: `TuriMath/de-bruijn-brick-theorem` and
  `miolini/xerj-math-formalizations`, both of December 2026. The second one has “exactly if” in the plane too. We found no proof of “exactly if” beyond
  the plane, and none about bricks that are not harmonic. We could not search inside all files of GitHub, nor in the Palomar registry.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal | harmonic bricks, for example 1 by 2 by 4 | `research/lean/next-candidates.md`, section AG | Antigravity |
| Search | one direction exists in Lean; a short proof about the other bricks | `research/lean/lamps-bricks-pegs-prior-art.md`, section AG | a subagent of Claude |
| Definitions and statement | every number of dimensions, and exactly the harmonic bricks | `lean/LeanBoard/Defs/Bricks.lean`, `Statements/Bricks.lean` | Claude |
| What harmonic bricks cannot fill | complex weights, and the marriage theorem of Hall | `lean/LeanBoard/Bricks/Harmonic.lean` | Claude |
| What bricks can fill | multiples, and a box for every other brick | `lean/LeanBoard/Bricks/Boxes.lean` | Claude |
| Attack | sound, in dimension 0, 1 and 2 too; its own program agreed on 17 small boxes | `research/lean/bricks-attack.md` | Antigravity |
| Board | the entry, the cards and the page | | a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `7a2292fd` | 2026-12-27, 17:27 | the proposal |
| `617b3c9f` | 2026-12-27, 17:56 | the search |
| `27f142b1` | 2026-12-27, 18:01 | the definitions, the statement, the proof and the tests |
| `b8d409b6` | 2026-12-27, 18:10 | the attack |

## What the facts around it show

| Fact | Shows |
|---|---|
| `six_cube` | bricks of 1 by 2 by 4 do not fill a cube of 6 by 6 by 6, although the volume fits |
| `one_two_three` | bricks of 1 by 2 by 3 fill the box 1 by 5 by 6, which is not a multiple |
| `brick_volume` | a brick has as many cells as the product of its sides, however it is turned |
| `harmonic_iff_chain` | harmonic means that the sides divide each other in a chain |
| `empty_box`, `zero_side` | the condition that all sides are positive is needed |
| `one_brick`, `sticks_out` | a brick fills itself, and not a smaller box |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement.
