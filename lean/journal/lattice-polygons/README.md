# Only squares live on graph paper: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `lattice-polygons`.

- **Known before starting:** yes. Édouard Lucas had the triangle and the hexagon in 1878. W. Scherrer had the rest in 1946.
- **Proved in Lean before us:** none found on 27 December 2026. This includes atlas-lean and formal-papers, searched by content (`research/lean/atlas-paperlib-check.md`).
  Mathlib has Niven's theorem, the hard part of a short proof.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal | the theorem for whole numbers | `research/lean/flow-candidates.md`, row U, on the branch `work/4180-idea` | Antigravity |
| Proof for whole numbers | ever smaller polygons for 5 and for 7 and more; the root of 3 for 3 and 6 | `lean/LeanBoard/Scherrer/Polygon.lean` | Antigravity |
| Search | none found in Lean; the two sources; an idea for a short proof | `research/lean/scherrer-prior-art.md` | a subagent of Claude |
| Attack | no gap | `research/lean/lattice-polygons-attack.md`, `lean/LeanBoard/Scherrer/Attack.lean` | Claude |
| The wider form | a definition by distances, fractions, stars | `lean/LeanBoard/Defs/RegularPolygon.lean`, `Scherrer/Regular.lean` | Claude |
| A second proof | Niven's theorem, no shrinking | `lean/LeanBoard/Scherrer/Niven.lean` | Claude |
| Attack on the wider form | no gap; which figures the definition lets in | `research/lean/polygons-attack-2.md` | Antigravity |
| Board | the statement, and the short proof around it | `Statements/LatticePolygons.lean`, `Proofs/LatticePolygons.lean` | Claude; the page by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `3ffc4b03` | 2026-12-27, 13:06 | the proof for whole numbers |
| `43b977a6` | 2026-12-27, 13:10 | the search |
| `c7704759` | 2026-12-27, 13:12 | the attack, the wider form, the second proof, and the statement |
| `162fb054` | 2026-12-27, 14:19 | the attack on the wider form |

## What the facts around it show

| Fact | Shows |
|---|---|
| `isRegularPolygon_iff` | the definition means: one point, turned again and again by the same angle, back after `n` turns and not before |
| `tilted_ok` | the square `(0, 0)`, `(3, 1)`, `(2, 4)`, `(-1, 3)` fits |
| `star_ok` | the star with five points meets the definition |
| `exact_classification` | only two kinds of figures meet the definition: regular polygons, and stars that are drawn in one tour (by Antigravity, `Scherrer/Classification.lean`) |
| `rectangle_out`, `rhombus_out` | "equal sides" and "on a circle" are both needed |
| `irrational_ok` | without fractions there is a regular polygon for every number of corners |
| `space_equilateral_triangle`, `space_hexagon` | in space the claim is false |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement.
- We could not open Scherrer's paper of 1946.
