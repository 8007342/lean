# Lights Out: how the proof came about

Written after the run, on 2026-12-27, from the git history and the notes in `research/lean/`. The times are those of the commits (UTC). They say when a
part was recorded, not how long it took. The theorem is on the board as `lights-out`.

- **Known before starting:** yes. That all lamps can be switched off if all are lit is a theorem of Klaus Sutner, 1989. We could not open the paper, and
  read the theorem in arXiv 2201.03452.
- **Proved in a prover before us:** this part, twice, in Lean: `yamagishi-lab/yamagishi-math` (21 November 2026) and `AshishBora/lights-out-lean`
  (27 December 2026). The first also has the general rule and the general count. We found no theorem with the sets and the numbers for 4 or 5 rows. We
  could not search inside all files of GitHub, nor in the Palomar registry.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File | Who |
|---|---|---|---|
| Proposal | all lamps lit on any graph, and the boards with 3, 4 and 5 rows | `research/lean/next-candidates.md`, section AF | Antigravity |
| Search | all lamps lit: twice in Lean before us; the exact boards: none found | `research/lean/lamps-bricks-pegs-prior-art.md`, section AF | a subagent of Claude |
| Proof, any graph | the rule about quiet sets, and all lamps lit | `lean/LeanBoard/LightsOut/Defs.lean` | Antigravity |
| Proof, the boards | which positions, and how many | `lean/LeanBoard/LightsOut/Grids.lean` | Antigravity |
| Attack | it stands; one step between the game and the proof was missing | `research/lean/lights-out-attack.md`, `lean/LeanBoard/LightsOut/Attack.lean` | Claude |
| The missing step | single presses in any order reach the same as a set of presses | `lean/LeanBoard/LightsOut/Link.lean` | Claude |
| Readable statement | one press, a list of presses, the sets drawn with 0 and 1 | `lean/LeanBoard/Defs/LightsOut.lean`, `Statements/LightsOut.lean` | Claude |
| Board | the entry, the cards and the page | | a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `7a2292fd` | 2026-12-27, 17:27 | the proposal |
| `617b3c9f` | 2026-12-27, 17:56 | the search |
| `27e8a338` | 2026-12-27, 17:58 | the proof with sets of presses |
| `f2e52cf1` | 2026-12-27, 18:02 | the statement with single presses, the step between both, and the attack |

## What the facts around it show

| Fact | Shows |
|---|---|
| `press_sizes` | a press changes 3, 4 or 5 lamps |
| `no_wrap` | no diagonal neighbours, and no row goes on in the next one |
| `one_lamp` | the single lamp (0, 1) cannot be switched off, on 4 and on 5 rows |
| `twice` | two presses on the same lamp change nothing |
| `itself_matters` | if a press did not change the lamp itself, a lamp alone could never be switched off |
| `unique_all_ones_3x3` | on 3 rows with all lamps lit, only the corners and the middle work |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- The Lua program of the attack. The report describes it, but it is not in the repository.
- No person has read the statement.
