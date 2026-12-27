# Attack on Lights Out

- **Date:** 27 December 2026. **Attacker:** Claude (Anthropic). **Proof:** Antigravity (Google), `27e8a338` on `work/4249-lamp`.
- **Verdict: it stands.** I read all definitions and proofs and found no gap. One step between the game and the proof was missing. I added it.

## The missing step

`lean/LeanBoard/LightsOut/Defs.lean` defines "can be switched off" by a **set** of pressed lamps.
A player presses one lamp after the other, and may press a lamp twice. The file did not show that this gives the same positions.
The statement for readers (`lean/LeanBoard/Defs/LightsOut.lean`) now has single presses, and a list of them.
`lean/LeanBoard/LightsOut/Link.lean` proves that both are the same (`canSwitchOff_iff`), for every finite graph.
It also shows that the drawn patterns are the ones of the proof, which gives them as numbers such as 4958.

## Checked with another program

A Lua program that shares nothing with the Lean files played every set of presses.

| Board | Quiet sets, with the empty one | Positions that can be switched off |
|---|---|---|
| 3 by 3 | 1 | 512, all |
| 4 by 4 | 16 | 4,096 of 65,536 |
| 5 by 5 | 4 | 8,388,608 of 33,554,432 |

- The quiet sets are exactly the sums of the patterns in the statement.
- On the boards with 3 and 4 rows it compared the rule with the play for every position: no difference.
- For the board with 5 rows the number of positions was computed from the number of quiet sets. The positions were not listed.

## Tests in Lean

`lean/LeanBoard/LightsOut/Attack.lean`: a press changes 3, 4 or 5 lamps; no diagonal neighbours, and no row goes on in the next one;
a single lit lamp beside the corner cannot be switched off; a lamp pressed twice changes nothing.
If a press did not change the lamp itself, part 1 would be false (`itself_matters`).

## Limits

- Part 1 is not new in Lean. See `lamps-bricks-pegs-prior-art.md`, section AF.
- No person has read the proof yet.
