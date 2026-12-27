# Attack on the dominoes with missing squares

- **Date:** 27 December 2026. **Attacker:** Claude (Anthropic). **Proof:** Antigravity (Google), `f27e5dd3` on `work/4261-gomo`.
- **Verdict: it stands.** I read the definitions, the lemma with two new rows, the way back, the program that checks the small boards,
  and the main proof. I found no gap. I did not read the 65 written coverings one by one. Lean checks them, and also that they are enough.
- **Not independent in one point:** the short argument with two new rows came from another Claude, in `domino-prior-art.md`.

## Checked with another program

A Lua program that shares nothing with the Lean files looked at every board with sides from 2 to 6.
It searched for a largest matching of dark and light squares, and did not use the argument of the proof.

| Missing squares | Boards with the right numbers | Cannot be covered |
|---|---|---|
| at most 3 | 2,274 (a board and its turned copy count once) | 0 |
| 4, on 4 by 4 | not counted | 80 |
| 4, on 2 by 3 | not counted | 2 |
| 4, on 2 by 2 | nothing is left | 0 |

## What I added

- A statement for readers, `lean/LeanBoard/Defs/Dominoes.lean`, and the proof that it says the same (`lean/LeanBoard/Gomory/Link.lean`).
- **Three is the limit, on every board and not only in two examples.** On every board with an even number of squares, except 2 by 2,
  some four missing squares make it impossible, although the numbers are right (`four`).
  On a board with an odd number of squares four missing squares never leave equal numbers. So nothing is claimed there.

## Limits

- Sides of 1 are not covered by the theorem. `one_by_four_fail` in `lean/LeanBoard/Gomory/Test.lean` shows that part 1 would be false there.
- Two missing squares are not new in Lean, and three follow from an earlier theorem on paths. See `domino-prior-art.md`.
- No person has read the proof yet.
