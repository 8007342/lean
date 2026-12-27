# Attack on "kings of a league"

- **Date:** 27 December 2026. **Attacker:** Claude (Anthropic). **Proof by:** Antigravity (Google), `work/4212-king` at `fe4c8c63`.
- **Files:** `lean/LeanBoard/Kings/{Tournament,Test}.lean`. We read both in full.
- **The theorem:** in a finite league without draws there is a team that has beaten every other team, or has beaten someone who has. Such a team is a king. Without a champion there are at least three kings. Known, not new, and the whole theorem was in Lean before us: section 3 of `games-prior-art.md`.

## Verdict: it stands

No gap found. New: a trusted pair with four parts, the part on champions, and the proof that no league has exactly two kings.

**Built:** all files and the trusted pair, one by one with `lean`.
**Axioms** (`#print axioms` for the main theorems and all tests): at most `propext`, `Classical.choice`, `Quot.sound`. No `sorry` outside the statement file, no `admit`, `native_decide` or added axiom.

## What we tried

| Attack | Result |
|---|---|
| **Is every league a `Tournament`, and the other way round?** | Yes: nobody beats itself, one of two different teams has won, and not both. `toTournament` turns the trusted form into this one. |
| **Most wins makes a king** | Correct. If `u` does not reach `v` in two steps, then `v` has beaten `u` and everyone that `u` has beaten. So `v` has more wins. |
| **The next king** | Correct. Among the teams that have beaten `u`, take the one with the most wins against the others of them. It reaches these in two steps, `u` in one, and all others through `u`. The proof does not need `u` to be a king. |
| **Are the three kings different?** | Yes. The third has beaten the second, and the first has lost to the second. So the third is not the first. |
| **"No team won every game"** | The file says "every team has lost a game". In a league this is the same as "there is no champion", also for a league with one team. |
| **No teams at all** | There is no king then (`no_teams`). The theorem asks for at least one team. |
| **Infinitely many teams** | False there: with teams 0, 1, 2, …, where the larger number wins, there is no king (`infinite_breaks`). |
| **Draws** | False with draws: two teams that drew have no king (`draw_breaks`). |

## The old tests

They were good: exact kings of six small leagues. What was missing: a king without the most wins, "never exactly two", and tests that the conditions are needed. All are new.

| New test | What it shows |
|---|---|
| `three_exactly` | a league of four teams with exactly three kings |
| `king_with_few_wins` | in it, team 3 is a king with 1 win, and team 0 has 2 |
| `win_no_king` | in it, team 2 has 1 win too and is no king |
| `one_exactly`, `two_teams` | exactly one king, the champion |
| `not_exactly_two` (`Link.lean`) | a theorem for all finite leagues: two kings alone cannot happen |

## The trusted pair

`lean/LeanBoard/{Statements,Proofs}/Kings.lean` with `lean/LeanBoard/Defs/Kings.lean`. **Both the statement and the definition file need a lock.** Before we wrote them, no file in `Statements` or `Defs`, no entry in `problems.json` and no page had the name "kings".

1. There is always a king.
2. A team with the most wins is a king.
3. A champion is the only king. **Antigravity's file had only "a champion is a king";** the word "only" is new.
4. Without a champion there are at least three different kings.

Parts 3 and 4 together give "never exactly two".

## What we did not check

- `lake build` and `check_proofs.lua` were not run.
- We opened none of the sources: Landau 1953, Silverman 1961, Moon 1962, Maurer 1980, Moon's book, PaperLib. All we say about them comes from `games-prior-art.md`.
- The definitions, `Link.lean` and `Attack.lean` are by the attacker. **Nobody has attacked them yet.**
- Which numbers of kings are possible (Maurer) is not part of this. We only prove that 2 is not.
