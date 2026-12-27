# Prior art: Conway's soldiers, Fibonacci Nim, kings of a tournament

Date: 27 December 2026. By: Claude (search agent). No second AI has checked this search yet.
We read the text of the files. We built none of the other projects.

All three theorems are known mathematics. All three have been proved by computer before, in whole or in large part.

| Theorem | Source | Earlier computer proof |
|---|---|---|
| Conway's soldiers | J. H. Conway, 1961 | Isabelle, 2022: both halves (rows 4 and 5). In Lean: none found |

## 1. Conway's soldiers

### Sources

| Who | What | Did we open it? |
|---|---|---|
| J. H. Conway, 1961 | The puzzle, and the proof that row 5 cannot be reached | No paper by Conway found. The year comes from Bell, Hirschberg and Guerrero-Garcia; their source is a personal message of John Beasley |
| R. Honsberger, *Mathematical Gems II*, 1976, chapter 3, pages 23 to 28 | "Apparently" the first appearance in print | No. Named so by Bell and others |
| E. Berlekamp, J. Conway, R. Guy, *Winning Ways*, 1982; 2nd edition, volume 4, 2004, chapter 23 | The puzzle and the weights | No. OEIS A014225 names page 715 of the 1982 edition for the numbers 2, 4, 8, 20 |
| J. Beasley, *The Ins and Outs of Peg Solitaire* (Bell and others use the 1992 edition) | The smallest armies: 2, 4, 8 and 20 | No. Named so by Bell and others |
| M. Aigner, Moving into the desert with Fibonacci, *Mathematics Magazine* 70 (1997), 11 to 21 | Exactly four armies of 20 reach row 4, not counting mirror images | No. Named so by Bell and others |
| G. Bell, D. Hirschberg, P. Guerrero-Garcia, The minimum size required of a solitaire army, *Integers* 7 (2007), G07, arXiv:math/0612612 | Summary of all this, and smallest armies for other kinds of jumps | Yes, the arXiv source |

**The year 1961.** It is the usual year. It rests on a personal message, not on a paper of 1961. Wikipedia gives the same
year; on its talk page a reader asked for a source in 2016. We can write "J. H. Conway, 1961".

**Is 20 the least number for row 4?** Yes, this is known. Bell and others give 2, 4, 8 and 20 as the smallest armies for the
rows 1 to 4. They name Beasley's book for it. Their own simple bound with weights gives
2, 4, 8 and only 19. So row 4 needs a further argument, and we did not see one in full. We do not know who showed 20 first.
*Winning Ways* had the four numbers in 1982 (OEIS). Our theorem does not claim it, and the page can say so.

**All games with 20 pegs that end with one peg have 19 jumps**, because every jump takes away one peg. Bell and others say
this too. They add that ten *moves* are enough, if several jumps in a row by one peg count as one move.

**Infinite armies.** With finitely many jumps, an infinite army cannot reach row 5 either. The Isabelle proof below shows
it. With infinitely many jumps it is possible (Simon Tatham and Gareth Taylor; we know this from Wikipedia, their page did
not answer).

### Who should be named

"J. H. Conway, 1961" for the puzzle and the theorem. For a book: Berlekamp, Conway and Guy, *Winning Ways*.

### Lean and elsewhere

| Where | What | How it compares |
|---|---|---|
| Isabelle: `Vuenc/Conways-Soldiers-Isabelle`, commit `6cd9073`, 6 January 2022, by Vincent Bürgin. One file, `LeapingFrog.thy`, 1367 lines, no `sorry` | Four theorems on row 5; the last, `initial_coins_cannot_reach_goal_row`, says: from any army, finite or infinite, no finite series of jumps brings a coin to the goal row. Also a game of 19 jumps that brings one of 20 coins to row 4 | **Both main halves of our theorem.** On row 5 it says more: infinite armies too. Not there: separate games for the rows 1 to 3. Its board ends at row 5. This loses nothing: to come above row 5, a peg must start from row 5 or jump over a peg on row 5 |
| Lean: Mathlib issue 6091, "My 100 theorems" (2023) | Conway's soldiers stand on a wish list, number 15 | No proof |
| Lean: `tamnd/math3-lean`, commit `531be4f` | The handbook that belongs to it proves the row 5 half in words (chapter D11, section 3.3). The Lean file for that chapter leaves it out | No Lean proof |
| Lean: `facebookresearch/atlas-lean` | Peg solitaire on graphs is NP-complete; not the soldiers | Another theorem |
| Lean: `lefttosolve2/open-math-agents`, `mo-334113` | Counts the holes of a larger solitaire board | Another theorem |

In Lean we found no proof. We found none in Rocq, HOL Light, Metamath or Mizar either; for Rocq and Mizar we could only search the web.

### Advice for the page

- Say that the theorem is known, and that a computer proof in Isabelle from 2022 has both row 4 and row 5.
- Do not say that we are the first in Lean. Say: "On 27 December 2026 we found no proof in Lean in the places that we searched."
- The sentence "Armies with infinitely many pegs are not covered" is right for our theorem. Add, if there is room: "For
  finitely many jumps the answer is the same, and the Isabelle proof covers it."
- "We do not say here that fewer pegs are not enough" is right too. Add: "It is known that 2, 4, 8 and 20 are the least."

## Where we searched

On 27 December 2026, the full text of all files, for names and for shapes of the statements:

- Mathlib with Archive, Counterexamples and docs, `4aa7503`; its issues and pull requests by title and text.
- `lefttosolve2/open-math-agents`, `6ba7b68` or later (239,497 files).
- `google-deepmind/formal-conjectures`, `e7ca89f`; `ChironTheCentaur/formal-conjectures-proofs`, `3ebbe22`.
- `cslib-community/cslib-frontier`, `40cc929`; `leanprover/cslib`, `2fd7d77`.
- `rjwalters/lean-genius`, `cdf4f0f`; `dwrensha/compfiles`, `4c1009c`.
- Tau Ceti, `28c6021`; its roadmap, by the search of GitHub.
- `google-deepmind/formal-papers` (PaperLib), `a83cc06`.
- `facebookresearch/atlas-lean`, `59c1512`: only the names of its 660,357 files, and its pull requests by the search of GitHub.
- Isabelle: Archive of Formal Proofs of 26 December 2026. HOL Light, `c5a0d88`. Metamath `set.mm`.
- Rocq and Mizar: by web search and the search of GitHub only.
- GitHub repositories by name, and the web.

Two places are new for section 0 of `plan/prior-art.md`: `google-deepmind/formal-papers` and `facebookresearch/atlas-lean`.
Both had finds in this search.

## Limits

- We could not open the books, nor the papers in magazines. Several hosts cut the connection: the *Fibonacci Quarterly*,
  the journal page of *Integers*, Tatham's page and Bell's page.
- The Palomar registry was not searched. It refused our connections in earlier searches.
- GitHub's search does not see every file. A proof in a small repository can be missed.
