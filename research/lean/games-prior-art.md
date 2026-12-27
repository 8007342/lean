# Prior art: Conway's soldiers, Fibonacci Nim, kings of a tournament

> **Added on 27 December 2026.** We also searched atlas-lean and formal-papers, by content. No theorem on Conway's soldiers there.
> Commits, words and nearest finds: `research/lean/atlas-paperlib-check.md`.

Date: 27 December 2026. By: Claude (search agent). No second AI has checked this search yet.
We read the text of the files. We built none of the other projects.

All three theorems are known mathematics. All three have been proved by computer before, in whole or in large part.

| Theorem | Source | Earlier computer proof |
|---|---|---|
| Conway's soldiers | J. H. Conway, 1961 | Isabelle, 2022: both halves (rows 4 and 5). In Lean: none found |
| Fibonacci Nim | M. J. Whinihan, 1963 | Lean, December 2026 (atlas-lean): the theorem for every limit |
| Kings of a tournament | H. G. Landau, 1953; three kings: D. L. Silverman and J. W. Moon, 1961 and 1962 | Lean (PaperLib): the whole theorem, with three kings |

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

## 2. Fibonacci Nim

### Sources

| Who | What | Did we open it? |
|---|---|---|
| M. J. Whinihan, Fibonacci Nim, *The Fibonacci Quarterly* 1 (1963), number 4, pages 9 to 13 | The game, who wins, and a winning strategy | No, the host cut the connection |
| R. E. Gaskell, Oregon State University | Invented the game, as Whinihan writes | Known to us from Wikipedia and from a search result of ProofWiki |
| U. Larsson, S. Rubinstein-Salzedo, Grundy values of Fibonacci nim, *International Journal of Game Theory* 45 (2016), arXiv:1410.0332 | States the theorem as Whinihan's, and proves it again | Yes, the arXiv source |
| The same, Global Fibonacci nim, *International Journal of Game Theory* 47 (2018), arXiv:1509.08527 | States: "The first player has a winning strategy if and only if n is not a Fibonacci number", with Whinihan's name | Yes, the arXiv source |

There is another game with the same name: there, a player may take any Fibonacci number of coins. Our game is the one of
Whinihan, where a player may take at most twice as many coins as the other player just took.

### Who should be named

"M. J. Whinihan, 1963". For the game itself: "invented by R. E. Gaskell, as Whinihan writes".

### Lean and elsewhere

| Where | What | How it compares |
|---|---|---|
| Lean: `facebookresearch/atlas-lean`, `library/MathlibExt/GameTheory/FibonacciNim.lean`, at `59c1512`. Pull request 32320 by CharlesArnal, merged 18 December 2026. No `sorry` | For every pile `n` and limit `r`: who has to move loses exactly if `n = 0` or `r` is less than the smallest part of the Zeckendorf split (`isP_iff_threshold`). If `r` is large enough, taking that smallest part wins (`take_least_wins`) | **It holds for every limit, so it covers both halves of our theorem**: take `r = n - 1`. The sentence with "is a Fibonacci number" is not written there; it follows in one short step |
| Lean: `QuantQJ/zeckendorf-game-lean`, `ec969bd` | The Zeckendorf game | Another game |
| Lean: `lefttosolve2/open-math-agents`, `oeis-a001581` | A power series for a sequence of a game with this name | Another theorem |
| Lean: Mathlib, `Mathlib/Data/Nat/Fib/Zeckendorf.lean` | Every number has a Zeckendorf split | A tool for the proof, not the game |

We found no proof in Isabelle, Rocq, HOL Light, Metamath or Mizar; for Rocq and Mizar we could only search the web.

### Advice for the page

- Say near the top that atlas-lean proved the theorem in Lean before us, in December 2026, for every limit.
- What we add: the sentence about Fibonacci numbers itself, a trusted statement of its own, and a proof that "can force a
  win" is the same as "has a winning strategy".

## 3. Kings of a tournament

### Sources

| Who | What | Did we open it? |
|---|---|---|
| H. G. Landau, On dominance relations and the structure of animal societies, III, *Bulletin of Mathematical Biophysics* 15 (1953), 143 to 148 | Every tournament has a king; a team with the most wins is one | No. Moon's book names Landau 1953 for "there is a king"; newer papers also name him for "most wins" |
| D. L. Silverman, Problem 463, *Mathematics Magazine* 34 (1961), 425; solution by J. W. Moon, 35 (1962), 189 | If no team won all its games, there are at least **three** kings | No. Named so in the list of sources of Moon's book |
| J. W. Moon, *Topics on Tournaments*, 1968 | Exercises 3 and 4 after the theorem on scores: one king; three kings, with all arrows turned round | Yes, Project Gutenberg, book 42833 |
| S. B. Maurer, The King Chicken Theorems, *Mathematics Magazine* 53 (1980), 67 to 80 | The word "king", and which numbers of kings are possible | No. We know it from later papers |

**Three, not two.** The known theorem says three. A statement with "at least two kings" would be weaker than the known one.
It would also miss the nice point: no tournament has exactly two kings.

**Why three.** Take any team that lost a game, and look only at the teams that beat it. A king among those is a king of
the whole league. Start with a king, take a king among the teams that beat it, and do so once more. The third king is not
the first: the first lost to the second, and the third beat the second.

### Who should be named

"H. G. Landau, 1953" for the first half. "D. L. Silverman (problem, 1961) and J. W. Moon (solution, 1962)" for three kings.
The word "king" comes from S. B. Maurer, 1980.

### Lean and elsewhere

| Where | What | How it compares |
|---|---|---|
| Lean: `google-deepmind/formal-papers` (PaperLib), `PaperLib/Combinatorics/Digraph/Tournament.lean`, at `a83cc06`, 24 December 2026. The parts on kings have no `sorry` | Most wins makes a king (`isKing_of_forall_outDegree_le`); three kings if every team lost a game (`exists_three_isKing_of_forall_inDegree_pos`); never exactly two (`ncard_isKing_ne_two`) | **The whole theorem, in the strong form with three** |
| Lean: `tamnd/math3-lean`, `531be4f` | A player with the largest score is a king, twice (`ogr_king`, `landau_king`) | The first half |
| Lean: `lefttosolve2/open-math-agents`, a reduction for `opg-monochromatic-reachability-vs-rainbow-triangles` | The first half, inside a proof about coloured arrows | The first half, for its own use |
| Lean: `TauCetiProject/TauCetiRoadmap`, pull request 4765, open since 8 December 2026 | A plan for all of this, three kings included | A plan with `sorry`; it names PaperLib |
| Lean: `facebookresearch/atlas-lean`, pull request 46987, open since 12 December 2026 | Its text says: most wins makes a king; one king only if a team beats all; two kings imply a third | Not merged; we read only its text |
| Lean: `cslib-community/cslib-frontier`, `LandauScore.lean` | Which lists of scores are possible (Landau 1953) | Another theorem of the same paper |

We found no proof in Isabelle, Rocq, HOL Light, Metamath or Mizar; for Rocq and Mizar we could only search the web.

### Advice

- State the theorem with three kings, or leave it out.
- If it becomes a page, PaperLib belongs near the top: it has the whole theorem.

## Where we searched

On 27 December 2026, the full text of all files, for names and for shapes of the statements:

- Mathlib with Archive, Counterexamples and docs, `4aa7503`; its issues and pull requests by title and text.
- `lefttosolve2/open-math-agents`, `6ba7b68` or later (239,497 files).
- `google-deepmind/formal-conjectures`, `e7ca89f`; `ChironTheCentaur/formal-conjectures-proofs`, `3ebbe22`.
- `cslib-community/cslib-frontier`, `40cc929`; `leanprover/cslib`, `2fd7d77`.
- `rjwalters/lean-genius`, `cdf4f0f`; `dwrensha/compfiles`, `4c1009c`.
- Tau Ceti, `28c6021`; its roadmap, by the search of GitHub.
- `google-deepmind/formal-papers` (PaperLib), `a83cc06`.
- `facebookresearch/atlas-lean`, `59c1512`: the text of all 74,815 Lean files in `library`, and its pull requests by the search of GitHub.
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
