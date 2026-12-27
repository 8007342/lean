# Lamps, bricks and pegs: who proved it before us

Rows AF, AG and AH of `next-candidates.md`. Search of 27 December 2026.
We read every Lean statement named here at its source and searched the files for `sorry` and `axiom`. We did not build any of them.
"None found" means: none found on that day in the places listed at the end.

| Row | In Lean | Outside Lean | What is left in Lean |
|---|---|---|---|
| AF, all lamps lit, every finite graph | yes, 21 November 2026, and again 27 December 2026 | none found | nothing: label "exists" |
| AF, the criterion "orthogonal to the kernel" | yes, 21 November 2026, for every symmetric matrix over a field | none found | nothing in general |
| AF, the 5 by 5 board: kernel of dimension 2 | yes, repository of 13 December 2026 | none found | the two patterns and the number 2²³ |
| AF, the 4 by 4 board | one quiet pattern only | none found | the four patterns and the number 2¹² |
| AG, harmonic brick: box filled, so a multiple | yes, 3 and 13 December 2026, every dimension | none found | nothing: label "exists" |
| AG, "exactly if" | yes in the plane, 13 December 2026 | none found | space, or every dimension |
| AG, the converse: a brick that is not harmonic | none found | none found | this |
| AH, English and French board | none found | none found | all of it |

## AF. Lights Out

### The theorem

Pressing a lamp switches it and its neighbours. Sutner: on every finite graph, the position with all lamps lit can be switched off.

K. Sutner, "Linear cellular automata and the Garden-of-Eden", Mathematical Intelligencer 11, 1989, pages 49 to 53.
**We did not open it**: the server refused the connection. We opened arXiv 2201.03452 (William Boyles).
It says that Sutner shows this "for any G", and it has no further condition.

### The same theorem in Lean

- **`yamagishi-lab/yamagishi-math`**, file `Yamagishi/Paper606.lean`, 21 November 2026, commit `72ecc5c`, on Mathlib:

  ```lean
  theorem all_on_solvable (G : SimpleGraph ι) [DecidableRel G.Adj] :
      ∃ y, (G.adjMatrix (ZMod 2) + 1) *ᵥ y = fun _ => 1
  theorem mem_range_iff {M : Matrix ι ι K} (hM : Mᵀ = M) (v : ι → K) :
      (∃ y, M *ᵥ y = v) ↔ ∀ x, M *ᵥ x = 0 → x ⬝ᵥ v = 0
  ```

  The first is our planned statement. The second is the exact criterion, for a symmetric matrix over any field.
  `card_range` counts the solvable positions: 2 to the power "number of lamps minus dimension of the kernel".
  The author writes that the dimension 2 for the 5 by 5 board is **not** formalized.
- **`AshishBora/lights-out-lean`**, theorem `sutner_f2`, 27 December 2026, commit `95b10fd`, without Mathlib.
  The proof goes through `symm_bool_diag_solvable`: a symmetric matrix over two elements reaches its own diagonal.
  That is the stronger clean form. The graph may then have lamps that do not switch themselves.
  The repository also treats lamps with k states: for every k ≥ 3 some graph fails, and the least size is given.

### The boards 4 by 4 and 5 by 5

| Where | What it has | What it does not have |
|---|---|---|
| `0x-Apollyon/oeis-a353071`, `LightsOut/Main.lean` (repository of 13 December 2026) | `nullity_five : nullity 5 = 2`; also the nullity of square boards modulo 4 | the patterns, the criterion, a count |
| `NOELOO6/lean-conjecture-proofs`, `Conjectures/LightsSizes.lean` | which side lengths can have nullity 2, 4, 6, 8 or 10 | the value for one given board |
| formal-papers, `SimpleGraph/LightsOut/` | one quiet pattern for 4 by 4; none for 3 by 3; when a quiet pattern exists on m by n | the dimension, the criterion, all lamps lit |
| `kushuel-pixel/lean-lights-out-4x4` | the longest shortest solution on 4 by 4 has 7 presses | how many positions are solvable |
| `AshishBora/lights-out-lean` | general theorems, small graphs | these boards |

A quiet pattern is a set of presses that changes nothing. It is an element of the kernel.
The first row is the Palomar entry: `PalomarArchive` on GitHub has a copy, `0x-Apollyon--oeis-a353071--494d92ee9b7f`.
We could not open the Palomar registry itself.

So `card_range` and `nullity_five` together give 2²³ for the 5 by 5 board, but they stand in two repositories with two definitions.
**None found:** one theorem that says "exactly these 2²³ positions", and any count for 4 by 4.

**Our computation** (elimination over two elements, not a proof):

| Board | Rank | Quiet patterns | Solvable positions |
|---|---|---|---|
| 3 by 3 | 9 | 1 | 512, that is all |
| 4 by 4 | 12 | 16 | 4 096 of 65 536, one in 16 |
| 5 by 5 | 23 | 4 | 8 388 608 of 33 554 432, one in 4 |

All quiet patterns are sums of these, row by row, with 1 for a press:

```text
4 by 4   1000 1100 1010 0111    0100 1110 0001 1101
         0010 0111 1000 1011    0001 0011 0101 1110
5 by 5   01110 10101 11011 10101 01110
         10101 10101 00000 10101 10101
```

A position is solvable exactly if it shares an even number of lamps with each pattern in the list.
For a proof without elimination: the first row of presses decides all others. So a quiet pattern is known from its first row, and 16 or 32 cases remain.

Near it: `clavis-systems/sigma-minus-odd-grids-lean` (Lean 4) treats the other game, where a lamp does not switch itself, on grids with odd sides.

## AG. Filling boxes with bricks

### The three theorems

N. G. de Bruijn, "Filling boxes with bricks", American Mathematical Monthly 76, 1969, pages 37 to 40.
**We did not open it**: two university copies refused the connection.
We opened Federico Ardila and Richard Stanley, "Tilings", arXiv math/0501170. Its reference 4 describes the paper. We also opened the Wikipedia article.
The box is A₁ × … × Aₙ and the brick is a₁ × … × aₙ. All sides are whole numbers, and bricks may be turned. Together the two texts say:

1. If the box can be filled, every aᵢ divides some Aⱼ.
2. If a₁ | a₂ | … | aₙ (a **harmonic** brick), every box that can be filled is a **multiple** of the brick.
   Multiple means: the sides can be matched so that each brick side divides its own box side.
3. **The converse.** If the brick is not harmonic, it fills some box that is not a multiple of it.

The filling of a multiple is easy: all bricks lie the same way. So a harmonic brick fills a box exactly if the box is a multiple.
MathWorld states it in that form.

### In Lean

- **`TuriMath/de-bruijn-brick-theorem`**, `Theorems/DeBruijnBrick/Proof.lean`, theorem `main`, 3 December 2026, commit `cab24a0`.
  Theorem 2 in every dimension. Bricks may stand at real positions. The readme says: only this direction, not the converse and not the result on other bricks.
- **`miolini/xerj-math-formalizations`**, `XerjMath/DeBruijnBrick.lean`, 13 December 2026, commit `523600f`:
  - `debruijn_harmonic_brick`: theorem 2 in every dimension, with bricks on whole cells;
  - `card_dvd_box_le`: for every m ≥ 2, at least as many box sides as brick sides are multiples of m;
  - `debruijn_2d_iff`: "exactly if", but only in the plane:

  ```lean
  theorem debruijn_2d_iff {A B a b : ℕ} (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b) (hab : a ∣ b) :
      (∃ tiles : List (BrickTile ![a, b]), IsTiling ![A, B] ![a, b] tiles) ↔
        a ∣ A ∧ a ∣ B ∧ (b ∣ A ∨ b ∣ B)
  ```

These say less than their names may suggest:

- lean-genius, `DissectionOfCubesOQ03.lean`: a part is named after de Bruijn. There "can be tiled" is **defined** as divisibility of the sides, so nothing about tilings is proved.
- `math3-lean`, the chapter on colouring and tiling: it has the balance of colours for dominoes. The brick result stands in the lecture book only, not in Lean.
- `joangorting/ainders-lego-fourfold-lean4`: LEGO models built from one kind of brick. Another theorem.

**None found**, in any prover: the equivalence in space or in every dimension, and theorem 3 (the converse).

### A statement and a short proof

The two halves join to one clean theorem, for every dimension:

> A brick is harmonic **if and only if** every box that it fills is a multiple of it.

This proof of theorem 3 is ours. The box is the one that Wikipedia shows for the plane.

1. Let a and b be two sides of the brick, neither dividing the other. Let C be the list of the other sides.
2. Take the box with sides a + b, ab, and C. In the plane, put an a by ab strip next to a b by ab strip.
   The bricks lie one way in the first strip and the other way in the second. The sides C stay as they are. So the box is filled.
3. Suppose the box is a multiple. Then each brick side divides the box side matched to it.
   Start at a. If its partner is in C, go on from that element of C, and so on. Do the same from b.
4. The two chains never meet, and they end at a + b and at ab. One of them ends at a + b.
   If it starts at a, then a divides a + b, so a divides b. If it starts at b, then b divides a. Both are excluded.

In dimension 3 step 3 is a check of six matchings. A small program tried 12 544 bricks of dimension 4 with sides up to 14. No box was a multiple.

For bricks that are not harmonic the full answer is known in the plane. Ardila and Stanley give it, with credit to de Bruijn and Klarner.
Their condition has three parts for an a by b brick and an m by n board:

- ab divides mn;
- both m and n are sums of a's and b's;
- a divides m or n, and b divides m or n.

## AH. Peg solitaire

### The class argument

George Bell, "Designing peg solitaire puzzles", arXiv 1608.01609, section 2, which we opened. It credits Beasley's book for the classes.
Number the diagonals 0, 1, 2, 0, 1, 2 and so on, in both directions. A jump changes the number of pegs on each of the three kinds by one.
So the parity of the sum of two kinds never changes. That gives 16 classes. They are the elements of the product of two groups of order four.

Two exact consequences in the literature that we opened:

- **English board.** A game starts with one empty hole (x, y) and ends with one peg at (x′, y′).
  That needs x ≡ x′ and y ≡ y′ modulo 3.
  Bell, "Notes on solving and playing peg solitaire on a computer", arXiv 0903.3696. From the centre, he names the centre and the middles of the four outer edges.
- **French board.** With only the centre empty, one peg can never be left (arXiv 1608.01609, section 2).

N. G. de Bruijn also wrote on this: "A solitaire game and its relation to a finite field", Journal of Recreational Mathematics 5, 1972. We did not open it.

### Which first and last holes work

**French board, first holes.** The French Wikipedia article "Solitaire (casse-tête)" has the complete list, without a proof.
It cites Michel Brassine, Jeux et Stratégie 12, 1981, which we did not open. The 16 holes marked X are the possible ones:

```text
      a b c d e f g
  1       X . X
  2     . . X . .
  3   X . . X . . X
  4   . X X . X X .
  5   X . . X . . X
  6     . . X . .
  7       X . X
```

**French board, last holes.** John Beasley, "Solitaire: Recent Developments", arXiv 0811.0851, Table 1, which we opened, for three first holes:

| First hole | Last hole |
|---|---|
| c1 | e1, b4, e4, e7 |
| d3 | d2, a5, d5 |
| d6 | d2, a5, d5 |

The table does not say that the list is complete. Our computation says that it is, if a mirror image counts as the same problem.

**English board, last holes.** Bell gives the rule modulo 3 as a necessary condition.
He writes that the shortest solutions are known for all problems with one empty hole and one last peg (arXiv math/0606122).

**Our computation.** For each pair in the same class we searched for a solution by program. This is not a proof in a prover.

| Board | Pairs allowed by the class | Up to symmetry | Solved |
|---|---|---|---|
| English, 33 holes | 125 | 21 | all |
| French, 37 holes | 64 | 10 | all |

So on both boards the class argument is exact. This gives two clean theorems:

> **English.** Start from the full board without the peg at s. One peg can be left at e if and only if
> the rows of s and e agree modulo 3, and the columns too.
> Every first hole works.
>
> **French.** There are four groups.
> P = {c1, c4, f4, c7} and P′ = {e1, b4, e4, e7}. Q = {d2, a5, d5, g5} and Q′ = {a3, d3, g3, d6}.
> One peg can be left at e if and only if s and e lie in two partner groups.
> The partners are P with P′, and Q with Q′, in either order.
> The other 21 first holes never work.

The first direction is the class argument. The second needs 21 solutions of 31 jumps, or 10 solutions of 35 jumps, and the symmetries.
We found no opened text that states either theorem in full.

A prover can start from these. Each was replayed by a second program. "c1-c3" means: the peg on c1 jumps to c3.

```text
English board, d4 empty, last peg on d4:
  d2-d4 b3-d3 c1-c3 e1-c1 c4-c2 a4-c4 c1-c3 d3-b3 f3-d3 e5-e3 g5-e5 g3-g5
  d5-f5 g5-e5 b5-d5 c7-c5 e2-e4 d4-b4 f4-d4 d5-f5 e7-e5 f5-d5 d5-b5 a5-c5
  a3-c3 d3-b3 b3-b5 d7-d5 d4-d6 b5-d5 d6-d4
French board, c1 empty, last peg on e1:
  e1-c1 e3-e1 g3-e3 e4-e2 c3-e3 e6-e4 c6-e6 d5-d3 e7-e5 e4-e6 d2-d4 c4-c6
  c7-c5 a4-c4 c4-c6 f2-d2 b6-d6 e6-c6 a3-c3 a5-c5 c6-c4 g4-e4 e4-e2 e1-e3
  c2-e2 e2-e4 c4-c2 b2-d2 g5-e5 e4-e6 f6-d6 d7-d5 d5-d3 d3-d1 c1-e1
French board, d3 empty, last peg on d5:
  b3-d3 c1-c3 e2-c2 b2-d2 e4-e2 e2-c2 e6-e4 g5-e5 e4-e6 c5-e5 e6-e4 g3-e3
  e4-e2 c4-e4 a4-c4 f4-d4 d3-b3 d7-d5 b6-d6 e1-e3 a5-c5 c4-c6 c7-c5 a3-c3
  c2-c4 c4-c6 c6-e6 e7-e5 d5-f5 f6-f4 g4-e4 e4-e2 f2-d2 d1-d3 d3-d5
French board, d2 empty, last peg on d3:
  f2-d2 e4-e2 c4-e4 c6-c4 a5-c5 c4-c6 c2-c4 e1-e3 e4-e2 g4-e4 f6-f4 g3-e3
  d3-f3 e5-e3 e7-e5 d5-f5 c7-c5 c4-c6 d7-d5 d1-d3 a3-c3 a4-c4 c4-c2 c1-c3
  d3-b3 b2-b4 b6-d6 d6-d4 e2-e4 e4-c4 g5-e5 f3-f5 f5-d5 b4-d4 d5-d3
```

### In the provers

None found for the English or the French board in any prover. The nearest work, all in Lean 4:

- `shad0wtime/verified-math-results`, `papers/02-great-boards`, theorem `greatUniversal`, December 2026.
  On Bell's "Great" boards with 4n + 1 holes, n ≥ 5, every first hole and every last hole work. The solutions are checked by the kernel.
  That is the same kind of theorem on another family of boards.
- atlas-lean, `CSLibExt/Complexity/NPComplete/PegSolitaireDefs.lean` and `PegSolitaireMemNP.lean`: jumps on an n by n board with any set of pegs.
  The theorem is about how hard the puzzle is for a computer. It has no board of 33 or 37 holes.
- `avigshragai/fools-solitaire-lean`: a variant on graphs, where one wants many pegs left.
- Conway's soldiers, also in our own library (`ConwaySoldiers`): the same jumps on an endless board.
- `math3-lean`: the lecture book has the solitaire of the olympiad of 1993 on a square board. We found no Lean theorem for it there.

## Where we looked

Full text, on local copies:

- Lean: Mathlib with Archive and Counterexamples (`4aa7503`), atlas-lean (`59c15124e`), formal-papers (`a83cc06f5`), math3-lean (`531be4f`), Compfiles (`4c1009c`),
  formal-conjectures (`e7ca89f`) and its proofs (`3ebbe22`), cslib (`2fd7d77`), cslib-frontier (`40cc9294`), Tau Ceti (`28c602162`), lean-genius (`cdf4f0f6`).
- Isabelle: Archive of Formal Proofs. HOL Light (`c5a0d88`). Metamath `set.mm` (`633dcff`). Mizar: a library copy of 2012 only.

Words: lights out, sutner, all-ones, odd domination, quiet pattern, harmonic brick, de Bruijn with brick, filling boxes, peg solitaire, solitaire.

Names and descriptions only:

- GitHub repositories, for the same words together with Lean, Isabelle, Coq, Rocq and Agda. A theorem inside a repository with another name can be missed.
- ACL2 books: file names. The archive copies of the Palomar registry on GitHub (`PalomarArchive`).

Not reachable from here: the Palomar registry, GitHub code search, George Bell's own pages, Durango Bill's page on the 37 holes, the university copies of Sutner and de Bruijn.
