# Boards and towers: who proved it before us

Rows AC, AD and AE of `flow-candidates.md`. Search of 27 December 2026.
We read every Lean, Isabelle and Rocq statement named here at its source. We did not build any of them.
"None found" means: none found on that day in the places listed at the end.

| Row | In Lean | Outside Lean | What is left in Lean |
|---|---|---|---|
| AC, the board of side 2ⁿ | yes, 15 December 2026 | Isabelle, 2008 | any missing square on other boards |
| AD, the minimum 2ⁿ − 1 | yes, 14 December 2026 | Rocq, 2020 | nothing in this row |
| AD, only one shortest solution | yes, 24 December 2026 | Rocq, 2020 | nothing in this row |
| AE, sides at least 5: closed exactly if mn is even | ours, 27 December 2026; none found before | Isabelle, 2022: the tours, not the odd case | done |
| AE, Schwenk's full list of boards | none found | none found in any prover | this |

## AC. A board without one square, covered by L-shaped tiles

### The same theorem

- **Isabelle, 7 November 2008.** Tobias Nipkow and Lawrence Paulson, "Fun With Tilings", Archive of Formal Proofs.
  Theorem `Ls_can_tile` in `thys/FunWithTilings/Tilings.thy`.
  It covers every n, also n = 0, every missing square and every position of the board in the plane.
- **Lean 4, 15 December 2026.** `tamnd/math3-lean` (commit `531be4f1`), the Lean side of a lecture book.
  Theorem `ind_tromino` in `Math3/F1/Ch07Induction.lean`:

  ```lean
  theorem ind_tromino (n : ℕ) (hn : 1 ≤ n) (p : ℕ × ℕ) (hp : p ∈ indBoard n) :
      TrominoTileable ((indBoard n).erase p)
  ```

  A tile is a 2 by 2 block without one square. A tiling is a finite family of disjoint tiles with the right union.
  This is our planned statement. A page of ours needs the label "exists".

### Near it, but another theorem

- `slef/TilingPolyomino` (Lean 4, commit `0fa26200`), file `TilingPolyomino/Abstract.lean`:
  - `LTileable_rectangle_iff`: exactly which full rectangles can be tiled;
  - `LTileable_dogEaredRectangle_iff`: a rectangle without a **corner** square, sides at least 2, can be tiled exactly if 3 divides nm − 1;
  - two more theorems on one or two damaged corners.

  The missing square is always at a corner there. The 2ⁿ theorem does not follow from it directly.
- `mathdiscoveries/l-tromino-tilings-of-young-diagrams` (Lean 4): exactly which staircase shapes (Young diagrams) can be tiled. No hole inside.
- `edemaine/lean-trominoes`, and `RightTrominoTilingMemNP` in atlas-lean: how hard the general question is for a computer.
- `Compfiles/Usa2021P3.lean`: an olympiad problem about placing and clearing L-shaped tiles.

### The stronger theorem, with its exact statement

Solomon Golomb proved the 2ⁿ case. His paper is "Checker Boards and Polyominoes", American Mathematical Monthly, 1954. We did not open it.
Chu and Johnsonbaugh treated all squares in 1986, "Tiling Deficient Boards with Trominoes", Mathematics Magazine 59, pages 34 to 40. We did not open it.
Ash and Golomb settled all rectangles in 2004, "Tiling Deficient Rectangles with Trominoes", Mathematics Magazine 77, pages 46 to 55. We did not open it: the server refused.
We took the statement from M. Aanjaneya, arXiv cs/0606059v2, Theorem 2, which we opened:

> **Deficient Rectangle Theorem (Ash and Golomb).** Let 2 ≤ m ≤ n and let 3 divide mn − 1.
> The m by n board without one square can be tiled, wherever that square is, exactly under two conditions.
> (a) Neither side is 2, unless both are. (b) m ≠ 5.

For squares this says: side n, not divisible by 3, n ≥ 2 and n ≠ 5.

**Our own check.** A small search program tried every missing square on every such board with sides up to 14. It agrees with the theorem.
It also shows which squares are bad on the exceptional boards:

- 5 by 5: 9 squares are good, namely those with odd row and odd column. The other 16 are bad.
- 5 by n, for n = 8, 11 and 14: exactly 2 squares are bad, the second and the second last of the middle row.
- 2 by n, for n = 5, 8, 11 and 14: the bad squares are those in columns 3, 6, 9 and so on.

This is a computation, not a proof. We did not find the lists for 5 by n and 2 by n in a text that we opened.

**A statement for a prover.** None found in Lean for a missing square anywhere on other sides than 2ⁿ:

```lean
theorem deficient_rectangle (m n : ℕ) (hm : 4 ≤ m) (hn : 4 ≤ n) (hm5 : m ≠ 5) (hn5 : n ≠ 5)
    (h : m * n % 3 = 1) (p : ℕ × ℕ) (hp : p ∈ rect m n) : TrominoTileable ((rect m n).erase p)
```

Three examples can show why the exceptions are there. Boards without a tiling: 5 by 5 without (3,2), 5 by 8 without (3,2), 2 by 5 without (1,3).

**A plan for the proof.** This plan is ours. It is not taken from the papers, which we could not open.

1. *Full strips.* An m by 6 board can be tiled for every m ≥ 2. An m by 3 board can be tiled for every even m ≥ 2. Both are made of 2 by 3 blocks.
2. *Cutting.* Take a full strip of width w off the left or the right side, so that the missing square stays in the rest.
   One of the two sides works if the column c of the square has c ≤ n − w or c > w. If n ≥ 2w, that is always so.
3. *Which strip.* If m is even, take w = 3. Otherwise take w = 6. Do the same with rows. Never leave a side of length 5 or less than 4.
4. *Base boards.* Everything comes down to four boards: 4 by 4, 7 by 7, 8 by 8 and 11 by 11.
   The first and third are the 2ⁿ theorem. The others need explicit tilings: up to symmetry 10 squares for side 7 and 21 for side 11.

We ran steps 2 to 4 for all boards with sides up to 40 and all missing squares. No case was left over.

**Why the exceptions fail.** On a 5 by n board, let the square (3,2) be missing.
The tile on (3,1) must then also cover (2,1) and (2,2), or (4,1) and (4,2). The corner on that side is left with one neighbour only, so no tile fits.

## AD. The Tower of Hanoi

### The minimum 2ⁿ − 1

In Lean 4, all for any sequence of legal moves, not only for the usual one:

| Where | Theorem | Date of the file or repository |
|---|---|---|
| `lahiri-phdworks/lean-proofs`, `towers-of-hanoi/TowersOfHanoi.lean` | `correct`, `count`, `optimal`; no Mathlib | 14 December 2026 |
| `tamnd/math3-lean`, `Math3/D1/Ch06RecurrenceRelations.lean` | `rec_hanoi_moves`, with Tₙ = 2Tₙ₋₁ + 1 | 16 December 2026 |
| `philippebustarret-dot/frame-stewart-lean`, `FrameStewart.lean` | `frame_stewart_three` | 16 December 2026 |
| `agolkjaoi/frame-stewart-lean`, `lean/HanoiAllExact.lean` | `frame_stewart_exact`, for every number of pegs from 3 on | repository of 16 December 2026 |

In Rocq: Laurent Théry, `thery/hanoi`, file `rhanoi3.v`, `gdist_rhanoi3p`. The file is in the repository since 11 July 2020.
His paper is "Playing with the Tower of Hanoi Formally", ITP 2021. We read the code, not the paper.

These say less than their names may suggest:

- `bigchee/lean-hanoi` (Lean 4, 2026): `opt_play_is_minimum_ans` proves that the usual solution is legal and has 2ⁿ positions. It has no lower bound.
- `LiamSchilling/Lean-TowerOfHanoi` (Lean 4, 2026): the length only. The author says that optimality is not formalized yet.
- `marcusklaas/tower-of-hanoi` (Lean 3, 2018): every position can be reached from every other. No count.
- `SnobbyDragon/leanhanoi` (Lean 3, 2020): unfinished, with `sorry`.
- ACL2, `books/misc/hanoi.lisp` (Kaufmann and Moore, 2003): the usual program is correct. No minimum.
- `Ekdohibs/coq_hanoi` and `Durbatuluk1701/tower-of-hanoi` (Rocq): the puzzle can be solved. No minimum.
- Isabelle, `Monomorphic_Monad/Just_Do_It_Examples.thy`: the usual program makes 2ⁿ − 1 moves. No minimum.

### Only one shortest solution

- **Rocq.** Théry, `ppeg_min` in `rhanoi3.v`. For two different pegs, every solution has at least 2ⁿ − 1 moves.
  Equality holds if and only if it is the one path `ppeg p1 p2`.
  `rpeg_min` says the same for the way from **any** position to a full tower. `lpeg_min` is the way back.
  Between two arbitrary positions there can be two shortest ways. The later part of the file treats that case.
- **Lean 4.** `atsukisato/algorithm-proofs` (Atsuki Sato), file `Hanoi/ThreeSchedule.lean` in the folder `01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/lean`, 24 December 2026.
  `moves_of_optimal`: a shortest transfer of n disks on three pegs is equal to the list `threeMoves n s d z`.
  It is a helper there. The main theorem counts the shortest solutions for four pegs and more.

**Advice.** Leave this row, or make it a page with the label "exists". Shortest ways from any position to a full tower: found in Rocq, not found in Lean.

## AE. Knight's tours

### The theorem on all boards

Allen Schwenk, "Which Rectangular Chessboards have a Knight's Tour?", Mathematics Magazine 64, December 1991, pages 325 to 332.
**We did not open it.** A copy on a university server refused the connection. The statement below is taken from two later papers that we opened.

- arXiv 1202.5291, Theorem 1.1. For 1 ≤ m ≤ n there is no closed tour if and only if
  - (a) m and n are both odd, or
  - (b) m is 1, 2 or 4, or
  - (c) m = 3 and n is 4, 6 or 8.
- arXiv 2406.05226, Theorem 2.1. The same three conditions, for m ≤ n **and n > 1**.

**The 1 by 1 board.** The first version includes it, by (a) and by (b): no closed tour. The second version leaves it out.
A single square could be called a tour of no moves, so this is a matter of definition. We do not know what Schwenk himself writes about it.
With our definition the last square must be a knight's move from the first one. Then 1 by 1 has no closed tour, and the first version is right as it stands.

So for m ≤ n the boards **with** a closed tour are these:

- m = 3, n even and n ≥ 10;
- m ≥ 5 and mn even.

After our theorem for sides from 5 on, four things are left: no tour with a side of 1 or 2; no tour with a side of 4;
no tour on 3 by 4, 3 by 6 and 3 by 8; and a tour on 3 by n for every even n ≥ 10.

### What is formalized

- **Isabelle, 4 January 2022.** Lukas Koller, "Knight's Tour Revisited Revisited", Archive of Formal Proofs, `thys/Knights_Tour/KnightsTour.thy`.
  - `knights_circuit_exists`: if min(n, m) ≥ 5 and nm is even, there is a closed tour.
  - `knights_path_exists`: if min(n, m) ≥ 5, there is an open tour.
  - Not stated there: that a board with an odd number of squares has no closed tour. We read the list of all its lemmas.
  - It follows Cull and De Curtins, "Knight's Tour Revisited", Fibonacci Quarterly 16, 1978. We did not open that paper.
  - Koller found and repaired two wrong tables in it, for the 6 by 6 and the 8 by 8 board.
- **Schwenk's full classification: none found in any prover.** We looked in Lean, Isabelle, Rocq, HOL Light, Metamath, Mizar and ACL2.
- **Lean 4: none found** before ours for all large boards or for the odd boards. The nearest:
  - `matheus-fsc/KnightMove` (commit `14abd34f`, gluing files of 24 December 2026, MIT licence).
    `fuse_isHamOn` joins two closed tours on disjoint sets of squares by swapping two edges.
    `knight_gluing_bound_H` turns this into a lower bound for the number of closed tours on large boards built of equal blocks.
    The bound counts tours of one block through four given edges. The Lean code does not show that this count is not zero. So no tour follows.
  - `nmamano/knights-tour-bounds` (October 2026): turns and crossings that every closed n by n tour must have.
    It contains one closed 8 by 8 tour, `KT.Example.tour8`, checked by the kernel.
  - `lean-genius`, `KnightsTourOblique*.lean`: at least four sharp turns in every closed tour. The uniqueness of the best tour is an axiom there.
  - formal-papers, `KnightGraph.lean`: the knight changes colour with every move. No tours.

### How Koller builds the tours

He starts from 37 tables of tours on boards with sides 5 to 9, each checked by computation.
He joins boards in two ways: end to end, or by opening one step of a tour and putting the neighbour's tour into it.
Boards with 6 or 8 rows grow by five columns at a time. A larger board with an even side is cut into 5 rows and an odd number of rows.
The tour goes there on one part and back on the other (`knights_path_odd_n_exists`, `knights_circuit_exists`).

### Our gluing beside the two earlier ones

Ours is `LeanBoard/Knight/Glue.lean` and `Large.lean` on `work/4239-nrel`, of 27 December 2026. We count squares from 0 there.

**Koller, 2022, has our joint, square for square.** His `knights_circuit_lr_concat` glues two closed tours side by side.
The left tour has the step (2, p−1), (4, p) at its right side. The right tour is opened at its corner, between (1,1) and (3,2).
Counted from 0, these are (1, p−2), (3, p−1) and (0,0), (2,1): the squares of our `Closed.glue`.
He also keeps the same step at the right side for the next board. He uses this joint for boards with 8 rows.
We compared the two only after our proof was made. A page must say it.

**KnightMove, 24 December 2026, has the general exchange in Lean three days before us.**
`fuse_isHamOn` takes two closed tours on disjoint sets, in any graph. It removes one edge of each and adds two edges between them.
Our `glue_lists` is the same exchange for lists of squares. Ours also works if the first tour is open, and so does Koller's (`knights_path_split_concat`).
That project also glues in both directions, to the right and downwards, with four edges ("doors") kept in every block. We keep two steps.
Its doors are other squares: (2, L−2), (4, L−1) at the right side and (1,0), (3,1) at the left side, counted from 0.
Its blocks all have one size, with at least 6 rows and an even number of at least 6 columns.

**The idea is older than all three.** arXiv 1202.5291 says that Schwenk already glued closed tours of small boards. It shows the exchange on a 12 by 6 board.

**What we did not find in either of them:**

- the statement "exactly if mn is even", with the odd boards;
- a proof that needs closed tours only: 12 closed tables give every even board. Koller goes through open tours on odd boards for this;
- in Lean, any tour on infinitely many boards. KnightMove gives no table of a block, so its bound could be zero as far as Lean knows.

**The odd boards.** The knight changes colour with every move. A closed tour has as many moves as squares, so that number is even.
We did not find this as a stated theorem about tours in any of the places below. It is a common remark, so we claim nothing more.

## Where we looked

Read on 27 December 2026, by searching the full text for the words Hanoi, tromino, L-tile and knight's tour:

- **Lean:** Mathlib with its Archive; atlas-lean and formal-papers; formal-conjectures; formal-conjectures-proofs; open-math-agents (index only);
  CSLib and cslib-frontier; lean-genius; Compfiles; Tau Ceti (a copy of the same day); math3-lean.
- **GitHub:** searches of repository names, descriptions and readme files, in Lean, Rocq, Isabelle, Agda and Dafny. We opened about thirty small repositories.
  We could not search inside all files of GitHub. A proof inside a course repository without these words in its description can be missing here.
- **Outside Lean, full text:** the Archive of Formal Proofs; HOL Light; Metamath's `set.mm`; Théry's `mathcomp-extra`;
  the Mizar library in a public copy of March 2012. Newer Mizar articles we know only by their short names.
- **Outside Lean, file names only:** the ACL2 books.
- **Not reached:** the Palomar registry, Zenodo, and the DePaul server with the paper of Ash and Golomb.

Antigravity's search is confirmed: atlas-lean and formal-papers have none of the three theorems.
Both that search and our early screens missed `math3-lean`, the repositories of December 2026 and the Isabelle entries. They were outside its list of places.
