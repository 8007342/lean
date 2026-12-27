# Dominoes on a board with missing squares: who proved it before us

Search of 27 December 2026, for row AI (Gomory's theorem) and its neighbours.
We read every Lean and Isabelle statement named here at its source. We did not build any of them.
"None found" means: none found on that day in the places listed at the end.

A domino covers two squares with a common side. The squares are dark and light as on a chessboard. A corner is dark.
A board is **balanced** if as many dark as light squares are left.

| Part | In Lean | Outside Lean | Exact condition |
|---|---|---|---|
| (a) one side even, two squares missing | yes, 11 December 2026 | none found | sides at least 2, colours different |
| (b) both sides odd, one square missing | none found | none found | the square is dark; sides of 1 are allowed |
| three squares missing | none found | none found | sides at least 2, balanced |
| (c) one side is 1 | none found | none found | see below |
| (d) not balanced, so no tiling | yes, 11 and 18 December 2026 | Isabelle, 2008 | always |

## One statement that covers everything

> Let both sides be at least 2, and let **at most three** squares be missing.
> The rest can be tiled by dominoes **if and only if** as many dark as light squares are left.

It contains the full board, (a), (b) for sides from 3 on, and three missing squares. **None found**, in a prover or in a text that we opened.

A possible form, with a tiling as on our other pages:

```lean
theorem domino_at_most_three {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (S : Finset (ℕ × ℕ)) (hS : S ⊆ board m n) (h3 : S.card ≤ 3) :
    DominoTileable (board m n \ S) ↔
      ((board m n \ S).filter fun p => Even (p.1 + p.2)).card =
      ((board m n \ S).filter fun p => ¬ Even (p.1 + p.2)).card
```

**Three is the largest number.** Take an even board with sides at least 2, but not 2 by 2.
Take away both neighbours of a corner. Take away two more squares of the corner's colour.
The corner stands alone, and the board is balanced. So four missing squares can fail.
On an odd board with sides at least 3, five can fail in the same way: both neighbours of a corner, and three other dark squares.

**Sides of 1.** With at most one missing square, the same statement also holds for sides of 1. With two missing squares it fails: 1 by 4 without the squares 2 and 3.

### Our check by program

For each board and each set of missing squares we asked a matching program whether a tiling exists.

- All boards with sides 2 to 7, all sets of at most three squares: tilable exactly if balanced.
- The same for three missing squares on six larger boards: 3 by 9, 3 by 11, 3 by 13, 5 by 9, 7 by 9, 9 by 9.
- Four missing squares, balanced: 2 by 3 fails in 2 of 9 cases, 4 by 4 in 80 of 784, 6 by 6 in 540 of 23 409.

This is a computation, not a proof.

## A short proof, without a path

This proof is ours. We did not find it in a text.

**Lemma: putting in two rows.** Take a board with missing squares that can be tiled. Put in two full rows next to each other, at any place.
The new board can be tiled.

*Proof.* Look at one column. If a vertical domino crosses the place, its upper half takes the first new square and its lower half takes the second.
If none crosses, the two new squares form a vertical domino. All other dominoes move with their squares. The same holds for columns.

**Making the board smaller.** Let the board be balanced, with at most three missing squares.
If m ≥ 4 and two neighbouring rows are full, take them out.
The rows below move by two, so no square changes its colour. The two rows held as many dark as light squares, so the board stays balanced.
The number of rows stays at least 2. If the smaller board can be tiled, so can the larger one, by the lemma. Do the same with columns.

**When it stops.** With k missing squares at most k rows are not full. No two full rows are neighbours, or m ≤ 3.
So each side is at most 3 or at most 2k + 1. For k ≤ 3 no side is longer than 7.

**The boards that are left.** There are 414 positions, and 65 up to turning and mirroring. Our program found a tiling for each.

| Missing | Boards, with the number of positions |
|---|---|
| 0 | 2 by 2 (1), 2 by 3 (1) |
| 1 | 3 by 3 (5) |
| 2 | 2 by 2 (4), 2 by 3 (9), 2 by 4 (6), 2 by 5 (2), 3 by 4 (13), 4 by 4 (8), 4 by 5 (2) |
| 3 | 3 by 3 (40), 3 by 5 (67), 3 by 7 (6), 5 by 5 (108), 5 by 7 (18) |

A board such as 3 by 2 is counted in the 414, but not listed. A 7 by 7 board never remains.
There the missing squares would lie in rows 2, 4, 6 and columns 2, 4, 6. They would all be dark, so the board would not be balanced.

Two of the 65 tilings, where # is a missing square and equal letters are one domino:

```text
3 by 3     5 by 5
##a        #aabb
bba        cc#dd
cc#        eeffg
           hhi#g
           jjikk
```

**Another way, with paths.** For two missing squares, take a closed path through all squares. For one dark square, take the snake from corner to corner.
For three, take a path through all squares that joins the two missing dark squares.
The missing light square cuts it into two pieces of even length. The theorem on such paths is already in Lean, see below.

## (a) One side even, two squares missing

**The condition.** Both sides at least 2, mn even, and the two squares have different colours. Then the rest can always be tiled.

**A source that we opened.** The Wikipedia article "Mutilated chessboard problem" has it for the 8 by 8 board.
It gives the proof by a closed path. It says that Ralph Gomory's proof was published in 1973. It refers to Ross Honsberger's "Mathematical Gems", which we did not open.
The lecture book of `tamnd/math3-handbook`, chapter D11.8, says that the proof holds for every m by n board with m even and n ≥ 2.

**In Lean:**

- `miolini/xerj-math-formalizations`, `XerjMath/Gomory.lean`, 11 December 2026, commit `523600f`:

  ```lean
  theorem gomory_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (heven : 2 ∣ m * n)
      {w b : Fin m × Fin n} (hwb : w ≠ b) :
      (∃ T : Finset (Finset (Fin m × Fin n)),
        IsDominoTiling (Finset.univ \ ({w, b} : Finset (Fin m × Fin n))) T) ↔
      color w ≠ color b
  ```

  This is all of (a), with its converse.
- `TuriMath/gomory-theorem`, 4 December 2026, commit `927269f`: the same "if and only if", for the 8 by 8 board only.
- `math3-lean`: the theorem is in the lecture book. The Lean file has only the balance of colours.

## (b) Both sides odd, one square missing

**The condition.** The missing square is dark, that is, of the colour of the corners. There is **no exception**: 1 by n is included.

*Proof.* Walk through the board like a snake, row by row. The walk starts and ends on dark squares, and dark squares have the odd numbers.
Without a dark square, both pieces have even length. Cut them into dominoes.

**A source that we opened.** Seok Hyun Byun and Wayne Goddard, "A Note on One-Hole Domino Tilings of Squares and Rectangles", arXiv 2502.05918.
They count these tilings. They say that a hole of the other colour allows none, by colours.
We did not see the plain statement "every dark square works" as a theorem there.

**In Lean:** none found. `liuhaitian277-hue/-central-hole-domino-tilings` (November 2026) counts tilings around a hole in the centre. That is another question.

## Three squares missing

**The condition.** Balanced means here: both sides odd, two dark squares and one light square missing. With sides at least 3 a tiling always exists.

**In the literature:** none found as a statement on dominoes. It follows from a theorem on paths:

- A. Itai, C. Papadimitriou and J. Szwarcfiter, "Hamilton Paths in Grid Graphs", SIAM Journal on Computing 11, 1982, pages 676 to 686. We did not open it.
  We opened arXiv 1107.1780, which repeats it as Theorem 2.1, with three kinds of exceptions.
  On a board with both sides odd and at least 3, none of the exceptions applies. So any two dark squares are the ends of a path through all squares.
- The step from the path to the dominoes is ours.

**In Lean:** the path theorem exists. `zzyzek/GridHam2D-Lean`, `GridHam/Main.lean`, 21 October 2026, commit `45eec4d`.
The only `sorry` is in `Challenge.lean`, the file that only states the theorem:

```lean
theorem ips_characterization (width height : ℕ) (s t : Coord)
    (hs : InBounds width height s) (ht : InBounds width height t) (hst : s ≠ t) :
    HasHamPath width height s t ↔ IsAcceptable width height s t
```

So three missing squares are a corollary of a proved theorem. We found no text that draws it. A page of ours should name this repository.

## (c) One side is 1

Number the squares 1 to n. Let p₁ < p₂ < … < p_k be the missing ones.

> The rest can be tiled if and only if n − k is even and each pᵢ has the same parity as i.

*Reason.* A strip can be tiled exactly if each piece between missing squares has even length. The first piece has p₁ − 1 squares, the next p₂ − p₁ − 1, and so on.
Our program agrees for n up to 14 and up to 6 missing squares.

For two missing squares on an even strip: the first stands on an odd place and the second on an even place. Different colours are not enough.

None found in a prover as a theorem of its own. It is an easy exercise, so this says little.

## (d) The converse by colours

Every domino covers one dark and one light square. So a board that is not balanced has no tiling. No condition on the sides is needed.

- **Isabelle, 2008.** Tobias Nipkow and Lawrence Paulson, "Fun With Tilings", `tiling_domino_0_1`: a region tiled by dominoes has as many squares of each colour.
  `gen_mutil_not_tiling`: a region that can be tiled cannot be tiled any more without two squares of one colour.
- **Lean.** `card_color_eq_of_domino_tiling` in the xerj file above, and `tile_balance` in `math3-lean`, `Math3/D11/Ch08ColouringTiling.lean`.
- **Rocq.** `rocq-archive/checker`, Gérard Huet, March 1996: an even board without two opposite corners cannot be tiled.
- Wikipedia also names proofs in Mizar and Nqthm. We did not open them.

## Where we looked

Full text, on local copies:

- Lean: Mathlib with Archive and Counterexamples (`4aa7503`), atlas-lean (`59c15124e`), formal-papers (`a83cc06f5`), math3-lean (`531be4f`), Compfiles (`4c1009c`),
  formal-conjectures (`e7ca89f`) and its proofs (`3ebbe22`), cslib (`2fd7d77`), cslib-frontier (`40cc9294`), Tau Ceti (`28c602162`), lean-genius (`cdf4f0f6`).
- Isabelle: Archive of Formal Proofs. HOL Light (`c5a0d88`). Metamath `set.mm` (`633dcff`). Mizar: a library copy of 2012 only.

Words: domino, Gomory, mutilated, and Hamiltonian together with grid.

Names and descriptions only:

- GitHub repositories, for domino, dominoes, dimer, mutilated, chessboard, Gomory, tiling, and Hamiltonian with grid.
  Most searches were limited to Lean. Some also named Isabelle, Coq, Rocq, Agda, ACL2 and Mizar.
- ACL2 books: file names. The archive copies of the Palomar registry (`PalomarArchive`).

Repositories that we opened and that have another theorem: `mathdiscoveries/domino-flips`, `Lshiqi67/domino-tilings-a232622`, `shubhamphal/mathoverflow-168637`, `zzyzek/SolidGridGraphHamPath`.

The web was searched for three missing squares, three times. Not reachable from here: the Palomar registry and GitHub code search.
