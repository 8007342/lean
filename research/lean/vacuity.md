# Can the conditions of our statements be met?

A theorem "if A, then B" says nothing when nothing satisfies A. Lean's kernel does not notice that, and a reader cannot see it
easily. This page goes through all 67 files in `lean/LeanBoard/Statements/` (P3 in `plan/fleet.md`; task 2.3 of
`openspec/changes/lean-local-experts-runtime`).

**Summary: 19 tested here, 40 tested already, 7 need no test, 1 rests on a theorem that is not proved here.** No statement was found to be empty or contradictory.

The tests are in `lean/LeanBoard/Vacuity/` (`NumberTheory`, `Analysis`, `Flows`). Wherever it makes sense the proved theorem itself
is applied to the example, so Lean compares the example with the conditions in the statement's own words. They use the three
standard axioms and no `sorry`. They are not part of the default build:

```sh
cd lean && lake build LeanBoard.Vacuity.NumberTheory LeanBoard.Vacuity.Analysis LeanBoard.Vacuity.Flows
```

This is a check by an AI, not a human review. A test shows that a statement is not empty. It does not show that the
statement says what its title says.

## Table

"Conclusion" says whether a cheap object would satisfy the conclusion, where that was easy to see.

| Statement | Conditions | Result | Example and reason | Conclusion |
|---|---|---|---|---|
| `AnningErdos` | infinitely many points in the plane; every distance is a whole number | tested before | `Anning/Test.lean`: the points `(n, 0)` for all whole numbers `n` | without “infinitely many” it is false: the triangle with the sides 3, 4, 5, proved. With fractions for whole numbers it is false: points on a circle, proved |
| `BarTiling` | none; both sides of the "exactly if" can hold and can fail | tested before | `Bars/Attack.lean`: 3 rows and 2 columns with bars of 2, one flat and two upright | 6 rows and 6 columns with bars of 4 cannot be tiled, though 36 is divisible by 4, proved. Without "no bar sticks out" or "exactly one" more boards could be covered, proved |
| `Bonse` | a number with the property of 30; `n` at least 4 | tested before | `Bonse/Test.lean`: the ten numbers 1, 2, 3, 4, 6, 8, 12, 18, 24, 30; and `n = 4`, `n = 5` | the inequality is false for `n = 1, 2, 3`, proved. 60 does not have the property, because of 49, proved |
| `ClassicalZeroFree` | height at least 3, inside the region | tested here | for every `c > 0` the region has points with `1/2 ≤ Re s < 1` | not only the known half-plane `Re s ≥ 1` |
| `ClayDefinitionsSane` | none that could be empty (`c ≠ 0`) | no test needed | it is itself a set of tests of the definitions | two of its five parts say that no solution exists |
| `ConwaySoldiers` | none; the armies for the rows 1 to 4 are part of the claim | tested before | `Soldiers/Moves.lean`: games with 2, 4, 8 and 20 pegs, played by Lean | if the jumped peg stayed on the board, two pegs would reach row 5, proved. A jump over an empty square or onto a peg is no move, proved |
| `EnergyCancellation` | field without divergence; `v` with compact support | tested here | a wind `(1 + y², 0)` and a smooth bump | the function under the integral is not 0 everywhere, so gain and loss really cancel |
| `Enstrophy` | a periodic solution in the plane | tested here | the exact solution `e^(-4π²νt) (sin 2πy, 0)`, checked without an existence theorem | its vorticity at the origin is never 0 |
| `Erdos1084EasyUpperD2` | `n ≠ 0` | tested here | `n = 2` | `f` is a supremum, which Lean sets to 0 if there is no bound; there is a bound, and `f 2 2 ≥ 1` |
| `Erdos269Infinite` | an infinite set of primes | tested here | the primes that leave remainder 1 after division by 4; 3 is not among them | see note 1 |
| `Erdos835Known` | `3 ≤ k ≤ 8` | tested here | `k = 3` | the number of colours is finite, so "more than 4" is not true by an infinite value |
| `Erdos889V0Gt1` | `n` is not one of 8 exceptions | tested here | `n = 5` | the supremum is taken where infinity is allowed, so it has no false 0 |
| `EulerPlane` | allowed periodic start | tested before | `Euler2D/Test.lean`: `(sin 2πy, sin 4πx)` | the solution must begin with the given start. A single shear flow would stay as it is for ever; from this start every solution must change, proved |
| `EulerSpaceShortTime` | allowed periodic start | tested before | `Euler2D/SpaceTest.lean`: `(sin 2πy, sin 4πx, 0)` | as for `EulerPlane`; `T > 0` is demanded |
| `FibonacciNim` | `2 ≤ n`; in the second part, `n` is no Fibonacci number | tested before | `FibNim/Attack.lean`: `small_piles` plays all games from 2 to 21 coins, and `split_twelve` is the split of 12 | if the first player could take the whole pile, every pile would be a win, proved. With twice the total of the other player as the limit, 6 coins would be lost, proved |
| `HiddenOrchardSquares` | none; for `k = 0` it says nothing | tested before | `Orchard/Test.lean`: for `k = 2` the square at `(14, 20)`, with the four trees in front of it | the same words fail for other squares: no square at `(1, 1)` with `k = 2` is hidden, proved. The nearest one for `k = 2` is at `(14, 20)`, proved |
| `Kings` | a league: no draws, finitely many teams, at least one; in the last part, no champion | tested before | `Kings/Attack.lean`: `four_league` has four teams and no champion, and `one_exactly` is a league with a champion | with a draw, without teams, or with infinitely many teams there need not be a king, all three proved |
| `KnightTour` | `1 ≤ m ≤ n` for closed tours; both sides at least 5 for all tours; an odd number of squares for the ends | tested before | `Knight/Tour.lean`: `closed_six` and `open_five` are written out, and Lean tried each move | lists that break one rule each are no tours, proved in `Knight/Test.lean`. One square has a tour and no closed one, and 3 by 3 has no tour at all, both proved |
| `LatticePolygons` | a regular polygon in the plane; all coordinates are fractions | tested before | `Scherrer/Attack.lean`: the squares at `(0, 0)`, `(1, 0)`, `(1, 1)`, `(0, 1)` and at `(0, 0)`, `(3, 1)`, `(2, 4)`, `(-1, 3)` | both conditions are needed: without fractions there is a regular polygon for every `n ≥ 3`, proved. In space there is a triangle with whole-number corners, proved |
| `NPCompleteFast` | `B` is NP-complete | known, not proved here | none. That there is an NP-complete problem is the theorem of Cook and Levin, which is not in our Lean | the opposite is tested: `PNP/FastTest.lean` has a problem in P that is not NP-complete, and for it the second and the third part are false. A proof of the Cook–Levin theorem, or of its easy form with a problem about machines, would close this row |
| `NPUnion` | `A` and `B` in NP | tested before | `PNP/UnionAttack.lean`: “the word is exactly 1” and “the word is exactly 0”; also “there is a 1” and “there is a 0” | the union of the first two is neither of them, and it says no for some words, proved. The same for the intersection of the other two. All four are in P too; we have no test with a problem that is not known to be in P |
| `PInNP` | `P ⊆ NP` (no condition; empty if P were) | tested before | `PNP/Test.lean`: “is the first bit 1?” | P is not empty, and it has a question with an answer that depends on the input. The two constant questions are in P too. We did not prove that some question is outside P |
| `ExistsPrimeGe` | none | no test needed | holds for every `n` | the prime must be at least `n`, so no fixed prime does |
| `FermatRightTriangle` | `x`, `y`, `z` not 0 | tested here | `2, 1, 3` | false without the condition on `y` (`2, 0, 4`) or on `z` (`1, 1, 0`); see note 2 |
| `Ladyzhenskaya` | `C¹`, compact support | tested here | a smooth bump that is not 0 | the constant must be positive, proved |
| `LiouvilleSpace` | smooth, harmonic, bounded | tested here, **trivial example only** | the constant 5; by the theorem itself there are only constants | without the bound `x ↦ x₀` is a counterexample, proved |
| `LoomisWhitney` | measurable | tested here | the unit cube | both sides are 1, so no smaller constant would do |
| `LTiles` | `2 ≤ m ≤ n` for all boards; none for the sides `2 ^ n` | tested before | `Tromino/Test.lean` has a covering of 4 by 4, tile by tile | `Tromino/Attack.lean`: 5 by 5 can be covered without a corner, and not without `(2, 1)`. Tiles that overlap are refused. With one row and four columns no tile fits, so `2 ≤ m` is needed |
| `PegSolitaire` | `s` and `q` are holes of the board; on the French board also: exactly one of the two numbers of `s` is a multiple of 3 | tested before | `Solitaire/Games.lean` replays 21 games on the English board and 10 on the French one | `Solitaire/Test.lean`: diagonal jumps, jumps off the board and jumps over an empty hole are refused. 16 of the 37 first holes of the French board meet the condition |
| `LightsOut` | finitely many lamps; neighbours are mutual | tested before | `LightsOut/Test.lean`: the only solution for 3 rows with all lamps lit | `LightsOut/Attack.lean`: a press changes 3, 4 or 5 lamps, a single lamp beside the corner cannot be switched off, and without a change of the lamp itself part 1 would be false |
| `Bricks` | all sides are positive | tested before | `Bricks/Test.lean`: bricks of 1 by 2 by 3 fill the box 1 by 5 by 6, which is no multiple | bricks of 1 by 2 by 4 do not fill a cube of 6 by 6 by 6; with a side 0 the theorem would be false |
| `Dominoes` | both sides at least 2; at most three missing squares; in part 2 an even number of squares, not 4 | tested before | `Gomory/Test.lean`: 8 by 8 with two and 9 by 9 with three missing squares are covered | 4 by 4 without four squares cannot be covered; with a single row part 1 would be false |
| `MertensFirst` | `x ≥ 1` | no test needed | a plain range of numbers | the test file spells out that `- log x` stands outside of the sum |
| `MertensSecond` | `x ≥ 2` | no test needed | a plain range of numbers | the same for `- log (log x) - M`; `log x > 0` there, so no division by 0 |
| `MertensThird` | none | no test needed | a limit | the limit must be positive, so 0 is excluded |
| `NavierStokesScaling` | a solution, `l > 0` | tested here | a vortex that spreads, an exact solution, with `l = 2` | its energy is finite and not 0, so the energy law is not `0 = 0` there; see note 3 |
| `NS2D` | allowed periodic start | tested before | `NS2D/GlobalTest.lean`: `(sin 2πy, 0)` | the solution must begin with the given start, so rest does not do |
| `BealeKatoMajda` | solution before `T`, spin at most an integrable `b` | tested before | `BKM/CriterionTest.lean`: layers that slide, for every viscosity from 0 on | their spin is not 0; the new solution must agree with the old one before `T` |
| `NS3DContinuation` | solution before `T`, bounded gradient | tested before | `NS3D/ContinuationTest.lean`: a shear flow; its corollary on breakdown has no example, see note 4 | the new solution must agree with the old one before `T` |
| `NS3DShortTime` | allowed periodic start | tested before | `NS3D/ContinuationTest.lean`: `(sin 2πy, 0, 0)` | as for `NS2D`; `T > 0` is demanded |
| `NS3DSlow` | allowed start, small gradient | tested before | `NS3D/SlowFlowTest.lean`: any start, slowed down enough | as for `NS2D` |
| `HelicityConserved` | a solution without friction on `[0, T]` | tested before | `Helicity/ChangingTest.lean`: `(sin 2πz, cos 2πz, sin 2πx)`, a flow that must change | its helicity is `2π`, so the law is not `0 = 0`; the integral exists, proved. With friction the law is false, proved |
| `FrictionToZeroPlane` | allowed periodic start; two solutions from it | tested before | `Inviscid/Test.lean`: layers that slide, with and without friction | their distance is not 0, and for small `ν` it is at least a multiple of `ν²`, proved. The existence of the two solutions stands in other statements |
| `FrictionToZeroSpace` | allowed periodic start | tested before | `Inviscid/Test.lean`: the same layers in space | `T > 0` is demanded, and the solutions exist by the statement itself |
| `NS3DSameHeight` | allowed periodic start, the same at every height; `ν ≥ 0` | tested before | `HeightIndep/Test.lean`: a corkscrew that drifts, `(sin 2πy, 1, cos 2πy)` | it rises and falls, and it changes with time for every `ν ≥ 0`, proved. For `h = 1` only, every periodic flow would pass, so it matters that `h` is any real number |
| `ComesToRest` | a solution on `[0, T]`, in any dimension; `ν ≥ 0` | tested before | `Decay/RestTest.lean`: layers that slide, with any wind, in every dimension from 2 on | they move at every time, and for them the two sides are equal, proved. So the rate `8π²` cannot be made greater, also proved |
| `PeriodicUniqueness` | two solutions with the same start and force | tested here | the fading shear flow with the pressures 0 and 1 | the two pairs differ, but by the theorem itself their velocities cannot |
| `PolyaVinogradov` | primitive character, `q > 1` | tested here | the quadratic character modulo 3 | not examined |
| `PrimePolynomial` | whole numbers `a 0`, …, `a d`; `d` at least 1; `a d` not 0 | tested before | `PrimePoly/Test.lean`: `n² + n + 41`, with the numbers 41, 1, 1 | without "not constant" it is false: the constant 2 gives a prime every time, proved |
| `ReductionToNP` | `A` reduces to `B`; `B` in NP | tested before | `PNP/ReductionExample.lean`: “is there a 1?” reduces to “is the first bit 1?”; `PNP/Test.lean`: the second is in NP | both are in P too, so this example needs no certificate. The trap of a certificate that is too long is tested in `PNP/ClosureTest.lean` |
| `ReductionToP` | `A` reduces to `B`; `B` in P | tested before | `PNP/ReductionExample.lean`: “is there a 1?” reduces to “is the first bit 1?” by leaving out every 0, and the second is in P | the reduction is a real condition: “always yes” does not reduce to “always no”, proved. Two rules that do not keep the answer are refused, proved |
| `SATInNP` | none | tested before | `PNP/SATTest.lean`: a formula with the answer yes and one with the answer no; strings that are no code | the question has both answers, so it is not constant. The theorem has no condition that could be empty |
| `SchurFermat` | `n ≥ 1`; primes above `N` | tested here | `n = 2` | `N = 0` does not do: modulo 3 there is no solution for `n = 2`. There are always primes above `N` |
| `SmoothExtension` | smooth before `a`, all derivatives converge | tested here | `eˣ` before 0 and 0 from there on, which jumps at 0 | the function itself is not its own extension |
| `SobolevSix` | `C¹`, compact support | tested here | a smooth bump that is not 0 | the constant must be positive, proved |
| `FilmBackwards` | a smooth periodic solution on `[0, T]` without friction, `T > 0` | tested before | `EulerReverse/Attack.lean`: layers in the plane that a wind carries, for every `T > 0` | the flow changes in time, proved. With the velocity not turned the film is no solution, for any pressure. With friction only a constant velocity can run both ways, proved |
| `FrictionArrow` | `ν > 0`, `T > 0`; a smooth periodic flow on `[0, T]`, and its film run backwards solves the equations too | tested before | `EulerReverse/Attack.lean`: a constant wind, in every dimension, for every `ν` | by the theorem these are the only examples. Sliding layers fail the second condition for every pressure, proved |
| `MirrorWalls` | `ν ≥ 0`, `T > 0`; a smooth periodic flow on `[0, T]`; the start is its own mirror picture | tested before | `Mirror/Attack.lean`: whirls that a wind carries along the wall, for every `ν ≥ 0`. `Mirror/Test.lean`: whirls in their cells, and layers along the wall | the flows move, and between the walls there is flow across. Without the symmetry at the start, or with a force, the claim is false, proved |
| `NearbyStarts` | `ν ≥ 0`, `T > 0`; two smooth periodic flows on `[0, T]`; the slope of one is at most `G` | tested before | `Stability/Attack.lean`: layers with friction beside the fluid at rest. `Stability/Test.lean`: layers with and without a side wind, `ν = 0`, `G = 2π` | the distance shrinks in the first example and grows in the second. No factor serves for all times, and for `ν = -1` the claim is false, proved |
| `PlaneMaxSpin` | a periodic solution in the plane, `ν ≥ 0`; the spin between `m` and `M` everywhere at the time `s` | tested before | `PlaneSpin/Attack.lean`: layers that a wind carries, `ν = 0`, spin between `-2π` and `2π`. `PlaneSpin/Test.lean`: layers that fade, for every `ν` | at one place the spin goes from `-2π` to `2π`, so a bound at one place would not do. For `ν = -1`, and in space, the claim is false, proved |
| `SpaceCertificate` | allowed start; an approximate flow with bounds `G`, `H`, `R`; one inequality; `T > E / (2ν³)` | tested before | `Certificate/Example.lean`: three crossed waves of strength 3/10 at `ν = 1`, with `G = 19/10`, `H = 12`, `R = 1/3`, `T = 7/100` | the approximate flow is not exact, proved. The start is too steep for the theorem on slow flows, proved. An earlier theorem, in Toromi, covers it by a conversion on paper |
| `SpinGrowsSmooth` | none | no test needed | it says that a flow exists, and the proof names one: `stretch` in `HeightIndep/Test.lean` | the spin has a bound at every time, so nothing becomes infinite; the speed stays below 2, proved |
| `Sperner` | a triangulated simplex, the colour rule | tested before | `Sperner/SimplexTest.lean`: an interval in two parts, a triangle in three | false without the colour rule, proved there |
| `SquareBlowup` | a solution of `u' = u²` on `[0, T)`, `a > 0` | tested here | `a = 2`, `u = 2 / (1 - 2t)`, `T = 1/2` | `T = 1/a` is reached, so the bound on `T` is exact |
| `TroubleOnlyEarly` | `ν > 0`; a solution on `[0, T)` with `T > E / (2ν³)` | tested before | `Decay/EarlyTest.lean`: layers that slide, with any wind, too steep for the theorem on slow flows | that this flow goes on for ever is known from its formula, so the test shows only that the conditions can be met |
| `ZeroFreeRegion` | height at least 3, inside the region | tested here | as for `ClassicalZeroFree` | as for `ClassicalZeroFree` |
| `ZetaZeros` | `T ≥ 2` | no test needed | a plain range of numbers | see note 5 |

## Notes

1. The sum in `Erdos269` starts at `n = 0` in Lean, with the term `1/1`, while its description starts at `n = 1`. So Lean's sum is
   1 more. That does not change whether it is irrational. The definition is copied from formal-conjectures and stays.
2. The condition `x ≠ 0` in `FermatRightTriangle` is not needed: `x = 0` gives `-y⁴ = z²`, which forces `y = z = 0`. A condition too
   many makes the statement a little weaker than it could be, not empty. There is no Lean proof of it
   here, but there is one elsewhere: `not_fermat_4_minus`, by joelcanary (19 November 2026), asks only that `y` and `z` are not 0.
3. For flows of infinite energy, such as periodic ones, the energy part of `NavierStokesScaling` reads `0 = 0`. Its
   description says so.
4. `ns3d_breakdown` in `Proofs/NS3DContinuation.lean`, and the two corollaries on breakdown in `Proofs/BealeKatoMajda.lean`, assume a solution that
   cannot be continued. We have no such solution in Lean. With friction, whether one exists is not settled. Without friction, one was published in
   November 2026 (arXiv 2611.26772). These corollaries are not among the 67 statements.
5. `ZetaZeros` bounds a number of zeros from above. It does not say that there are any, and no test here shows one. The first zero, near
   height 14.13, is well known, but we have no Lean proof of it.
