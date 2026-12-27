# Our "none found" against atlas-lean and formal-papers

- **Date:** 27 December 2026. **By:** a subagent of Claude. No second AI has checked this search yet.
- **Question:** for every page that says "none found", or that names a part as ours: is that part in one of these two collections?
- **Answer:** one page was wrong, `bar-tiling`. One sentence of `ns-clay-definitions` said too much. Five other pages got a near find. For the rest we found nothing.
- We read the statements in the source. We built none of the code. "None found" is about this search only.

## What was searched

| Collection | Commit | Lean files | Public since |
|---|---|---|---|
| [facebookresearch/atlas-lean][a], folder `library/` | `59c15124e53acaaffcf98f9888fad4b827fa182e`, 17 December 2026 | 74,815 | files have their own dates; the repository was created on 26 May 2026 |
| [google-deepmind/formal-papers][p], folder `PaperLib/` | `a83cc06f548cf3e81555fba2de928e8d66fbe8e5`, 24 December 2026 | 43,617 | 4 December 2026, in one import; earlier dates of its proofs are not visible |

[a]: https://github.com/facebookresearch/atlas-lean/tree/59c15124e53acaaffcf98f9888fad4b827fa182e/library
[p]: https://github.com/google-deepmind/formal-papers/tree/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib

## How

1. A script wrote every theorem, lemma, definition and structure on one line, with its whole statement and its comment. That gave
   617,736 lines for atlas-lean and 2,066,189 lines for formal-papers.
2. We searched these lines by content: the types, the constants, the shape of the formula, and several names for one thing.
3. We opened the files of the near finds and read the statements there.

**Limits.** The script cuts the text by keywords, so a statement in an unusual form can be missing. A theorem in words that we did not
think of can be missed. Of the lines that a search gave, we read the ones that looked near, and not all.

**Not every theorem there is proved.** In formal-papers a "megatheorem" is a private axiom: the statement is assumed. The README of the project says so.
In atlas-lean the folder `WantedExt` holds statements that are only wanted. We left it out of the index. Neither counts as a proof.

## Pages that changed

| Our entry | The find | What we did |
|---|---|---|
| `bar-tiling` | formal-papers, `Combinatorics/BoardTiling/RectTiling.lean`, line 786, `dvd_width_or_dvd_height_of_isPerfectlyTileableBy`. If `p` divides the width or `q` the height of every tile, then `p` divides the width or `q` the height of the board. With `p = q = k` this is our hard half. The easy half is not stated; it follows on paper from the lemmas on gluing boards | **The page was wrong.** The label is now "exists" |
| `ns-clay-definitions` | formal-papers, `Analysis/PDE/IncompressibleVorticity/Basic.lean`, line 957, `not_isClassicalNavierStokes3D_radial`. The flow `x ↦ x` solves no equations, in its own definitions and without outside force. This is close to our third test | The page said "the last three tests in no Lean project". Now: the last two |
| `schur-fermat-mod-p` | formal-papers, `FieldTheory/Finite/PowerWaring.lean`, line 536, `abs_twoPowRepCount_sub_natCard_le`. See below. Schur's colouring theorem is in both: atlas-lean `MathlibExt/Combinatorics/SchurRamsey.lean`, line 42, and formal-papers `Combinatorics/ExtremalGraphTheory/SchurNumbers.lean`, line 143 | A new sentence and a link. The label stays "part" |
| `mathlib-sperner` | atlas-lean, `MathlibExt/Combinatorics/SpernerParity.lean`, line 225, `odd_fully_labelled`, 10 December 2026. The odd number, for every finite complex without geometry. It assumes how many cells meet at each face. In formal-papers, `AlgebraicTopology/SimplicialComplex/Sperner.lean`: the same step for pseudomanifolds, and the lemma for one regular way of cutting | The sentence on arbitrary triangulations is now exact |
| `ns-mirror-walls` | formal-papers, `Analysis/PDE/NavierSlip/Uniqueness.lean`, line 914. A mirror symmetry stays, for flows with friction in a plane channel whose walls let the fluid slip | A new sentence. An earlier proof was already named |
| `ns-start-decides` | the same file, line 400. Equal starts give equal flows in that channel. No bound for different starts | A new sentence |
| `fermat-right-triangle` | atlas-lean, `MathlibExt/NumberTheory/FLT/FourDifference.lean`, line 267, 10 December 2026. `x⁴ − y⁴ = z²` for fractions gives `y = 0` or `z = 0` | A new link. The page already named an earlier proof, of 19 November |

**Schur in more detail.** Let `e` divide `|F| − 1` and `a ≠ 0`. The number of pairs with `xᵉ + yᵉ = a` differs from `|F|` by at most
`(e − 1)(e − 2)√|F| + (e − 1)`. Take `a = 1` and `e = gcd(n, p − 1)`. The `n`-th powers are then the `e`-th powers, and `e ≤ n`. At most `2e` pairs have
`x = 0` or `y = 0`. So for large `p` a pair without 0 is left, and with `z = 1` this is our theorem. We made these steps on paper. They are not stated
there, and we found no theorem on `xⁿ + yⁿ = zⁿ` modulo primes with all three numbers not 0. The same file has Small's theorem (line 653): every
number is a sum of two `k`-th powers if `(k − 1)⁴ < |F|`. There a power of 0 is allowed.

## Nothing found: the words and the nearest finds

| Our entry | Searched for | Nearest |
|---|---|---|
| `hidden-orchard-squares` | visible and invisible points; blocks of pairs with a common divisor; the Chinese remainder theorem with two running indices | atlas-lean: the share of visible points in a square (`VisibleLatticeSquare.lean`), and when a point is visible (`LatticeSegmentVisibility.lean`). formal-papers: a run of whole numbers in a line, none coprime to `n` (`NumberTheory/Jacobsthal/Basic.lean`, line 368). No square block |
| `lattice-polygons` | regular polygons, triangles with equal sides and regular simplices with whole or rational corners; the crystallographic restriction; Niven's theorem | atlas-lean: a rational tangent (`NivenRationalTangent.lean`); no triangle with whole equal sides has a whole area (`IsoscelesHeron.lean`); 17 wallpaper groups. formal-papers: the least equation of `2 cos(2π/n)` (`CosineMinpoly.lean`). None speaks of corners on a grid |
| `conway-soldiers` | peg solitaire, pegs, armies, jumps, pagoda functions, weights with the golden ratio | atlas-lean has pebbling games on graphs. No jumps on a board |
| `ns-film-backwards`, `ns-friction-arrow` | flow with time reversed, `-t` with a minus sign on the velocity, energy that falls, a flow that comes back | exact flows only: layers that slide, pipes, Taylor–Green |
| `ns-spin-grows-smooth` | vorticity with growth, unbounded, a limit at infinity; two-and-a-half-dimensional; formulas such as `f (x - t * g y)` | the law for the vorticity in the plane and in space (`IncompressibleVorticity`, `PlanarVorticity`). No growth |
| `ns-space-continuation`, `ns-space-spin` | continuation, blow-up, a bound on the vorticity in time, Beale, Kato, Majda | no theorem on a flow that goes on. formal-papers has definitions and identities |
| `ns-comes-to-rest`, `ns-space-trouble-early`, `ns-space-certificate` | decay of the energy, Poincaré, small starts, how long a flow lasts, stability of an approximate flow | atlas-lean: one wave that fades (`ShearReduction.lean`). formal-papers: a lemma of Grönwall's kind that assumes the energy inequality (`IncompressibleFluid.lean`, line 486) |
| `ns-plane-frictionless`, `ns-plane-global`, `ns-space-same-height`, `ns-plane-max-spin` | flows in the plane for all times, a greatest vorticity, flows that do not depend on the height | formal-papers: a flow for all times in the slip channel is a megatheorem, so it is **assumed there and not proved** |
| `ns-plane-friction-to-zero`, `ns-space-friction-to-zero` | viscosity to 0, the inviscid limit | none |
| `ns-space-helicity` | helicity, velocity times vorticity under an integral | atlas-lean: Kelvin's theorem on circulation (`Domains/Physics/KelvinCirculation.lean`, line 476). No helicity of a flow |
| `ns-clay-definitions`, the last two tests | a flow that speeds up by itself, a pressure that does not repeat, more than one solution | none |
| `anning-erdos`, the bound `2(2a + 1)(2b + 1)` | whole-number distances with a bound on how many points | atlas-lean has the infinite theorem, which our page names. No such bound |
| `erdos-1084-easy-upper-d2`, `erdos-889-v0-gt-1`, `erdos-269-infinite` | the numbers of the problems; `3n` pairs at the least distance; irrational sums with least common multiples | none. Our pages name proofs in other projects |
| `np-union` | "or" and "and" for NP | atlas-lean: NP under a change of the question in polynomial time (`Preimage.lean`). No "or" or "and" |
| `bonse`, `prime-polynomial`, `fibonacci-nim` | in formal-papers: Bonse, primorials against squares, polynomials with prime values, Nim | none in formal-papers. Our pages name the proofs in atlas-lean |

The three theorems of Mertens are on our list as "stronger". atlas-lean has them inside other proofs too. This changes nothing on those pages.
