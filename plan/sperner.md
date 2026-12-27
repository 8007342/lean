# Sperner's lemma: what exists, and what we could state

Status: research, 2026-12-21, by an AI model (Claude). The drafts of A and C are **unchecked**; B has been compiled and proved.
"Read" means the statement was read in its source at the commit named. Nobody re-ran the other projects' proofs.

**Update 2026-12-26:** statement B is proved here (`lean/LeanBoard/Sperner/Parity.lean`, by Big Pickle in OpenCode, checked by Claude and,
for the edge cases, by Codex): no `sorry`, the three standard axioms. The statement was compiled unchanged. It is not on the board, because it is
not the lemma people know (section 4, B). Next is C, for which B is the counting step.

**Links marked † contain proofs or proof outlines.** An agent in the three-arm experiment must not open them.

## 1. Result

1. **The general statement has already been proved in Lean 4.** `Solpin-manai/sperner-lean`, 2026-12-02: any finite
   triangulation of the standard simplex, any dimension, an odd number of panchromatic cells. It is not in Mathlib.
2. **Mathlib v4.37.1 has no Sperner lemma on triangulations.** `IsAntichain.sperner` (`Mathlib/Combinatorics/SetFamily/LYM.lean`)
   is the other theorem of that name, about antichains.
3. **Mathlib already has the parts for a statement**, so none of the candidates below needs a new structure.
4. **As a test set for the experiment, Sperner is weak.** Complete public proofs exist, and the classical proof is in
   every textbook. An arm with web access could copy one, and a model may have seen one in training. "New to every
   arm" (`plan/cloud-and-local.md`, section 3) does not hold in the strict sense.

What would still be new here: a proof on the current Mathlib with our checks, or candidate C, which we did not find proved.

## 2. Formal proofs we found

### Lean 4, outside Mathlib

| Project (commit) | Licence | Statement | State |
|---|---|---|---|
| [Solpin-manai/sperner-lean](https://github.com/Solpin-manai/sperner-lean)† (`9655203178`) | Apache-2.0 | **General**: finite `SimplicialComplex` whose space is `stdSimplex ℝ (Fin (m+1))`; the number of panchromatic faces is odd | Read. No `sorry` in the built library `Mathlibb/`; older scratch files at the root have some. Its public CI passed at this commit. Lean 4.27.0-rc1. The README says an AI model wrote the inductive step and the geometry, and that no person has read the proof line by line |
| [DINGCHUAN-ZHENG/SpernerBrouwer](https://github.com/DINGCHUAN-ZHENG/SpernerBrouwer)† (`7768349323`) | Apache-2.0 | Iterated **barycentric** subdivisions of any nondegenerate simplex in a real vector space: odd count, and a signed count equal to 1 | Read. No `sorry` or `axiom` found. Lean 4.36.0. Also proves Brouwer |
| [vltanh/lean4-fixed-point](https://github.com/vltanh/lean4-fixed-point)† (`5f650f00b1`) | Apache-2.0 | Iterated **barycentric** subdivisions of the standard simplex: the count is 1 in `ZMod 2` (from the documentation) | Read. The `sorry` lines found are in a separate challenge file. Lean 4.36.0-rc2 |
| [marpaia/crnt-lean](https://github.com/marpaia/crnt-lean)† (`7386777488`) | MIT | The **Kuhn grid** triangulation of the simplex, side `N > 0`, any dimension: odd count | Read. No `sorry` as a proof step found in the Sperner files. Lean 4.34.0 |
| [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4)† (`93a3eed336`) | MIT | **Cubical** version (Kuhn): labels on a grid in a cube; an odd number of complete simplices | Read. No `sorry` or `axiom` found. Lean 4.35.0 |
| [sneed-and-feed/lean-theorems-1](https://github.com/sneed-and-feed/lean-theorems-1)† (`774fb492a4`) | CC0-1.0 | **Combinatorial**: a finite family of (n+1)-sets in which each facet lies in one or two of them; the parity of panchromatic sets equals that of boundary doors | Read. No `sorry` or `axiom` in `SpernerND.lean`; other files of that repository have both. Lean 4.34.0-rc1 |

The exact general statement, from `tools/Statement.lean` of the first project, with its definitions:

```lean
structure Triangulation (n : ℕ) where
  toComplex : SimplicialComplex ℝ (Fin (n + 1) → ℝ)
  space_eq : toComplex.space = stdSimplex ℝ (Fin (n + 1))
  faces_finite : toComplex.faces.Finite
-- IsSpernerColoring S c  :  ∀ ⦃x i⦄, x ∈ S.vertices → x i = 0 → c x ≠ i
-- IsPanchromatic c X     :  Set.SurjOn c X Set.univ
example {m : ℕ} (T : Triangulation m) (c : (Fin (m + 1) → ℝ) → Fin (m + 1))
    (hc : IsSpernerColoring T.toComplex c) :
    Odd {s ∈ T.toComplex.faces | IsPanchromatic c s}.ncard
```

The barycentric one, from `SpernerBrouwer/Sperner.lean`:

```lean
theorem odd_card_fullyLabelled {n : ℕ} (v : Fin n → E) (lam : E → Fin n)
    (h : ∀ i, ∀ x ∈ convexHull ℝ (v '' {i}ᶜ), lam x ≠ i) (k : ℕ) :
    Odd #{w : Fin k → Perm (Fin n) | Bijective (lam ∘ iterCell v k w)}
```

The other statements, from the sources (`crnt-lean`, `lean4-fixed-point`, `lean-theorems-1`):

```lean
theorem sperner_odd_rainbow {m N : ℕ} (col : SpernerColoring m N) (hN : 0 < N) :
    Odd #{c : Cell m N | IsRainbowCell col c}
theorem count_eq_one : ∀ (r n : ℕ) (h : (Fin (r + 1) → ℝ) → Fin (r + 1)),
    (∀ v ∈ simplex r, v (h v) ≠ 0) → count n h univ = 1
theorem sperner_nd_parity (M : PseudomanifoldND α n) (c : α → Fin (n + 1)) :
    (M.topSimplices.filter (isPanchromatic c)).card % 2 =
    (M.boundaryFacets.filter (isDoor c)).card % 2
```

Seen in search results only, not opened: a cubical Sperner lemma in
[complexitylib PR 3540](https://github.com/cslib-community/complexitylib/pull/3540)†, and
[Formalizing Scarf, Brouwer, and Nash in Lean](https://arxiv.org/pdf/2607.05987)†.

### Mathlib 4: open issue, nothing merged

[Issue 25231](https://github.com/leanprover-community/mathlib4/issues/25231)† ("good first issue", open since 2025-05-27)
is the real source of our entry. A maintainer there said that a version for dimension 2 only is not wanted. The proof of
2026-12-02 is announced in its comments. Mathlib code is Apache-2.0.

| PR | State on 2026-12-21 | Content |
|---|---|---|
| [42788](https://github.com/leanprover-community/mathlib4/pull/42788)† | open, merge conflict | Definitions for facets and ridges only; no Sperner theorem |
| [38897](https://github.com/leanprover-community/mathlib4/pull/38897)† | open, waiting for the author | Dimension 1 only |
| [38446](https://github.com/leanprover-community/mathlib4/pull/38446)† | closed | Combinatorial parity on an abstract cell structure; the odd boundary count is a hypothesis. **Closed because the code was AI-generated and below Mathlib's standard** |
| [34310](https://github.com/leanprover-community/mathlib4/pull/34310)† | closed | States the general theorem but **rests on an added `axiom`** (`double_counting_parity_mod_two`). As written it relates two sets with almost no hypotheses, so it looks false |
| [31755](https://github.com/leanprover-community/mathlib4/pull/31755)† | closed | Earlier version of 34310, with 8 axioms by its own description |

So an AI-written proof from us is unlikely to be welcome there, whatever its state. That is the operator's decision.

### Other systems

| System | What | Licence | Statement |
|---|---|---|---|
| Lean 3 | Dillies and Mehta, branch [`sperner-again`](https://github.com/leanprover-community/mathlib3/blob/sperner-again/src/combinatorics/simplicial_complex/sperner.lean)† of mathlib3 | Apache-2.0 (mathlib3) | General, for a finite full-dimensional complex with space `std_simplex`: odd count. **Unfinished**: one `sorry` in the file, inside `strong_sperner`. Read |
| Isabelle/HOL | [`HOL-Analysis/Brouwer_Fixpoint`](https://isabelle.in.tum.de/dist/library/HOL/HOL-Analysis/Brouwer_Fixpoint.html)†, `kuhn_combinatorial` | BSD-style (Isabelle) | **Kuhn's** cubical form, not Sperner's lemma by name. Below. Read in the GitHub mirror |
| Mizar | K. Pąk, *Sperner's Lemma*, Formalized Mathematics 18 (2010), 189–196, [doi:10.2478/v10037-010-0022-x](https://doi.org/10.2478/v10037-010-0022-x)†, article `SIMPLEX1` | GPL-3.0 or CC BY-SA 3.0 | **Barycentric** subdivision: a function sending each vertex of the subdivision to a vertex of a face containing it takes some cell onto the whole simplex. Read on 27 December 2026 in the GitHub copy of the library: [`SIMPLEX1:46`](https://github.com/MizarSystem/MML/blob/047822c4d814630b28eec8ca6b455e9eb912d5ff/abstr/simplex1.abs#L461) says that the count is odd (`2*n+1`), for any affinely independent corners, and `SIMPLEX1:47` that such a cell exists |
| HOL Light | Brouwer's theorem: `BROUWER` in [`Multivariate/degree.ml`](https://github.com/jrh13/hol-light/blob/master/Multivariate/degree.ml) | BSD-style (HOL Light) | No "Sperner" or "Kuhn" in that file. The other files were not searched |
| Coq/Rocq | **None found** | | Web searches and a GitHub search by repository name found none. The Coq list of the 100 theorems could not be reached, so this is weak evidence |

```isabelle
lemma kuhn_combinatorial:
  assumes "0 < p"
    and "∀x j. (∀j. x j ≤ p) ∧ j < n ∧ x j = 0 ⟶ lab x j = 0"
    and "∀x j. (∀j. x j ≤ p) ∧ j < n ∧ x j = p ⟶ lab x j = 1"
  shows "odd (card {s. ksimplex p n s ∧ (reduced n∘lab) ` s = {..n}})"
```

Not reached at all: the Archive of Formal Proofs and the 100-theorems page. An AFP entry could exist.

## 3. What Mathlib v4.37.1 has

Read in the tag `v4.37.1` (`58f6e1abec`).

| Need | Name | File |
|---|---|---|
| Geometric complex | `Geometry.SimplicialComplex 𝕜 E`, with `faces`, `vertices`, `facets`, `space` | `Mathlib/Analysis/Convex/SimplicialComplex/Basic.lean` |
| Abstract complex | `PreAbstractSimplicialComplex ι`, `AbstractSimplicialComplex ι` | `Mathlib/AlgebraicTopology/SimplicialComplex/Basic.lean` |
| Standard simplex as a set | `stdSimplex 𝕜 ι` | `Mathlib/Analysis/Convex/StdSimplex.lean` |
| Simplex on given points | `AffineIndependent`, `Affine.Simplex` (`closedInterior`) | `Mathlib/LinearAlgebra/AffineSpace/` (`Independent.lean`, `Simplex/Basic.lean`) |
| Double counting | `Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow` | `Mathlib/Combinatorics/Enumerative/DoubleCounting.lean` |
| Subdivision of simplicial **sets** | `SSet.sd` | `Mathlib/AlgebraicTopology/SimplicialSet/Subdivision.lean` |

Not found: a triangulation structure, purity, pseudomanifolds, the boundary of a geometric complex, or a subdivision of a
geometric complex. `SSet.sd` is categorical and does not help to state the lemma. A triangulation can be said directly:
`K.space = stdSimplex ℝ (Fin (n + 1))`.

## 4. Candidate statements (draft Lean, unchecked)

### A. Geometric, standard simplex

For every finite triangulation of the standard n-simplex and every Sperner colouring of its vertices, the number of cells
with all n + 1 colours is odd.

```lean
-- UNCHECKED
theorem sperner {n : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ))
    (hK : K.space = stdSimplex ℝ (Fin (n + 1))) (hfin : K.faces.Finite)
    (c : (Fin (n + 1) → ℝ) → Fin (n + 1))
    (hc : ∀ x ∈ K.vertices, x (c x) ≠ 0) :
    Odd {s ∈ K.faces | Set.SurjOn c s Set.univ}.ncard
```

- Says the same as the 2026-12-02 proof, with the hypotheses unbundled.
- `hfin` is needed. Cut a segment at 1, 1/2, 1/3, … and add the point 0 as a face: this is a complex with space [0, 1].
  Give 0 one colour and every other vertex the other colour; no cell has both.
- Leaves out: other simplices, and which cells are counted (a face with all colours has exactly n + 1 vertices, but the
  statement does not say so).

### B. Combinatorial, no geometry

Take finitely many (n+1)-sets such that each n-set lies in at most two of them. The number of sets with all colours has the
same parity as the number of boundary n-sets that carry exactly the colours other than the last.

```lean
-- UNCHECKED
open Finset in
theorem sperner_parity {α : Type*} [DecidableEq α] {n : ℕ} (T : Finset (Finset α))
    (hcard : ∀ t ∈ T, #t = n + 1)
    (hridge : ∀ r : Finset α, #r = n → #{t ∈ T | r ⊆ t} ≤ 2)
    (c : α → Fin (n + 1)) :
    #{t ∈ T | t.image c = univ} ≡
      #{r ∈ T.biUnion (powersetCard n) |
        #{t ∈ T | r ⊆ t} = 1 ∧ r.image c = univ.erase (Fin.last n)} [MOD 2]
```

- The easiest to check by eye and by computer on small cases, but **not Sperner's lemma as people know it**: there is no
  simplex, no boundary rule, and no claim that a fully coloured cell exists. Our card text would not describe it.
- Already proved in substance by `lean-theorems-1` and by the closed PR 38446.

### C. Geometric, any simplex

The same as A for a simplex with any affinely independent corners in any real vector space. The colour of a vertex names a
corner, and the vertex must not lie on the face opposite to that corner.

```lean
-- UNCHECKED
theorem sperner_simplex {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (v : Fin (n + 1) → E) (hv : AffineIndependent ℝ v)
    (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.space = convexHull ℝ (Set.range v)) (hfin : K.faces.Finite)
    (c : E → Fin (n + 1))
    (hc : ∀ x ∈ K.vertices, x ∉ convexHull ℝ (v '' {c x}ᶜ)) :
    Odd {s ∈ K.faces | Set.SurjOn c s Set.univ}.ncard
```

- The closest to the usual picture ("a triangle"). We found no formal proof of this form for arbitrary triangulations.
- Mathematically it is A after a change of coordinates, so it is not a new theorem.
- Leaves out: ordered fields other than ℝ, and orientation (the signed count).

## 5. Recommendation

- **For the site:** state **C**, and say plainly that A was proved elsewhere on 2026-12-02. If C is awkward, state A.
- **For the experiment:** choose lemmas without a public proof, or run every arm without web access and report the
  training-data risk. B is the worst choice.
- **To correct in `lean/problems.json`** (not changed here): `elsewhere.formal` is `unknown` and its text says no search was
  made; `sourceUrl` can point to issue 25231. `plan/roadmap.md` says "not yet stated anywhere", which is wrong.

Before locking: compile the drafts, and test A or C on a triangulated segment and triangle, with one colouring that breaks
the boundary rule.

## 6. The way to C (2026-12-26)

From Codex's breakdown. B is proved and does the counting. The files are in `lean/LeanBoard/Sperner/`.

| Step | Says | File | Who |
|---|---|---|---|
| C1 | a face has all colours exactly when it has n + 1 vertices and its colours are all of them | `Simplex.lean` | **proved 2026-12-26** (subagent of Claude) |
| C2 | the top cells as a finite set, and `ncard` as a filter on it | `Simplex.lean` | **proved 2026-12-26** (subagent of Claude) |
| C3 | a vertex on the facet opposite i does not have colour i; so a boundary ridge with the first n colours lies on the last facet | `Simplex.lean` | **proved 2026-12-26** (subagent of Claude) |
| C4 | a ridge lies in at most two top cells | `Incidence.lean` | **proved 2026-12-26** (subagent of Claude) |
| C5 | it lies in exactly one if and only if it lies on a facet of the big simplex | `Incidence.lean` | **proved 2026-12-26** (subagent of Claude) |
| C6 | the faces on one facet triangulate that facet | `Facet.lean` | **proved 2026-12-26** (subagent of Claude) |
| C7 | induction on n with B, C1 to C6 and the colours renumbered; n = 0 directly | `Simplex.lean` | **proved 2026-12-26**: `sperner_simplex`, statement C word for word |

- **Idea for C4 and C5:** take a point inside the ridge and cut the affine span at the ridge's hyperplane. On each side at most one top cell,
  because two would overlap. At least one on each side that lies in the big simplex, because the finitely many faces cover it. Inside the big simplex
  there are two such sides, on its boundary one. Keep "at most" and "at least" as separate lemmas.
- **Bound found by Big Pickle:** every face has at most n + 1 vertices (`AffineIndependent.card_le_card_of_subset_affineSpan`).
- **Done:** a full build passes, with the three standard axioms only. Codex broke the proof into steps, Big Pickle proved B, subagents of Claude the rest.
- **Tested** (`SimplexTest.lean`): a segment in two and a triangle in three, counted by hand; with one colour everywhere the count is 0, so the rule is
  needed; and `rule_iff_usual`: our rule is the usual one (a vertex on the face of some corners has the colour of one of them), in every dimension.
- **Audited** by Antigravity (`research/lean/sperner-audit.md`): sound, no hidden assumption, and a counterexample for each hypothesis that is dropped.
- **Clean up after the release** (none of it changes the theorem): `ParityTest.lean` does not import `Parity.lean`, so it tests nothing about `sperner_parity`;
  it should use it, with one case that breaks the ridge rule. Unused variables in three helpers of `Simplex.lean`, `hfin` in `ridge_le_two`, about
  20 warnings, and more tests (a count of 3; n = 0). A subagent of Claude takes it.
- **Next:** the board entry (statement locked, explanation, picture, full kernel check).
