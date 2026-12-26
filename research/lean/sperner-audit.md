# Independent Pre-Release Audit: Sperner's Lemma (`LeanBoard/Sperner/`)

- **Date:** 2026-12-26
- **Auditor:** Antigravity (`macuahuitl/lean-5`)
- **Audited commit:** `68dd072` (`origin/work/4045-orch`)
- **Files audited:** `lean/LeanBoard/Sperner/{Parity,ParityTest,Facet,Incidence,Simplex,SimplexTest}.lean` (1,396 lines total)
- **Status:** Independent AI audit before board entry and release. This is **not** a human review and adds nothing to `lean/reviews.json`.

## 0. Verdict: **SOUND & READY FOR BOARD STATEMENT LOCK**

- **Statement (`sperner_simplex`):** Matches Statement C of `plan/sperner.md` character-for-character and expresses the genuine geometric Sperner's lemma for arbitrary finite triangulations of an $n$-simplex in any real vector space $E$. Uses **only Mathlib definitions** (`Geometry.SimplicialComplex`, `AffineIndependent`, `convexHull`, `Set.SurjOn`, `Set.ncard`, `Odd`) — zero custom project definitions to trust.
- **No hidden assumptions:** Works over any `[AddCommGroup E] [Module ℝ E]` (no topology, norm, inner product, or finite-dimensionality assumed on $E$); handles $n = 0$ cleanly; no `DecidableEq E` in the statement; no `ncard = 0` junk trap (`hfin` makes the counted set finite, and `Odd 0` is false).
- **Axioms & kernel replay:** All 29 checked theorems across `Parity`, `Facet`, `Incidence`, `Simplex`, and `SimplexTest` depend **exclusively** on `[propext, Classical.choice, Quot.sound]`. Zero `sorry`, `axiom`, `native_decide`, `unsafe`, `partial`, or `admit`. `LEAN_NUM_THREADS=1 lake env leanchecker LeanBoard.Sperner.Simplex` exited `0`.
- **Hypothesis minimality:** All 5 mathematical hypotheses of `sperner_simplex` (`hv`, `hK` in both directions, `hfin`, `hc`) are **strictly necessary** (explicit counterexamples in §2).
- **Non-blocking findings to clean up before/after release:**
  1. **Unused section variables (`Simplex.lean:22, 47, 72`):** `surjOn_univ_iff`, `castSucc_lowerColor`, and `image_compl_last` capture unused `[AddCommGroup E] [Module ℝ E]` section variables.
  2. **Redundant `hfin` in helper `ridge_le_two` (`Incidence.lean:328`):** `hfin` is only used to call `Set.two_lt_ncard_iff`; geometrically and via `ncard`, `ridge_le_two` holds without `hfin`.
  3. **Vacuity at `n = 0` in helper `ridge_eq_one_iff` (`Incidence.lean:365`):** `r.card = 0` forces `r = ∅`, contradicting `r ∈ K.faces` (harmless; `Simplex.lean` only invokes it for `n = m + 1 ≥ 1`).
  4. **`ParityTest.lean` does not import `Parity.lean`:** Proves two standalone `decide` congruences rather than instantiating `sperner_parity`.
  5. **Compiler warnings (21 non-`module` warnings):** Deprecations (`if_pos`/`if_neg`/`if_false`, `Set.mem_setOf_eq`, `finiteDimensional_vectorSpan_of_finite`, `notMem_affineSpan_diff`), `haveI` style hints, unused simp args, and the 3 unused section variables above.

---

## 1. Statement & Definition Audit (`sperner_simplex`)

```lean
theorem sperner_simplex {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (v : Fin (n + 1) → E)
    (hv : AffineIndependent ℝ v) (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.space = convexHull ℝ (Set.range v)) (hfin : K.faces.Finite) (c : E → Fin (n + 1))
    (hc : ∀ x ∈ K.vertices, x ∉ convexHull ℝ (v '' {c x}ᶜ)) :
    Odd {s ∈ K.faces | Set.SurjOn c s Set.univ}.ncard
```

Verified against Mathlib's definitions (`#print Geometry.SimplicialComplex`, `vertices`, `space`):

- **`K : Geometry.SimplicialComplex ℝ E`**: `faces : Set (Finset E)` is downward-closed to nonempty subsets (`isRelLowerSet_faces`), every face is affinely independent (`indep`), and `convexHull ℝ ↑s ∩ convexHull ℝ ↑t ⊆ convexHull ℝ (↑s ∩ ↑t)` (`inter_subset_convexHull`) — ruling out overlapping interiors, T-junctions, and hanging vertices.
- **`K.vertices = {x | {x} ∈ K.faces}`**: By downward closure (`K.down_closed`), `{x} ∈ K.faces` iff `x ∈ s` for some `s ∈ K.faces`, so `hc` governs every vertex of every face of `K`.
- **`K.space = ⋃ s ∈ K.faces, convexHull ℝ ↑s`**: Together with `hK`, `K` covers the closed simplex `convexHull ℝ (Set.range v)` with no overhang and no holes. Every corner `v i` is automatically an extreme point of `convexHull ℝ (Set.range v)` and therefore belongs to `K.vertices` (so `c (v i) = i`).
- **Colouring rule `hc`**: `SimplexTest.rule_iff_usual` and `rule_iff_coord_ne_zero` prove `x ∉ convexHull ℝ (v '' {c x}ᶜ)` is equivalent to both the usual face rule (`x ∈ convexHull ℝ (v '' S) → c x ∈ S`) and the barycentric-coordinate rule (`w (c x) ≠ 0`). At $n = 0$, `{0}ᶜ = ∅`, so `hc` is trivially satisfied and `{v 0}` is the unique panchromatic face (count = 1, odd).
- **Counted set `{s ∈ K.faces | Set.SurjOn c s Set.univ}`**: By `face_card_le` (`s.card ≤ n + 1`) and `Set.SurjOn c s Set.univ` (`n + 1 ≤ s.card`), every counted face has cardinality **exactly `n + 1`** (`face_card_eq`, `SimplexTest.exists_full_face`), so lower-dimensional faces are never counted.

---

## 2. Necessity of Every Hypothesis of `sperner_simplex` (Counterexamples)

No hypothesis in `sperner_simplex` is redundant:

| Hypothesis dropped | Explicit counterexample where all remaining hypotheses hold | Panchromatic count |
|---|---|---|
| `hv : AffineIndependent ℝ v` | $n = 2$, $E = \mathbb{R}$, $v = ![0, 1, 1/2]$, $K$ has faces $\{\{0\}, \{1\}, \{0,1\}\}$ (`K.space = [0,1] = convexHull {0,1,1/2}`), $c(0)=0, c(1)=1$. `hc` holds since $0 \notin [1/2, 1]$ and $1 \notin [0, 1/2]$, while no face has 3 vertices. | **0** (not odd) |
| `hK` (`⊆` direction, overhang) | $n = 1$, $E = \mathbb{R}$, $v = ![0, 1]$, $K$ triangulates $[0, 2]$ with edges $\{0,1\}$ and $\{1,2\}$, $c(0)=0, c(1)=1, c(2)=0$. `hc` holds ($0 \notin \{1\}, 1 \notin \{0\}, 2 \notin \{1\}$). Both edges are panchromatic. | **2** (not odd) |
| `hK` (`⊇` direction, hole) | $n = 1$, $E = \mathbb{R}$, $v = ![0, 1]$, $K = \{\{0\}\}$, $c(0) = 0$. `hc` holds ($0 \notin \{1\}$). | **0** (not odd) |
| `hfin : K.faces.Finite` | $n = 1$, $E = \mathbb{R}$, $v = ![0, 1]$, $K$ has faces $\{0\}$ plus $\{1/(k+1), 1/k\}$ and $\{1/k\}$ for all $k \ge 1$ (`K.space = [0,1]`, valid `SimplicialComplex`), $c(0) = 0$, $c(1/k) = 1$ for all $k \ge 1$. `hc` holds everywhere. | **0** (not odd) |
| `hc` (Sperner rule) | `SimplexTest.const_not_odd`: $n = 1$, `K1` on $[0,1]$, constant $c \equiv 0$. | **0** (not odd) |

---

## 3. File-by-File Findings (Axioms, Unused Hypotheses, Warnings, Edge Cases)

| File | Build & Axioms | Hypotheses & Mathematical Audit | Warnings / Notes |
|---|---|---|---|
| `Parity.lean` (280 lines) | PASS; `[propext, Classical.choice, Quot.sound]` | `sperner_parity`: both `hcard` and `hridge` are necessary (counterexamples: `n=1, T={{0,1,2}}, c=[0,0,1]` gives `1 ≢ 2`; 3 edges sharing a `0`-vertex with `1`-leaves gives `3 ≢ 0`). `hridge` on all `#r = n` is logically equivalent to restricting to `r ∈ T.biUnion (powersetCard n)`. Works cleanly for $n = 0$ and $T = \emptyset$. | 5 deprecation warnings (`if_pos`/`if_neg` at lines 63, 108, 242, 244, 252). |
| `ParityTest.lean` (23 lines) | PASS | **Does not import `Parity.lean`** and never instantiates `sperner_parity`; only proves two standalone `decide` congruences (`test_n0`, `test_n1_path`). Recommend importing `Parity` and applying `sperner_parity` (plus a negative test where `hridge` fails). | 0 non-`module` warnings. |
| `Facet.lean` (96 lines) | PASS; `[propext, Classical.choice, Quot.sound]` | All 4 theorems (`mem_convexHull_filter_eq`, `exists_facet_functional`, `mem_facet_iff`, `exists_facet_complex`) have minimal hypotheses (`mem_facet_iff` avoids `hv`; `exists_facet_complex` avoids `hfin` and holds cleanly at $n = 0$ with $L.\text{faces} = \emptyset$). | **0** non-`module` warnings. Cleanest file in the directory. |
| `Incidence.lean` (428 lines) | PASS; `[propext, Classical.choice, Quot.sound]` | Purely algebraic ray-closure proof (`mem_convexHull_of_ray`) avoids any topology on `E`. Two minor helper notes: (1) `ridge_le_two` (`:328`) takes `hfin` only for `Set.two_lt_ncard_iff`, though `ridge_le_two` holds without `hfin`; (2) `ridge_eq_one_iff` (`:365`) is vacuously true at $n = 0$ (`r.card = 0` contradicts `r ∈ K.faces`), which is harmless because `Simplex.lean` only calls it for `n = m + 1`. | 10 warnings: unused simp arg `he` (`:22`); 3 `haveI` hints (`:137, 140, 166`); 6 deprecations (`if_false` `:68`, `finiteDimensional_vectorSpan_of_finite` `:139, 167`, `Set.mem_setOf_eq` `:289, 292`, `notMem_affineSpan_diff` `:310`). |
| `Simplex.lean` (172 lines) | PASS + **`leanchecker` OK**; `[propext, Classical.choice, Quot.sound]` | `sperner_simplex` has exact hypotheses, clean induction on `n` generalizing `K`, no hidden assumptions. **3 public helpers capture unused `[AddCommGroup E] [Module ℝ E]` section variables** (`surjOn_univ_iff` `:22`, `castSucc_lowerColor` `:47`, `image_compl_last` `:72`). | 6 warnings: 3 `unusedSectionVars` (`:22, 47, 72`) and 3 `Set.mem_setOf_eq` deprecations (`:77, 140, 148`). |
| `SimplexTest.lean` (397 lines) | PASS; `[propext, Classical.choice, Quot.sound]` | Strong sanity suite: proves equivalence of `hc` with usual face rule and barycentric coordinates, checks `K1` (1D, count 1), `K2` (2D, count 1), and `const_not_odd` (rule broken, count 0). Minor optional additions: (a) derive `v i ∈ K.vertices` from `hv` + `hK` in `corner_color`; (b) add a 3-panchromatic-cell example (`Odd` beyond 1) and an $n = 0$ test. | 2 warnings: unused simp arg `Pi.single_apply` (`:31, 57`). |

---

## 4. Board-Entry & Release Checklist Notes

1. **Trusted statement lock:** When splitting for the board (`CLAUDE.md` §3), put the exact signature of `sperner_simplex` into `lean/LeanBoard/Statements/SpernerSimplex.lean` (importing only `Mathlib`), lock its hash in `lean/statements.lock`, and re-export via `lean/LeanBoard/Proofs/SpernerSimplex.lean` importing `LeanBoard.Sperner.Simplex`.
2. **Optional polish before locking/Mathlib PR:** Fix the 3 `unusedSectionVars` in `Simplex.lean`, the 16 deprecation/`haveI`/unused-simp warnings across `Parity`/`Incidence`/`Simplex`/`SimplexTest`, and make `ParityTest.lean` import and instantiate `sperner_parity`.
3. **Review guide wording (`lean/review-guide.json`):** Note clearly that (a) $E$ is any real vector space, (b) `K.faces.Finite` is essential (infinite triangulations with 0 panchromatic cells exist), and (c) `ncard` counts only top-dimensional (`n + 1`-vertex) faces because `Set.SurjOn` and `AffineIndependent` force `s.card = n + 1`.
