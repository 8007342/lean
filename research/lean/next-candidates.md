# Next three theorem candidates (AF, AG, AH)

27 December 2026, by an AI agent (Antigravity, Google). Searched before proposing, not after building.

**How we searched.** Full-text `rg` across four local pinned corpora, plus targeted web searches of Isabelle AFP and GitHub Lean 4 repositories:
- `tamnd/math3-lean` at `531be4f15d140cfb2c6cc0bed14de0452bc300b4` (whole repo)
- `facebookresearch/atlas-lean` at `59c15124e53acaaffcf98f9888fad4b827fa182e` (`library/`, excluding `WantedExt/`)
- `google-deepmind/formal-papers` at `a83cc06f548cf3e81555fba2de928e8d66fbe8e5` (`PaperLib/`)
- Local Mathlib `v4.37.1` (`lean/.lake/packages/mathlib/Mathlib`)
- Web search on `isa-afp.org` and `github.com` (Lean 4 / Isabelle).

"None found" means: not found on 27 December 2026 in the places listed above. Nothing was built in Lean. Every concrete example below (except the ungenerated 31-jump peg solitaire sequence, flagged honestly) was verified by an independent Lua script.

## Candidates

| Statement in plain words | Who has it in Lean / Isabelle | Hardest step for us, size | What a first-time reader gains |
|---|---|---|---|
| **AF. Every Lights Out board can be cleared from all-lit (Sutner, 1989).** On any finite graph, pressing each button flips itself and its neighbours mod 2; some set of presses turns all lights off. Plus explicit `3×3` unique solution and `4×4`/`5×5` quiet patterns & unsolvable single-light states. | **Partial framework in Lean:** `formal-papers` (`PaperLib/Combinatorics/SimpleGraph/LightsOut/{Defs,Neighborhood,NullspaceMatrix,GridSpectrum}.lean`) has the matrix equation, even dominating sets, and grid nullspace GCD theory, **not** Sutner's all-ones theorem. Palomar registry mentions square Lights Out nullity mod 4 (not opened). **None found in `math3-lean`, `atlas-lean`, Mathlib, or Isabelle AFP.** | Show `vᵀ (1 + A) v = vᵀ 1` over `ZMod 2` using symmetry and zero diagonal of `A`, then `1 ∈ (ker M)⊥ = im M` by rank-nullity / bilinear non-degeneracy. 120–200 lines. | One crisp parity trick proves a surprising universal fact for *every* graph, while `4×4` and `5×5` show *some* single-light boards are still impossible. |
| **AG. De Bruijn's Harmonic Brick Theorem (1969).** A `1 × 2 × 4` brick (or more generally any harmonic brick `d₁ ∣ d₂ ∣ ⋯ ∣ d_k`) packs an `a × b × c` box if and only if the box's sides can be matched so each brick side divides its box side. In particular, `6 × 6 × 6` cannot be packed by `1 × 2 × 4` bricks even though `8 ∣ 216`. | **None found** in `math3-lean`, `atlas-lean`, `formal-papers`, Mathlib, or Isabelle AFP. (`formal-papers/PaperLib/Combinatorics/IntegerTiling/Cuboid.lean` is about 1D periodic integer tilings in `ℤ/Mℤ`, not 3D brick packing.) | For `1 × 2 × 4`: `2 × 2 × 2` checkerboard weight `w(x,y,z) = (−1)^(⌊x/2⌋+⌊y/2⌋+⌊z/2⌋)` gives `0` on every brick and `8 ≠ 0` on every `(4p+2) × (4q+2) × (4r+2)` box (100–160 lines). For general harmonic `d₁ ∣ d₂ ∣ d₃`: roots-of-unity weighting (300–450 lines). | Direct 3D sequel to `BarTiling.lean` (`1 × 4` bars cannot tile `6 × 6`). Shows why dividing the volume is not enough. |
| **AH. English (33-hole) and French (37-hole) Peg Solitaire (Klein 4-group invariant).** Moving by orthogonal peg-jumps leaves the `K₄ × K₄` diagonal XOR invariant unchanged. On the French 37-hole board with center empty, *no* single peg can ever remain; on the English 33-hole board with center empty, a single remaining peg can only sit in `{(3,3), (0,3), (6,3), (3,0), (3,6)}` (plus an explicit 31-jump witness reaching `(3,3)`). | **None found** for English/French boards or the Klein-4 invariant in `math3-lean`, `atlas-lean`, `formal-papers`, Mathlib, or Isabelle AFP. (`atlas-lean/library/CSLibExt/Complexity/NPComplete/PegSolitaireDefs.lean` defines Generalized Hi-Q for NP-completeness only.) | Define the two-copy `K₄` invariant (using `(r + c) % 3` and `(r − c) % 3`), prove invariance under every orthogonal jump, evaluate the two boards, and verify an explicit 31-jump witness by `decide +kernel`. 150–220 lines. | Classic childhood puzzle explained by a tiny 4-element group — instantly kills the French board in one line and narrows 33 holes to 5. |

**Backup (AI) — Gomory's Doubly-Deficient Chessboard Domino Theorem.** On any `2m × 2n` board (`m, n ≥ 1`), removing *any* two squares of opposite colour leaves a domino-tilable board (the converse of the mutilated chessboard impossibility). *Prior art checked:* `math3-lean/Math3/D11/Ch08ColouringTiling.lean` proves only the colour-balance obstruction (`tile_balance`) and `Math3/D2/Ch06TransferMatrices.lean` treats `2 × n` Fibonacci counts; Isabelle `FunWithTilings` proves only the mutilated chessboard impossibility; **none found** for Gomory's converse in any of the searched sources. It is short (80–120 lines via a Hamiltonian cycle on `2m × 2n`), so it is a great warm-up if a smaller theorem is wanted first.

---

## Detailed proposals

### AF — Lights Out: Sutner's All-Ones Theorem (1989)

```lean
/-- Closed neighborhood matrix `M = 1 + A` of a finite simple graph over `ZMod 2`. -/
def closedAdj {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V (ZMod 2) := 1 + G.adjMatrix (ZMod 2)

/-- **Sutner's All-Ones Theorem.** Every finite simple graph has a toggle vector `x : V → ZMod 2`
that flips all lights from `1` (all lit) to `0` (all off). -/
theorem sutner_all_ones {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ x : V → ZMod 2, closedAdj G *ᵥ x = fun _ => 1
```

Plus concrete grid companions (all verified by Lua GF(2) elimination):
- `3 × 3`: full rank `9` (nullity `0`); unique all-ones solution `1.1 / .1. / 1.1`.
- `4 × 4`: rank `12` (nullity `4`); all-ones solution `1111 / 1..1 / 1111 / ....`; quiet pattern `.111 / 1.1. / 11.. / 1...` proving single light `(0, 1)` is unsolvable.
- `5 × 5`: rank `23` (nullity `2`); all-ones solution `.11.1 / .111. / ..111 / 11.11 / 11...`; quiet pattern `.111. / 1.1.1 / 11.11 / 1.1.1 / .111.` proving single light `(0, 1)` is unsolvable.

*Proof sketch:* Let `M = closedAdj G` over `ZMod 2`. Since `G.Adj` is symmetric and irreflexive, `M` is symmetric with `M v v = 1` for all `v`. For any `v : V → ZMod 2`:
`v ⬝ᵥ (M *ᵥ v) = ∑ i, M i i * v i * v i + ∑_{i ≠ j} M i j * v i * v j`.
In `ZMod 2`, off-diagonal pairs `(i, j)` and `(j, i)` cancel, and `v i * v i = v i`, leaving `v ⬝ᵥ (M *ᵥ v) = ∑ i, v i = v ⬝ᵥ 1`.
Hence every `v ∈ ker M` satisfies `v ⬝ᵥ 1 = 0`, so `1 ∈ (ker M)⊥`. Since `M` is symmetric over a finite-dimensional vector space (with the standard non-degenerate dot product), `(ker M)⊥ = range M`, so `∃ x, M *ᵥ x = 1`.

*Test plan:* `K_0` (empty graph), `K_1`, `P_2` (singular, yet all-ones is solvable by pressing either vertex!), `3×3` unique solution, `4×4` and `5×5` all-ones solutions + unsolvable single-light `(0, 1)` witnesses. Hostile check: dropping irreflexivity (`M v v = 0`) breaks `sutner_all_ones` on a 1-vertex loop!

### AG — De Bruijn's Harmonic Brick Theorem (1969)

```lean
/-- An `a × b × c` integer box `[0, a) × [0, b) × [0, c)`. -/
def box (a b c : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range a ×ˢ Finset.range b ×ˢ Finset.range c)

/-- **De Bruijn's Theorem for `1 × 2 × 4` bricks.** For `1 ≤ a, b, c`, an `a × b × c` box can be
packed by axis-aligned `1 × 2 × 4` bricks if and only if some permutation of `(a, b, c)` is
componentwise divisible by `(1, 2, 4)` (i.e. one side is divisible by `4` and another by `2`). -/
theorem pack_124_iff {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    CanPack124 a b c ↔
      (4 ∣ a ∧ (2 ∣ b ∨ 2 ∣ c)) ∨
      (4 ∣ b ∧ (2 ∣ a ∨ 2 ∣ c)) ∨
      (4 ∣ c ∧ (2 ∣ a ∨ 2 ∣ b))
```

*Generalization option:* State for any `k`-dimensional harmonic brick `d₁ ∣ d₂ ∣ ⋯ ∣ d_k` (starting with `3D` `1 × d₁ × d₂` where `d₁ ∣ d₂`). Notice that the `2D` case `1 × d` already gives our existing `BarTiling.lean`!

*Proof sketch (`1 × 2 × 4`, Lua-verified divisibility condition):*
- *Sufficiency:* If `4 ∣ a` and `2 ∣ b` (wlog by axis permutation), tile each `4 × 2 × 1` slice with one brick.
- *Necessity:*
  1. Volume gives `8 ∣ a * b * c`. If no side is divisible by `4`, write each side as `2^e · odd` with `e ≤ 1`; since `8 ∣ a*b*c`, all three sides are `≡ 2 (mod 4)`.
  2. To kill `a, b, c ≡ 2 (mod 4)` (e.g. `6 × 6 × 6`, volume `216`, `8 ∣ 216`), colour `(x, y, z)` by `w(x, y, z) = (−1)^(⌊x/2⌋ + ⌊y/2⌋ + ⌊z/2⌋)` (a `2 × 2 × 2` checkerboard — no complex numbers needed!). Every 4 consecutive integers have `⌊·/2⌋ mod 2` equal to a cyclic shift of `(0, 0, 1, 1)`, so summing `w` along any `1 × 2 × 4` brick's length-4 side gives `0`. Meanwhile, on any box `(4p+2) × (4q+2) × (4r+2)`, each axis sum is `2`, so the box total is `2 · 2 · 2 = 8 ≠ 0`!
  3. The only remaining case with `8 ∣ a*b*c` is that some side (say `a`) is divisible by `4`; then `8 ∣ a*b*c` implies `2 ∣ b*c`, hence `2 ∣ b ∨ 2 ∣ c` automatically. So `8 ∣ abc` plus the `2 × 2 × 2` checkerboard colouring proves the entire necessity of `pack_124_iff`!

*Test plan:* `6 × 6 × 6` fails despite `8 ∣ 216`; `4 × 3 × 3` fails (`8 ∤ 36`); `1 × 2 × 4`, `2 × 2 × 4`, `4 × 2 × 3`, `6 × 4 × 2` all succeed; hostile check that swapping `1 × 2 × 4` for `2 × 2 × 2` makes `6 × 6 × 6` trivially packable.

### AH — English (33-hole) and French (37-hole) Peg Solitaire

```lean
/-- `K₄ × K₄` diagonal parity invariant on a finite set of board squares `S`. -/
def kleinInv (S : Finset (ℕ × ℕ)) : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) :=
  -- normalized modulo `(1, 1, 1)` (i.e. `x 0 + x 1 + x 2` flipped together)
  ...

theorem peg_solitaire_bounds :
    (∀ Q, Reaches english33 (english33.erase (3, 3)) Q → Q.card = 1 →
      Q ⊆ {(3, 3), (0, 3), (6, 3), (3, 0), (3, 6)}) ∧
    (¬ ∃ Q, Reaches french37 (french37.erase (3, 3)) Q ∧ Q.card = 1) ∧
    Reaches english33 (english33.erase (3, 3)) {(3, 3)}
```

*Proof sketch (Lua-verified invariant):* Map each square `(r, c)` to `(e_{(r+c)%3}, e_{(r-c)%3}) ∈ K₄ × K₄`, where `K₄ = (ZMod 2)³ / ⟨(1,1,1)⟩`. Any three consecutive collinear squares hit all three residue classes mod `3` in both `r + c` and `r − c`; since `e₀ + e₁ + e₂ = 0` in `K₄`, every peg jump preserves the XOR sum.
- English 33-hole minus `(3, 3)` evaluates to `(e₀, e₀)`, which matches only the 5 single squares `{(0,3), (3,0), (3,3), (3,6), (6,3)}`.
- French 37-hole minus `(3, 3)` evaluates to `(0, 0)`, which matches **0** single squares — so no single-peg finish exists from the center-empty start.
- Explicit 31-jump sequence reaching `{(3, 3)}` on the English board is verified by `decide +kernel` (note: we did **not** generate/verify the 31-jump list during this research pass; generate and verify it during formalization).

*Test plan:* `english33.card = 33`, `french37.card = 37`; invariant preserved by horizontal and vertical jumps; French impossible from center-empty; English single-peg endpoints restricted to the 5 listed squares; explicit 31-jump English center→center witness; hostile check that dropping the removed middle peg breaks the invariant.

---

## Content-search record (27 December 2026)

### Exact `rg` patterns run (with `--glob '!WantedExt/**'`)
- `lights.?out|sutner|all.?ones|sigma.?plus|toggle.*graph|quiet.?pattern` (and narrowed without `all.?ones`)
- `de.?bruijn.*brick|harmonic.?brick|brick.*pack|box.*brick|cuboid.*til|1.*2.*4.*brick`
- `peg.?solitaire|solitaire.*peg|pagoda|english.*board.*33|french.*board.*37|klein.*solitaire`
- `gomory|mutilated.*chess|doubly.?deficient|opposite.?colou?r.*domino|domino.*two.*square`
- Plus broader candidate sweep: `friendship.*theorem|politician.*graph|windmill.*graph`, `happy.?ending|esther.?klein|convex.*pentagon`, `pizza.?theorem|pizza.*slice`, `wythoff|beatty|rayleigh.*seq`, `hex.?game|hex.?board|hex.?theorem|hex.?winner|hex.?path|gale.*hex`, `bulgarian.?solitaire|brandt.*solitaire`, `art.?gallery|chvatal.*guard|fisk.*color`, `chip.?firing|sandpile|abelian.*sandpile`, `pick.?s?.?theorem|lattice.*polygon.*area`, `hadwiger.?nelson|unit.?distance.*chrom`, `100.?prisoner|loop.?strategy|prisoner.*box`.

### Candidates ruled out by this search (skipped)
- **Hex Theorem (no draws / Brouwer / winning strategy):** `dcolazin/hex-theorem-lean` (GitHub, Lean 4).
- **Pizza Theorem:** `atlas-lean/library/MathlibExt/Geometry/Euclidean/PizzaTheorem.lean` and `GameTheory/EvenPizza.lean`.
- **Pick's Theorem:** `formal-papers/PaperLib/Geometry/Polygon/{Pick,SimplePick}.lean` and `atlas-lean/library/tests/MathlibExtTest/Geometry/Convex/PickTheorem.lean`.
- **Abelian Sandpile:** `atlas-lean/library/tests/MathlibExtTest/Dynamics/{AbelianSandpile,SandpileTermination}.lean`.
- **Friendship Theorem:** `formal-papers/PaperLib/Combinatorics/Ramsey/FriendshipGraph.lean`.
- **Wythoff / Beatty sequences:** Mathlib `NumberTheory/Rayleigh.lean`, `atlas-lean` `WythoffTerminal*.lean`, `formal-papers` `Combinatorics/Words/FibonacciBeatty.lean`.
- **Hadwiger–Nelson (`χ ≥ 4` Moser spindle):** `formal-papers/PaperLib/Combinatorics/SmallUnitDistance/MoserSpindle.lean`.
- **Art Gallery (polygon triangulation):** `atlas-lean/library/MathlibExt/Geometry/PolygonTriangulation.lean`.
- **Bulgarian Solitaire:** formalized in Lean 4 (`1337isnot1337/solved-conjectures`, GitHub).
- **Domino `2 × n` Fibonacci count & colour-balance obstruction:** `math3-lean/Math3/D2/Ch06TransferMatrices.lean` (`domino_2n_book`), `math3-lean/Math3/D11/Ch08ColouringTiling.lean` (`tile_balance`), and Isabelle AFP `FunWithTilings`.

### Honest search limits
- **Not searched at source:** Palomar registry (HTTP/unavailable in sandbox; web snippet mentions square Lights Out nullity mod 4), full Isabelle AFP tarball (searched via `isa-afp.org` web queries only), Rocq, HOL Light, Metamath, Mizar, and unindexed private GitHub repos.
- Run the wider source check before any released site page says "none found".
