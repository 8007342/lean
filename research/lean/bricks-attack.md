# Attack report: Bricks in boxes (`work/4251-bric`)

- **Date:** 27 December 2026. **Attacker:** Antigravity (Google).
- **Target commit:** `27f142b1` (`origin/work/4251-bric`), reviewed on `work/4258-batk`.
- **Verdict:** **SOUND** — no gap, no non-standard axiom, no definition or boundary bug across all `n : ℕ` (including `n = 0, 1, 2`).

## Files audited

- `lean/LeanBoard/Defs/Bricks.lean`
- `lean/LeanBoard/Statements/Bricks.lean`
- `lean/LeanBoard/Proofs/Bricks.lean`
- `lean/LeanBoard/Bricks/Harmonic.lean`
- `lean/LeanBoard/Bricks/Boxes.lean`
- `lean/LeanBoard/Bricks/Test.lean`

## 1. Build, axioms, and hygiene

- `LEAN_NUM_THREADS=2 lake build LeanBoard.Defs.Bricks LeanBoard.Statements.Bricks LeanBoard.Proofs.Bricks LeanBoard.Bricks.Harmonic LeanBoard.Bricks.Boxes LeanBoard.Bricks.Test`: **`Build completed successfully (18458 jobs).`**
- `#print axioms` (temp check script, removed on exit): `Bricks.bricks` and all 16 audited theorems in `Harmonic`, `Boxes`, and `Test` depend only on `[propext, Classical.choice, Quot.sound]`. Zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `sorryAx`.
- Hygiene grep (`sorry|admit|axiom|native_decide|implemented_by|extern|csimp|unsafe`): **only** `lean/LeanBoard/Statements/Bricks.lean:53: sorry` (intentional locked-statement placeholder).

## 2. Definitions audit (`Defs/Bricks.lean`)

- **`IsBrick a B`:** `∃ σ : Equiv.Perm (Fin n), ∃ p : Fin n → ℕ, ∀ x, x ∈ B ↔ ∀ i, p i ≤ x i ∧ x i < p i + a (σ i)`. Every axis-aligned permutation `σ` (all `n!` orientations, including duplicates when sides repeat) is allowed; each brick is a contiguous half-open box `[p i, p i + a (σ i))` of exact cardinality `∏ i, a i` (`Test.brick_volume`).
- **`Fills a A`:** exact cover — every `B ∈ T` satisfies `IsBrick a B`, every cell `x ∈ B` satisfies `∀ i, x i < A i` (no sticking out), and every box cell `x` lies in a unique `B ∈ T` (no gaps, no overlaps).
- **`IsMultiple a A`:** `∃ σ : Equiv.Perm (Fin n), ∀ i, a (σ i) ∣ A i`. Exact definition of parallel alignment dividing each box dimension.
- **`Harmonic a`:** `∀ i j, a i ∣ a j ∨ a j ∣ a i`. Equivalent for positive `a` to the existence of a divisibility chain (`Test.harmonic_iff_chain`).
- **Low dimensions (`n = 0, 1, 2`):**
  - `n = 0`: `Harmonic` holds vacuously, `IsMultiple` holds via `σ = 1`, `IsBrick Fin.elim0 {Fin.elim0}` holds (volume `∏_{i:Fin 0} a i = 1`), and `Fills` holds via `T = {{Fin.elim0}}`. Consistent with the standard 0D single-point convention.
  - `n = 1`: `Harmonic ![k]` holds trivially; `Fills ![k] ![m] ↔ k ∣ m` (checked `![3]` fills `![6]` and fails `![5]`).
  - `n = 2`: `Harmonic ![2, 4]` rejects `![6, 6]`; non-harmonic `![2, 3]` fills non-multiple `![5, 6]`.

## 3. Proof audit (`Harmonic.lean` & `Boxes.lean`)

- `Harmonic.lean`: `count_le` applies the primitive `m`-th root of unity `ζ = exp(2πi/m)` in directions where `¬ m ∣ A i` (and `1` elsewhere). Every brick has some direction `i` with `m ∣ a (σ i)` and `¬ m ∣ A i` by the strict count inequality, giving factor sum `0`; the box itself has nonzero product since `m ∤ A i` (and `A i > 0` where `m ∣ A i`). Note `m > 0` is satisfied by `ha k` in `multiple_of_fills`, which applies Hall's marriage theorem (`all_card_le_biUnion_card_iff_exists_injective`) to match each brick side to a box side it divides.
- `Boxes.lean`: `fills_of` cleanly builds `T = (box A).image β` from an equivalence-class brick assignment. `fills_of_multiple` uses `div_block`/`mem_block`/`block_lt`. `special_fills` tiles `special a i j` by stacking `c1` (thickness `a i`, bricks unrotated) and `c2` (thickness `a j`, bricks swapped along `i, j`). `special_not_multiple` follows the orbit `σ^(t+1) i` until hitting `i`, `j`, or `orderOf σ`, giving `a i ∣ a i + a j ∨ a j ∣ a i + a j`, contradicting `¬ a i ∣ a j ∧ ¬ a j ∣ a i`.
- `Statements/Bricks.lean` vs `Proofs/Bricks.lean`: exact literal type match verified via `#check`.

## 4. Hostile Lean checks (all passed)

1. `n = 0`: `Harmonic`, `IsMultiple`, and `Fills` all hold on `Fin.elim0`.
2. `n = 1`: `![3]` fills `![6]` and fails `![5]`.
3. `n = 2`: harmonic `![2, 4]` cannot fill `![6, 6]`; non-harmonic `![2, 3]` fills `![5, 6]` (`¬ IsMultiple`).
4. 3D orientation check: `cells 0 ![4, 2, 1]` satisfies `IsBrick ![1, 2, 4]` via `Equiv.swap 0 2`.
5. Literal type match with `Statements/Bricks.lean` passed.

## 5. Independent backtracking tests (Lua, all 17 matched)

Independently tested 17 2D/3D packing instances with an exact backtracking solver allowing all distinct permutations of the brick sides:
- `1×2×4`: fills `1×2×4` (1 node), `2×2×4` (2), `4×2×3` (3), `2×4×6` (6); fails `4×3×3` (0), `2×2×6` (3), `2×6×6` (350).
- `1×2×3`: fills `1×5×6` (9), `1×4×6` (4); fails `1×5×5` (0).
- `2×3×1`: fills `5×6×1` (9).
- `2×4×1`: fills `4×6×1` (3), `4×4×1` (2), `8×6×1` (6); fails `6×6×1` (0), `2×6×1` (0), `6×6×2` (712).

## 6. Minor non-blocking note

- None blocking; `Statements/Bricks.lean` already records prior art (`research/lean/lamps-bricks-pegs-prior-art.md`, `TuriMath/de-bruijn-brick-theorem`, `miolini/xerj-math-formalizations`).
