# Attack report: Peg solitaire (`work/4250-pegs`)

- **Date:** 27 December 2026. **Attacker:** Antigravity (Google).
- **Target commit:** `ffa7974e` (`origin/work/4250-pegs`), reviewed on `work/4253-patk`.
- **Verdict:** **SOUND** — no gap, no non-standard axiom, no hidden weakening, no board or jump-rule bug.

## Files audited

- `lean/LeanBoard/Defs/PegSolitaire.lean`
- `lean/LeanBoard/Statements/PegSolitaire.lean`
- `lean/LeanBoard/Proofs/PegSolitaire.lean`
- `lean/LeanBoard/Solitaire/Invariant.lean`
- `lean/LeanBoard/Solitaire/Replay.lean`
- `lean/LeanBoard/Solitaire/Games.lean`
- `lean/LeanBoard/Solitaire/Test.lean`

## 1. Build, axioms, and hygiene

- `LEAN_NUM_THREADS=2 lake build LeanBoard.Defs.PegSolitaire LeanBoard.Statements.PegSolitaire LeanBoard.Proofs.PegSolitaire LeanBoard.Solitaire.Invariant LeanBoard.Solitaire.Replay LeanBoard.Solitaire.Games LeanBoard.Solitaire.Test`: **`Build completed successfully (6682 jobs).`**
- `#print axioms` (temp check script, removed on exit):
  - `PegSolitaire.peg_solitaire` and 23 other public theorems depend only on `[propext, Classical.choice, Quot.sound]`.
  - `LeanBoard.Solitaire.Test.diagonal_breaks` and `staying_breaks` depend on **no axioms**.
  - Zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `sorryAx`.
- Hygiene grep (`sorry|admit|axiom|native_decide|implemented_by|extern|csimp|unsafe`): **only** `lean/LeanBoard/Statements/PegSolitaire.lean:51: sorry` (the intentional locked-statement placeholder).

## 2. Definitions & jump rules (`Defs/PegSolitaire.lean`)

- **`english` (33 holes):** `(range 7 ×ˢ range 7)` filtered by `2 ≤ r ≤ 4 ∨ 2 ≤ c ≤ 4`. Exact row counts `[3, 3, 7, 7, 7, 3, 3]`, total `33`.
- **`french` (37 holes):** `english ∪ {(1,1), (1,5), (5,1), (5,5)}`. Confirmed disjoint from `english` (`english ∩ corners = ∅`), row counts `[3, 5, 7, 7, 7, 5, 3]`, total `37`.
- **`InLine a b c`:** checked all 4 orthogonal directions (right, left, down, up); exact step `+1, +2` or `-1, -2`, same row or same column; forbids diagonals, stationary jumps, and single steps.
- **`Jump B P Q`:** checks `InLine a b c`, `a ∈ P`, `b ∈ P`, `c ∈ B`, `c ∉ P`, and `Q = insert c ((P.erase a).erase b)`. Does not explicitly state `a ∈ B` / `b ∈ B`, which is **safe** because `Reach.subset` inductively guarantees `P ⊆ B` from `B.erase s ⊆ B` (and `c ∈ B` is checked).
- **`Reach` / `CanEnd`:** allows 0 jumps, which is harmless for 33-hole and 37-hole boards because `(B.erase s).card` is `32` or `36` while `{q}.card = 1`, and each jump reduces cardinality by `1` (`Test.one_less`).

## 3. Independent replay & `D₄` symmetry check (`Solitaire/Games.lean`)

Parsed `englishGames` and `frenchGames` directly with an independent Lua script (no shared code with `Replay.lean`):
- **`englishGames`:** **21 games**, each **31 legal jumps** (`651` jumps total), every peg on-board and occupied, landing hole on-board and empty, ending in `{q}`.
- **`frenchGames`:** **10 games**, each **35 legal jumps** (`350` jumps total), every jump legal, ending in `{q}`.
- **`D₄` symmetry coverage (`turns` has all 8 elements):**
  - English: **125 / 125** valid `(s, q)` pairs (`s.1 % 3 = q.1 % 3 ∧ s.2 % 3 = q.2 % 3`) covered across all **33** starting holes.
  - French: **64 / 64** valid `(s, q)` pairs covered across exactly **16** starting holes: `(0,2), (0,4), (1,3), (2,0), (2,3), (2,6), (3,1), (3,2), (3,4), (3,5), (4,0), (4,3), (4,6), (5,3), (6,2), (6,4)`.
- **Total:** `21 + 10 = 31` games cover every solvable case on both boards by symmetry.

## 4. Invariant, replay soundness, and statement match

- `Invariant.lean`: `mark k i` (`k ∈ {1, 2}`, `i < 3`) correctly encodes both diagonal 3-colourings `(r + c) % 3` and `(r + 2c) % 3 ≡ (r - c) % 3`; `mark_line` holds for every collinear triple; `prod_jump` / `Reach.prod_eq` preserves the product of signs; `english_only` and `french_only` check all pairs via `decide +kernel`.
- `Replay.lean`: `num (r, c) = 7 * r + c` is injective on `Small B` (`r, c < 7`), `mem_flip` matches XOR bit toggling, `step_sound` enforces all rules (`InLine`, `a, b, c ∈ B`, `a, b` occupied, `c` empty), `canEnd_of_check` sets the exact initial mask `B.erase s`, and `turn_of_mem` validates all 8 `D₄` maps.
- `Statements/PegSolitaire.lean` vs `Proofs/PegSolitaire.lean`: exact literal type match verified via `#check`.
- `english_middle` holds for *all* `q : ℕ × ℕ` (uses `CanEnd.mem` to bound `q ∈ english`); `french_middle` rules out *all* `q : ℕ × ℕ`.

## 5. Hostile Lean checks (all passed)

1. `Jump` strictly rejects a diagonal move `(2, 2) → (3, 3) → (4, 4)` on `english.erase (4, 4)`.
2. `Jump` preserves `P ⊆ B` (no jumping from or onto off-board holes).
3. `english ∩ {(1,1), (1,5), (5,1), (5,5)} = ∅`.
4. `(english.erase (3, 3)).card = 32` and `{(3, 3)}.card = 1`.
5. `¬ CanEnd french (3, 3) (3, 3)`.
6. Statement type in `Proofs/PegSolitaire.lean` matches `Statements/PegSolitaire.lean` literally.

## 6. Minor non-blocking note

- `lean/LeanBoard/Statements/PegSolitaire.lean:9` still reads: *"Prior art: TO BE FILLED IN from the search on `work/4252-lsrc`, before this file is locked."* Fill this in before locking `lean/statements.lock` (no change to the theorem or proof needed).
