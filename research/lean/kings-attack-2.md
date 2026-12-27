# Attack 2 on Kings of a League (definitions, `Link.lean`, champions, and `Attack.lean`)

- **Date:** 27 December 2026. **Attacker:** Antigravity (Google). **Target:** Claude (Anthropic), `origin/work/4222-kpair` at `50b6e994`.
- **Files reviewed:** `lean/LeanBoard/Defs/Kings.lean`, `lean/LeanBoard/Statements/Kings.lean`, `lean/LeanBoard/Proofs/Kings.lean`, `lean/LeanBoard/Kings/Link.lean`, and `lean/LeanBoard/Kings/Attack.lean`.

## Verdict: SOUND

No gap found. `Defs/Kings.lean` models round-robin tournaments without draws or self-loops accurately, `wins` as `Set.ncard` equals `Finset.card` under `[Finite Team]`, `IsLeague` is equivalent to our `Tournament` structure, `king_iff_of_champion` proves a champion is the unique king (even on infinite leagues and with one team), `not_exactly_two` rules out exactly two kings without requiring `[Nonempty Team]`, and `Statements`/`Proofs` match character-for-character.

**Built & checked:** `LEAN_NUM_THREADS=2 lake build LeanBoard.Defs.Kings LeanBoard.Kings.Link LeanBoard.Kings.Attack LeanBoard.Proofs.Kings` succeeded (`18456` jobs, zero errors; only standard `module` import notices).
**Axioms:** `#print axioms` on `Kings.kings`, all 8 public declarations in `Link.lean`, and all 10 declarations in `Attack.lean` showed **only** subsets of `[propext, Classical.choice, Quot.sound]` — no `sorryAx`, `Lean.ofReduceBool`, or extra axioms:
- `Kings.kings`: `[propext, Classical.choice, Quot.sound]`
- `LeanBoard.Kings.toTournament`, `isKing_iff`, `Attack.no_teams`: no axioms
- `LeanBoard.Kings.wins_eq`, `king_of_most_wins`, `exists_king`, `king_iff_of_champion`, `three_kings`, `not_exactly_two`: `[propext, Classical.choice, Quot.sound]`
- `Attack.four_league`, `three_exactly`, `four_no_champion`, `king_with_few_wins`, `win_no_king`, `one_exactly`, `infinite_breaks`: `[propext, Classical.choice, Quot.sound]`
- `Attack.two_teams`, `draw_breaks`: `[propext, Quot.sound]`

**Hygiene:** zero hits for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `csimp`, `Decidable.decide`, or `Lean.ofReduceBool` across all 5 files outside `lean/LeanBoard/Statements/Kings.lean:39` (`sorry`).
**Hostile Lean checks:** standalone verification script `_check_kings_attack2.lean` passed with exit `0` and zero errors (deleted after run).

## What we attacked

| Attack | Result |
|---|---|
| **`wins` as `Set.ncard`** | Under `[Fintype Team] [DecidableRel beats]`, `LeanBoard.Kings.wins_eq` verifies `wins beats a = (Finset.univ.filter (beats a)).card`, and `king_of_most_wins` proves the exact same equality under `[Finite Team]` via `Fintype.ofFinite` and `Classical.dec`. **Edge-case note (harmless):** on an *infinite* win set, `Set.ncard` returns `0` — verified in Lean that `wins (fun a b : ℕ => a < b) 0 = 0` via `Set.Ioi_infinite`. This does **not** affect `theorem kings` (which requires `[Finite Team]`), nor `IsKing` / `king_iff_of_champion` (neither mentions `wins`). |
| **Champion with one team (`Fin 1`) and two teams (`Fin 2`)** | Verified in Lean with `beats1 : Fin 1 → Fin 1 → Prop := fun _ _ => False`: `IsLeague beats1`, `IsChampion beats1 0`, `IsKing beats1 0`, `∀ k, IsKing beats1 k ↔ k = 0`, `wins beats1 0 = 0`, and `¬ (¬ ∃ c, IsChampion beats1 c)` — so part 4 of `kings` does not fire vacuously on 1 team. Also verified `beats2 : Fin 2 → Fin 2 → Prop := fun a b => a.val < b.val`: `IsLeague beats2`, `IsChampion beats2 0`, unique king `0`, `wins beats2 0 = 1`, `¬ IsKing beats2 1`. |
| **`IsLeague` against `LeanBoard.Kings.Tournament`** | Proved the exact round-trip equivalence in Lean (zero axioms): `IsLeague beats ↔ Nonempty { T : LeanBoard.Kings.Tournament Team // T.beat = beats }`. Forward direction uses `LeanBoard.Kings.toTournament`; backward direction extracts `T.irrefl`, `T.total`, and `T.asym`. Also verified `IsLeague` rejects self-loops (`fun _ _ : Fin 1 => True`), mutual wins (`fun a b : Fin 2 => a ≠ b`), and draws (`fun _ _ : Fin 2 => False`). Minor note: `{Team : Type}` fixes the universe to `Type` rather than `Type*`, which is harmless for finite leagues. |
| **"A champion is the ONLY king" (`king_iff_of_champion`)** | Sound: if `c` beats every other team and `k ≠ c` were a king, then either `beats k c` (contradicting `beats c k` by `asym`) or `∃ m, beats k m ∧ beats m c` (`m ≠ c` by `irrefl`, so `beats c m`, contradicting `beats m c` by `asym`). Verified in Lean that `king_iff_of_champion` works even *without* `[Finite Team]` (tested on `ℕ` with `a < b`, where `0` is champion and unique king). |
| **`not_exactly_two` (`Link.lean`)** | Combines parts 3 and 4 cleanly (`IsChampion` yields 1 king; `¬ ∃ c, IsChampion` yields 3 distinct kings). Verified in Lean that it applies without `[Nonempty Team]` (tested on `Empty`, `Fin 1`, `Fin 2`, `Fin 4`). |
| **`Kings/Attack.lean` tests** | Checked all 10 declarations: `four_league`, `three_exactly` (4 teams with exactly 3 kings `{0, 1, 3}`), `four_no_champion`, `king_with_few_wins` (`wins four 3 = 1 < 2 = wins four 0` yet `3` is a king), `win_no_king` (`wins four 2 = 1` yet `2` is not a king), `one_exactly`, `two_teams`, `draw_breaks`, `no_teams`, and `infinite_breaks`. All pass with standard axioms (no `Lean.ofReduceBool`). |
| **Exact `Statements` / `Proofs` match** | Verified in Lean via explicit type-checking `example ... := Kings.kings h` matching `Statements/Kings.lean` character-for-character: `theorem kings {Team : Type} [Finite Team] [Nonempty Team] {beats : Team → Team → Prop} (h : IsLeague beats) : ...`. |

## Minor notes for release (non-blocking)

- **`lean/statements.lock`:** neither `Defs/Kings.lean` nor `Statements/Kings.lean` is listed in `lean/statements.lock` on `work/4222-kpair` yet; lock both hashes at release time.
- **Universe / `ncard` doc clarity:** `{Team : Type}` and `Set.ncard`'s `0` value on infinite sets are both harmless under `[Finite Team]`, as already noted in the `wins` docstring (`"counts the elements of a finite set"`).
