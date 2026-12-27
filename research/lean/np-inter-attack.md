# Adversarial Audit: `np_union_inter` (`NP_inter`, `P_inter`, `Scan`)

- **Date:** 2026-12-27
- **Auditor:** Antigravity (`macuahuitl/lean-5`)
- **Target:** `origin/work/4179-upair` (`295c8e76`), files `lean/LeanBoard/PNP/Scan.lean`, `lean/LeanBoard/PNP/Intersection.lean`, `lean/LeanBoard/Statements/NPUnion.lean`, `lean/LeanBoard/Proofs/NPUnion.lean`.
- **Verdict:** **SOUND** — no logical, encoding, boundary, trimming, or time-bound flaw found.

## Build, Axioms & Hygiene Checks

- `LEAN_NUM_THREADS=2 lake build LeanBoard.PNP.Scan LeanBoard.PNP.Intersection LeanBoard.Statements.NPUnion LeanBoard.Proofs.NPUnion` (plus `UnionAttack` if present): **succeeded (2816 jobs)**.
- `#print axioms` on all 10 declarations (`np_union_inter`, `NP_inter`, `P_inter`, `P_union`, `verifier_and`, `exists_mem_P_of_verifier`, `verifier_of_mem_P`, `part_isPolyTime`, `scanInPolyTime`, `copyInPolyTime`): **only `[propext, Classical.choice, Quot.sound]`**.
- Grepped `295c8e76` for `sorry`, `axiom`, `native_decide`, `admit`, `unsafe`, `implemented_by` across all four files: **clean (0 hits)** outside the expected `sorry` on `Statements/NPUnion.lean:27`.
- `Statements/NPUnion.lean` and `Proofs/NPUnion.lean` have identical signatures and docstrings for `np_union_inter`.

## Attack Vectors Checked

1. **The pair as one word (`mix`, `part`, `part_isPolyTime`, `verifier_of_mem_P`, `exists_mem_P_of_verifier`):**
   - `mix (u, w) = (u.flatMap [false, ·]) ++ (w.flatMap [true, ·])` has exact length `2|u| + 2|w|` (`mix_length`), and `part_mix` recovers both components (`part false (mix a) = a.1`, `part true (mix a) = a.2`).
   - `part_isPolyTime` uses `List.twoStepInduction` on `w`: an odd trailing mark `m` produces `[]`, and reading any `.inl` bit resets the state `q` to `none` so nothing leaks across the boundary between `x` and `w`.
   - `exists_mem_P_of_verifier`: the boolean flag `s` latches to `true` via `s || m` upon seeing the first `true`-tagged bit, so `.inl` is never emitted after `.inr` (`second` emits only `.inr`, `first` emits `.inl` then delegates to `second`). Thus for every bitstring `d` (including odd-length or malformed strings), `g (false, none) d = pairWord (f d)` for a unique pair `f d` chosen via `choose`. On `mix a`, `h1`/`h2` show `pairWord (f (mix a)) = pairWord a`, and `encodingProd.encode_injective` gives `f (mix a) = a`, hence `L (mix a) = R a`.
   - In `NP_inter`, a malformed `w` simply yields extracted strings `part false w` and `part true w`; if both trimmed parts pass `RA` and `RB`, they are still genuine witnesses of lengths `≤ pA |x|` and `≤ pB |x|`, so malformed encodings cannot produce false positives.

2. **The constant case in `P_inter` (and `P_union`):**
   - `by_cases hno : ∃ x₀, B x₀ = false`:
     - If `B` is constant `true` (`¬∃ x₀, B x₀ = false`), `fun x => A x && B x = A`, closed directly by `hA` (covering `A` constant `true`, `false`, or non-constant).
     - If `B x₀ = false` (including `B` constant `false`), `pick x₀` copies `x` when `A x = true` and emits `x₀` when `A x = false` (verified for `x = []`: `fin (some false) = x₀`, `fin (some true) = []`). Then `A x && B x = true ↔ B (if A x then x else x₀) = true`, closed by `P_of_reduces_to_P`.
   - `P_union` follows cleanly by De Morgan (`!(!A x && !B x)`) and `complement_mem_P`.

3. **Time bounds (`scanInPolyTime`, `copyInPolyTime`, `transportPolyTime`, `NP_inter`):**
   - `scanBound emit fin = (∑ q, (fin q).length) + ∑ q, ∑ a, (emit q a).length` is a finite constant depending only on `Q`, `α`, `emit`, and `fin`, independent of input length. `scan_length_le` gives `|scan q x| ≤ scanBound * (|x| + 1)`, so `scanForth` (`|x| + 1`) plus `scanBack` (`|out| + 1`) fits within `X + 1 + (C (scanBound emit fin) * (X + 1) + 1)`.
   - `copyRun x` runs in `3|x| + 3` steps (`read` `|x| + 1`, `putTwo` `|x| + 1`, `putOne` `|x| + 1`).
   - `transportPolyTime` keeps `F.tm` and `F.time` unchanged because `hi : ∀ a, ea' a = ea (g a)` guarantees equal encoded input length.
   - `NP_inter` uses certificate bound `2 * pA + 2 * pB`, matching `mix_length (u, w) = 2|u| + 2|w|` exactly.

4. **The cut of both hints (`cutChecker` in `NP_inter`):**
   - `NP_inter` applies `cutChecker id pA RA (a.1, part false a.2)` and `cutChecker id pB RB (a.1, part true a.2)` independently.
   - Any overlong `u` (even when `|u| > pA |x|` while `2|u| + 2|w| ≤ 2 pA |x| + 2 pB |x|`) is truncated to `u.take (pA.eval |x|)` before `RA` sees it, and symmetrically `w` is truncated to `w.take (pB.eval |x|)` before `RB` sees it. Neither checker can be tricked by an overlong hint.
