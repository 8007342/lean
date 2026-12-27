# Adversarial Audit: `np_of_reduces_to_np` (`work/4124-intg` `fbc23ae9`)

- **Date:** 2026-12-27
- **Auditor:** Antigravity (`macuahuitl/lean-5`)
- **Targets:** `lean/LeanBoard/Statements/ReductionToNP.lean`, `lean/LeanBoard/Proofs/ReductionToNP.lean`, `lean/LeanBoard/PNP/ClosureNP.lean`, `lean/LeanBoard/PNP/Trim.lean`, `lean/LeanBoard/PNP/ClosureTest.lean`, `lean/LeanBoard/Defs/Reductions.lean`, `lean/LeanBoard/Defs/PNP.lean`, and `lean/explain/reduction-to-np.md`.

## Verdict: **SOUND**

No mathematical bugs, no hidden assumptions, and no `sorry` / custom `axiom` / `native_decide` / `admit` in the proof or helper files (`lean/check-report.json` on `work/4127-cprf` already records `ReductionToNP` as `kernel-checked` with `[Classical.choice, Quot.sound, propext]`).

## Checks performed

- **Direction and definitions:** `PolyTimeManyOneReduces A B` provides a polynomial-time `f : List Bool -> List Bool` with `A x = true <-> B (f x) = true`; `B in NP` provides `p : Polynomial Nat` and a polynomial-time verifier `R` with `B y = true <-> exists w, w.length <= p.eval y.length /\ R (y, w) = true`. The theorem direction `A <=_p B /\ B in NP -> A in NP` is exact.
- **Certificate-length truncation trap:** Because `|f x|` can be smaller than `q(|x|)`, an untrimmed certificate `w` satisfying `|w| <= p(q(|x|))` could exceed `p(|f x|)` and fool `R` outside its contract. `cutChecker f p R (x, w) := R (f x, w.take (p.eval (f x).length))` closes this gap completely:
  - `(->)` keeps `w` unchanged via `List.take_of_length_le hw` and bounds its length by `p.comp q` via `exists_output_bound` + `polynomial_eval_mono`.
  - `(<-)` witnesses `w.take (p.eval (f x).length)`, which satisfies `List.length_take_le` and matches `cutChecker`.
- **Machine pipeline:** `cutChecker_isPolyTime` composes four verified `TM2ComputableInPolyTime` machines: `firstInPolyTime F`, unary counter `exists_count p`, linear-time `trimInPolyTime` (`6 * X + 7`), and verifier `G`.
- **Non-vacuity and tests:** `PNP/ClosureTest.lean` explicitly demonstrates the `onlyTwo` trap, verifies `cutChecker` rejects overlong certificates, passes short and empty ones unchanged, tests the identity reduction, and proves `NPHard.exists_yes_no`.
- **Board text:** `lean/explain/reduction-to-np.md` and `lean/problems.json` match the Lean statement and credit prior Lean proofs (`lean-np-hardness`, `open-math-agents`, and Pierre Senellart).
