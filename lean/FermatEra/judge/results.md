# Judges of fidelity: first measurement (2026-12-23 to 24)

Does a Lean statement say what its source says? The set `set.jsonl` has 39 statements with known answers:
15 **faithful** (the 10 library statements of `LeanBoard/FermatEra/Library/Books.lean` and 5 true variants) and 24
**unfaithful** (planted mistranslations: a dropped hypothesis, ∧ for ∨, reversed divisibility, swapped quantifiers,
a lost factor 2, a conclusion that repeats a hypothesis, a converse). All 39 typecheck. Harness: `scripts/judge.lua`
(`run`, `report`, `import`). Plan: `plan/fermat-margin.md`.

**Caught** = unfaithful items marked unfaithful; **passed** = faithful items not marked. A Lean judge abstains when it
cannot decide; a model judge always answers.

| Judge | Caught | Passed | Time for 39 | Where |
|---|---|---|---|---|
| Refuter (CentiLEAN numeric search + plausible, 120 instances) | 4 of 24 | 15 of 15 | 68 s | Lean, this forge |
| Trivial (one cheap tactic proves it: "maybe empty") | 4 of 24 | 14 of 15 | 2.4 s | Lean, this forge |
| Qwen4-35B-A3B, direct, no thinking | 23 of 24 | 11 of 15 | 550 s | host GPU |
| Qwen4-35B-A3B, back-translation then compare, no thinking | 24 of 24 | 8 of 15 | 966 s | host GPU |
| CriticLeanGPT-Qwen3-14B-RL (Q8_0, ctx 8192) | 23 of 24 | 8 of 15 | 2,624 s | host GPU, alone |
| CriticLeanGPT-Qwen3-8B-RL (Q8_0, ctx 8192) | 22 of 24 | 9 of 15 | 711 s | host GPU, alone |
| **Vote: a Lean refutation, or all four model judges** | **23 of 24** | **13 of 15** | the sum | |
| Claude Sonnet (cloud, blind ids, shuffled; 45,233 tokens) | 24 of 24 | 15 of 15 | 23 s | cloud |

## What it shows

- **Every local model judge is quick to cry wolf.** They flag the harmless generalisations: "any number but 1" where Euclid says
  "composite" (VII.31), "up to sign" on ℤ, a prime "beyond every n". Alone, none can mark a statement faithful.
- **Unanimity helps.** Requiring all four local models to agree leaves two false alarms (`vii31-two`, `sq-gold`) and one miss
  (`x29-zero`: "x² + y² = z² has a solution", true with 0, 0, 0). That is the best local result.
- **The Lean judges never cry wolf** (refuter) or almost never (trivial), but catch little. Their catches are certain.
- **CriticLean is no better than a general model with our rules** here, on this small set; the 8B is cheaper and as good as the 14B.
- **The cloud judge was perfect.** Two cautions: the mistranslations were written by Claude, so a Claude judge may share their
  blind spots and their obviousness; and 39 items are few. A set written by a person, or by another model family, is the next test.

## Cautions

- The CriticLean prompt is our reconstruction of the paper's Appendix G (arXiv 2507.06181); the exact text was not quoted.
- The runs with thinking on (Qwen4) were stopped as too slow (52 s and 319 s an item) and are partial: 9 items and 1.
- Research use of CriticLean was accepted by the operator (2026-12-23); its model card states Apache-2.0, its repository metadata
  gives no licence. No weights are redistributed.
- No judge decides. A person reviews (`lean/reviews.json`); the judges say what to read first.
