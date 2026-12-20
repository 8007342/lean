# Recommended experts and cheatsheets for Lean

Written after using both systems as a Lean user on 2026-12-20. Measurements are in
`FORGE_DIAGNOSTICS.md`; model and tool facts are in
`research/lean/local-models-and-retrieval.md`. The runtime design is in
`openspec/changes/lean-local-experts-runtime/`.

## Fix first

1. **The `experts_retrieve` endpoint.** Nothing below can be delivered through it until it
   resolves its endpoint the way `spec_answer` does.
2. **The Lean MCP start.** The best Lean "expert" is Lean itself, and the first session in a
   new forge does not get it.
3. **`bwrap` in the Lean image.** `lake check` and `lake comparator` need it.

## What works today

- `spec_answer` found the right requirement for "when may the board mark a problem as proved?"
  and refused a Mathlib question instead of guessing.
- `build/lean4.md` is accurate. Its advice on `.lake`, `sorry`, axioms and the MCP tools all
  matched what I saw.
- Nothing covers Mathlib's contents, tactics, error messages or statement writing.

## Experts

In order of value.

### 1. Mathlib lemma search

- **Answers:** "which lemma says that more items than boxes forces a collision?"
- **Why:** finding the name is the most common Lean question. `lean_local_search` needs part of
  the name; this starts from the meaning.
- **Sources:** declarations and docstrings from the project's own Mathlib revision, cited by
  name, file and line. The Apache-2.0 LeanSearch v2 descriptions could help the search, but they
  describe Mathlib v4.28.
- **Rule:** run `#check` on every name before returning it. Drop names that no longer exist.

### 2. Proof state and error reader

- **Answers:** "what does this error mean, and what should I try?"
- **Why:** most time goes into failed elaboration, type mismatches and coercions.
- **Sources:** the live goal and diagnostics from `lean-lsp-mcp`, plus the error cheatsheet below.
- **Rule:** `lean_multi_attempt` tests each suggestion first. Return only what made progress.

### 3. Statement checker

- **Answers:** "does this Lean statement say what the LaTeX says?"
- **Why:** Lean cannot tell. The research found published Millennium statements that were
  trivially true.
- **Sources:** the informal text, its source URL, and the matching `formal-conjectures` file.
- **Rule:** it raises doubts and never approves. The best local critic reports about 85% accuracy,
  so a person signs off.

### 4. Toolchain and Lake helper

- **Answers:** "why is it compiling Mathlib?", "why is the cache refused?"
- **Why:** these cost a whole session when they go wrong, and the answers rarely change.
- **Sources:** `build/lean4.md`, the Lake help text and the Mathlib cache README.
- **Form:** ordinary cheatsheet retrieval. It needs no new model.

## Cheatsheets

| Cheatsheet | What it would answer | Sources to cite |
|---|---|---|
| `lean/tactic-choice.md` | Which tactic fits this goal: `simp`, `grind`, `omega`, `linarith`, `nlinarith`, `positivity`, `norm_num`, `fun_prop`, `aesop` | Docstrings in Lean and Mathlib at the pinned version |
| `lean/mathlib-search.md` | Naming rules, `exact?`, `apply?`, `grind +suggestions`, local Loogle, `lean_local_search` | Mathlib naming guide, Lean tactic sources, lean-lsp-mcp docs |
| `lean/errors.md` | Common errors, with the exact text, the cause and a fix | Each example compiled against the pinned version |
| `lean/statement-traps.md` | Division by zero, natural subtraction, `fderiv` of a non-differentiable function, suprema of unbounded sets, vacuous hypotheses | Mathlib definitions, `formal-conjectures`, LeanMillenniumPrizeProblems tests |
| `lean/erdos-style.md` | Porting a statement, finite cases, pigeonhole and counting patterns, when to use a verified SAT certificate | `formal-conjectures`, erdosproblems.com, Mathlib combinatorics |
| `lean/proof-acceptance.md` | What counts as proved: axiom list, `leanchecker`, `lake check`, `lake comparator` | Lake help text at v4.37.1 |

Two additions to `build/lean4.md`:

- The first agent session may have no Lean tools; restart it once the image is ready.
- `lake check` needs `bwrap`.

## Keeping them honest

- Every Lean example compiles in a test against the pinned toolchain. Lean changes quickly, and a
  stale cheatsheet teaches lemma names that no longer exist.
- Each expert gets a small set of questions with known answers, including some it must refuse. It
  is switched on only after passing.
- Goals and statements stay on this computer. The remote search tools remain off.

## Network access worth considering

Reading access to `lean-lang.org`, `arxiv.org` and `claymath.org` would let agents check primary
sources. Today several research claims rest on search summaries, and are marked as such.
