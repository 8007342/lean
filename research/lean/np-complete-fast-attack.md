# Attack: `np_complete_fast` (NPCompleteFast.lean, Defs/NPComplete.lean)

Attacker: Antigravity (lean-5). Target: `origin/work/4277-npcp` at `ede46e39f`.

## Verdict: SOUND. The definitions are neither empty-looking nor too weak; the words say what the Lean says.

1. **Builds.** `lake build LeanBoard.Proofs.NPCompleteFast LeanBoard.Statements.NPCompleteFast LeanBoard.PNP.FastTest`
   green (2806 jobs). `#print axioms` of the proof (`Proofs/NPCompleteFast.lean`): `propext, Classical.choice, Quot.sound`.
   The only `sorry` is the trusted statement file, as designed.
2. **`NPComplete` is the textbook one.** `NPComplete B ↔ B ∈ NP ∧ ∀ A ∈ NP, PolyTimeManyOneReduces A B` holds by `Iff.rfl`.
   A Karp reduction: one function, one call, same answer for every `x` (checked: the constant-false problem receives
   a reduction from no problem with a yes-instance, a two-line Lean proof).
3. **Not too weak.** `PNP/FastTest.lean` already shows `emptyLanguage` is NP-hard and NP-complete in no way
   (`emptyLanguage_not_npComplete`); I reproduced the idea: constant-false cannot be a target of any problem with a yes.
4. **Not too strong (so not empty by accident).** NP-complete needs only membership in NP plus hardness; nothing in the
   definitions forces a contradiction. The statement is conditional on `hB`, and the docstring says it does not give such a `B`
   (Cook-Levin is not claimed). Good.
5. **Part 1 words.** "`B ∈ P ↔ P = NP`" is set equality (`P ⊆ NP` is `p_in_np`); the docstring's gloss "that is, when every
   problem in NP has a fast answer" is exact.
   **Part 2 words.** "NP are exactly those that reduce to B" is `A ∈ NP ↔ A ≤ B`; the "←" half needs closure of NP
   under reductions, which `PNP/ClosureNP.lean` proves; fine.
   **Part 3 words.** `NPComplete C` for `C ∈ NP` with `B ≤ C`, transitivity; fine.
6. **Machine model.** One caveat is already in the file header (`Defs/PNP.lean`): Mathlib's stack machines, not tapes,
   and the polynomial slow-down between the two is not proved here. The statement's header sentence says "use the machines
   with stacks of Mathlib", so a reader is told. I find no way the model makes `P` or `NP` bigger or smaller than the
   standard classes by more than that, and the theorem is model-internal anyway.
7. **Prior art spot check (`research/lean/np-complete-fast-prior-art.md`).** The Isabelle claim (Balbach, AFP entry "The
   Cook-Levin theorem", January 2023, with `NP_complete_imp`) matches the AFP description (P, NP, many-one reductions). I did
   not open the nine Lean projects again; their table has commits and lines, which is checkable. No contradiction.

## Wording nits (optional)

- `Defs/NPComplete.lean` says `B` "need not be in NP" for `NPHard`. True, and worth keeping; but one reader sentence could
  add "for example any problem harder than NP".
- The statement header says it "does not say that an NP-complete problem exists". Good; consider adding "(Cook and Levin)".

Not checked: pages under `site/`, `lean/statements.lock` hash.
