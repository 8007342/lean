# The long tail

What this project wrote, or its provers did, and no finished proof uses: true lemmas of abandoned routes, incomplete
branches, and false statements with the proof that they are false. `lemma-finder` searches it beside Mathlib, so that
the work is found again. Lake does not build it, the checker does not check it and the site does not show it.

| Folder | What goes there | State in the search |
|---|---|---|
| `Unused/` | A lemma that Lean accepts without `sorry` and that no finished proof uses | `compiled`, usable |
| `Partial/` | A branch with gaps. What has a gap, or uses something that has one, is `open` | `open`, never usable. Its complete lemmas are `compiled` |
| `Refuted/` | A statement `¬ P`, proved, where `P` is something that we believed, or could believe | `refuted`, never usable as `P` |

Nobody writes the state here: it is computed from what Lean says (`tools/lemma-finder/PROTOCOL.md`).

## Rules

1. **Only text that exists.** Move or copy what a person or a prover wrote. Do not write an entry to fill the tail.
2. When a route is dropped, or a split of a gap is replaced by another, its files come here in the same commit.
   A lemma that a proof imports stays in `LeanBoard/Proofs/`.
3. One line in the table below: where it comes from, when, and why it is not in use.
4. The file must compile (`lemma-finder own` reports one that does not, and leaves it out). Gaps are `sorry`, not axioms.
5. **Copy from here, do not import.** `LeanBoard` never imports `Tail`: a proof has all of its text in the checked folders.
6. Nothing is deleted. `archived.txt` takes an entry out of the search, not out of git: `plan/long-tail.md` says when.
7. A deliberately wrong proof, or a statement made only to test a tool, does not go here.

## Entries

| File | From | Why it is here |
|---|---|---|
| `Refuted/VariantsOfOurLemmas.lean` | The CentiLEAN review of 2026-12-20 (`openspec/changes/proof-provenance/centilean-review.md`, section 3) | 36 variants of our lemmas with one edit, each with a Lean proof of its negation; also true controls and helpers. The review kept only its numbers in git. The final `#print axioms` lines were left out, nothing else |
| `Partial/TailLcmOneOutline.lean` | Swarm run 1, 2026-12-20: a local model's outline for `Erdos269Infinite.TailLcmOne` | A true outline with four gaps. Only the first was closed; the lemma was proved by another route |
| `Unused/TailLcmOneStep1.lean` | The same run: gap 1 of that outline, proved by BFS-Prover-V2-7B (`lean/journal/swarm-1`, `sub/Erdos269Infinite__TailLcmOne.s1.1`) | True, and used by no finished proof |
