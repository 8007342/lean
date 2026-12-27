# Composition of polynomial-time machines: who proved it before us

Date: 27 December 2026, by an AI model (Claude Opus 5.6). Subject: "the composition of two functions that `Turing.FinTM2` machines compute in polynomial
time is computed in polynomial time", and its consequence "if A reduces to B in polynomial time and B is in P, then A is in P".

**Result: others proved composition in Lean 4 before us, several times, and at least one project has the consequence for P too.** Our proof on
`work/4111-comp` is a further one. We write it because our library needs it in its own form, not because it was missing.

**Nothing was built or replayed here.** "No `sorry`" means that a text search of that one file found none. It says nothing about the files it imports
or about the axioms.

## Composition

| Where | Fixed commit | What we saw |
|---|---|---|
| Mathlib [#7172](https://github.com/leanprover-community/mathlib4/pull/7172), Bolton Bailey | in Mathlib | Statement only: `proof_wanted TM2ComputableInPolyTime.comp`, merged May 2025 |
| Mathlib [#44441](https://github.com/leanprover-community/mathlib4/pull/44441), with [#44440](https://github.com/leanprover-community/mathlib4/pull/44440) for the length of the output | [`9b5223d2`](https://github.com/leanprover-community/mathlib4/commit/9b5223d224de9a3f70abf925f5b9a16fad6a03ac), [`efbe3051`](https://github.com/leanprover-community/mathlib4/commit/efbe305151a2b01923c9c8c79c6e304e9a6be1ed) | Open since 2 October 2026, merge conflict; made with Codex |
| Joshua Tan, [`Comp.lean`](https://github.com/JoshuaTan42/millennium-cook-levin/tree/879c4835640119ad009abeb62ebd7a96f87eb9e8) | `879c4835` | Part of a Cook–Levin project of October 2026. We know it from descriptions by others: the server did not give us the file |
| Will Binns, [monteverde](https://github.com/wbnns/monteverde/tree/v1.1.1), `Vendor/CookLevin/Comp.lean` | tag v1.1.1, [doi 10.5281/zenodo.24462067](https://doi.org/10.5281/zenodo.24462067) | A port of Tan's file, Apache-2.0 according to cslib-frontier issue 7942 |
| Mathlib [#46794](https://github.com/leanprover-community/mathlib4/pull/46794) | [`7da29724`](https://github.com/leanprover-community/mathlib4/commit/7da297248c1e316a8ccd5c1592bd0cd6a9cc09a3) | 30 November 2026, closed without a merge |
| google-deepmind/formal-conjectures [#8957](https://github.com/google-deepmind/formal-conjectures/pull/8957), `TM2Subroutine.lean` | [`3a49f240`](https://github.com/google-deepmind/formal-conjectures/commit/3a49f240c8b61fb1f7b14395186558dfbdf60d30) | Open since 1 December 2026; its text announces composition, closure of `IsPolyTime`, coP = P and P ⊆ NP |
| Mathlib [#47216](https://github.com/leanprover-community/mathlib4/pull/47216), Brian Bernard Taylor, `ComputableComp.lean`, 706 lines | [`8f4815e7`](https://github.com/leanprover-community/mathlib4/commit/8f4815e76a6c0878d83e13a7d1e27f5794a43774) | Open since 11 December 2026, waits for its author; no `sorry` |
| BenFrohman/EllipticCurve_y2_x3_x2_12 [PR 25](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/pull/25), `A2Follow/TM2PolyComp.lean`, 959 lines | [`a689bb5c`](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/commit/a689bb5c202e313aecb952e325976ad58aafa4b5) | Open, 24 December 2026; no `sorry` |
| [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents/tree/8afc9a70198f3af27315ea64c3e877808f5e045a) | `8afc9a70` | 119 files declare a composition theorem (`isPolyTime_comp`, `tm2_comp`, `tm2_comp_bool`, `TM2ComputableInPolyTime.comp` and others), mostly the same few proofs copied into each file. No `sorry` in any of the 119 |

## The consequence for reductions

All in open-math-agents at commit `8afc9a70`, folder `proofs/`. We read the statements, not the proofs.

| Statement there | File |
|---|---|
| `comp_mem_P`: L in P and f in polynomial time give L ∘ f in P. **This is our theorem in other words** | `ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H2.R1.H4.lean`, line 8968 |
| `np_of_reduces`, `coNP_of_reduces`: NP and coNP are closed under these reductions | `ComplexityTheory.NP_ne_coNP.R4.H3.lean`, lines 4771 and 4800 |
| `pairReducible_trans`: reductions between pairs of problems are transitive | `DisjointNPPairs.no_complete_disjoint_NP_pair.R1.H1.lean`, line 3591 |
| `PolyManyOneRed`: the definition of the reduction, as ours | `ComplexityTheory.NP_ne_coNP.R4.H2.lean`, line 244 |

The file names contain "P_ne_NP" because that project files its partial results under the open question they belong to. These lemmas are textbook steps.

## Where we looked

- Pull requests and issues of GitHub by the names `TM2ComputableInPolyTime`, `FinTM2`, "composition", "polynomial time".
- open-math-agents: the list of all 234,496 file names; then the full text of the 625 Lean and Markdown files whose names point to complexity or
  computability. The other files were not searched by text (the collection is about 13 GB).
- Full text of [ChironTheCentaur/formal-conjectures-proofs](https://github.com/ChironTheCentaur/formal-conjectures-proofs/tree/3ebbe229c6da72563ddc994daf507a32dc972271)
  (`3ebbe229`), shaivsaga/formal-conjectures-proofs (`a2076ef0`), raidwaleed/formal-conjectures-proofs (`602d84ab`) and
  samuelburbulla/formal-conjectures-proofs (`96ec2e53`): no use of `FinTM2` or `TM2ComputableInPolyTime`. About ten more
  repositories of that name were not opened.
- Tau Ceti: only an issue that states the intention (TauCetiRoadmap 5450). cslib-frontier: a plan for a port (issue 7942).
- Not opened: solresol/lean-np-hardness, AEjonanonymous/Cook-Levin-Lean, starpos/lean-np-complete, PierreSenellart/descriptive-complexity,
  Phylliida/lean-cooks-theorem, alonamaloh/complexity-lean, and the Palomar registry.
- The dates of the files in open-math-agents could not be read (server errors), so we do not say who among all these was earliest.

## What we had read before we wrote our proof

- The descriptions of #47216 (with its outline of the proof and its count of steps), #46794, #44441, #44440, #8957 and Frohman's PR 25.
- The last 40 or so lines of the file in #47216: how it joins the runs and states the time bound.
- The names of the declarations in Frohman's file.
- In open-math-agents: the statements above, the names of declarations, and the first lines of the proof of `tm2_comp`, `tm2_comp_bool` and
  `np_of_reduces`, where the two machines get their names.
- Not read: any code of Tan's project.

No code was copied. The method (run the first machine, carry its output over with a spare stack, run the second machine; the output is at most as long
as the input plus a constant per step) is the usual one. It stood in our own plan `plan/p-reductions.md` before the search, but we cannot claim that our proof was
written without knowledge of the others.
