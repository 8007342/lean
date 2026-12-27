# NP under "or" and "and": who had it before us

> **Added on 27 December 2026.** We also searched atlas-lean and formal-papers, by content. NP under "or" and "and" is not there. atlas-lean has NP under a change of the question in polynomial time.
> Commits, words and nearest finds: `research/lean/atlas-paperlib-check.md`.

- **Date:** 27 December 2026. **By:** a subagent of Claude. No second AI has checked this search yet.
- **Searched for:** `np_union_inter`. If two problems are in NP, so are their "or" and their "and". Also the same for P, and automata in P.
- **In Lean: found.** `cslib-frontier` has both, by 9 November 2026. `descriptive-complexity` has both in a form without machines.
- **We were wrong first.** The first version of row S in `orchard-anning-prior-art.md` said "none found" for "or".
- We read the text of the files. We built none of the projects.

## What was missed, and why

The project `SamuelSchlesinger/complexitylib` was searched. Its work now goes on in another place, `cslib-community/cslib-frontier`.
We did not look there. So we saw "or" and "and" for P, and not for NP.
**The lesson:** if a project has moved, search the new place too. It is now in section 0 of `plan/prior-art.md`.

## In Lean

| Project, commit, licence | NP | P | Definitions |
|---|---|---|---|
| [`cslib-community/cslib-frontier`](https://github.com/cslib-community/cslib-frontier/tree/24e9daa7) `24e9daa7`, Apache 2.0, Samuel Schlesinger | **`union_mem_NP`, `inter_mem_NP`** in `CslibFrontier/Computability/Complexity/Classes/NP/Closure.lean` | `union_mem_P`, `inter_mem_P`, `compl_mem_P` | machines with several tapes, from CSLib; NP by short certificates |
| [`PierreSenellart/descriptive-complexity`](https://github.com/PierreSenellart/descriptive-complexity/tree/675b4309f9e0f8c7ac6ac6c2c7a8b8c2f259449e) `675b430`, Apache 2.0 | **`sup_mem_NP`, `inf_mem_NP`** in `DescriptiveComplexity/HierarchyBoolean.lean`, added on 17 December 2026 | `sup_mem_PTIME`, `inf_mem_PTIME` | logic; no machine runs |
| `metavert-io/hard-to-decide` `49f9201`, MIT, 12 December 2026 | only `InNP.inter_inP`: one problem in NP and one in P | `InP.union`, `InP.inter`, `InP.compl` | Mathlib's machines with stacks, nearly as ours |
| `SamuelSchlesinger/complexitylib` `1d31cd7`, the older place | none | `P_union`, `P_inter`, `P_compl` | its own machines |
| open-math-agents `8e24f7a` | none found | `isRawPolyLang_and`, `isRawPolyLang_or` | Mathlib's machines |

**The date of the first row.** The file was in the repository on 9 November 2026, when its folder got a new name. We did not see its older history. The repository was made on 15 October 2026.
**Its proof is another one.** It counts certificates: the number for "or" is a sum, and the number for "and" is a product.

**So what is ours?** A proof for Mathlib's machines with stacks, with the machine for "or" built in full. For these machines we found neither half elsewhere. That is a remark on the method, not a new theorem.

## Automata

`automaton_mem_P` in `lean/LeanBoard/PNP/UnionAttack.lean` says: a rule that reads the word once with finitely many states is in P.
**This is known in Lean too.** `cslib-frontier` has `decidableInTimeAndSpace_zeroSpace_of_isRegular`, in `Machines/Turing/MultiTape/Complexity/ConstantSpace.lean`.
It says that a regular language is decided in `n + 1` steps without work space. We use ours as a test only.

## Elsewhere

- **Isabelle**, `Cook_Levin` in the Archive of Formal Proofs of 26 December 2026: P lies in NP, and reductions. None found for "or" and "and".
- **Rocq**, `uds-psl/coq-library-complexity` (`14b5f41`) and `uds-psl/cook-levin` (`e24a92a`): P lies in NP, and reductions. None found.
- **Mizar, HOL Light, Metamath:** we looked for no complexity class there by text. So we say nothing about them.

## Lean projects with nothing on this for NP

Read by text on 27 December 2026: `bryanweaver/lean-p-np` ("or" and "and" for P/poly), `solresol/lean-np-hardness`, `starpos/lean-np-complete`, `khanukov/p-np2`,
six projects named pnp-lean, `Liyang1145/complexity-lean`, `EdouardBonnet`, `prakol16` (two), `lukechu10`, `RBarish`, `rajathgadagkar`, `DominicBreuker`.
Also `wbnns/monteverde`, `AEjonanonymous`, `rjwalters/lean-genius`, cslib (`2fd7d77`), LeanMillenniumPrizeProblems and Tau Ceti.
In open-math-agents we searched the names and headers in 974 files on complexity.

**Limits.** GitHub's search of all code needs an account. We could not read the Palomar registry itself.

## In books

It is an exercise in textbooks. We opened no book for it, so the page names none.
