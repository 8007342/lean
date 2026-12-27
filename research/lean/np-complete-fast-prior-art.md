# A fast rule for one NP-complete problem: who had it before us

- **Date:** 27 December 2026. **By:** a subagent of Claude. No second AI has checked this search yet.
- **Searched for:** three statements about an NP-complete problem B.
  1. B is in P if and only if P = NP.
  2. A is in NP if and only if A reduces to B.
  3. If B reduces to C, and C is in NP, then C is NP-complete too.
- **Result: all three are known, and all three were formalized before us.**
- The oldest formal proof of 1 and 3 that we found is in Isabelle, of January 2023.
- **In Lean 4** we found statement 1 in full in nine projects with machines. One of them has all three statements, for Mathlib's machines.
- We read the statements and searched the files by text. We built none of the projects.

## Where Clay's text says it

Stephen Cook, ["The P versus NP Problem"](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf), Proposition 1, pages 4 and 5. We opened the text.

| Part | Its words, in our signs | Our statement |
|---|---|---|
| 1(a) | If L1 reduces to L2 and L2 is in P, then L1 is in P. | our entry on reductions and P |
| 1(b) | If L1 is NP-complete, L2 is in NP, and L1 reduces to L2, then L2 is NP-complete. | statement 3 |
| 1(c) | If L is NP-complete and L is in P, then P = NP. | statement 1, one direction |

- **The other direction is not in Proposition 1.** "P = NP implies B in P" is one step: B is in NP by definition.
- **Statement 2 is not in Proposition 1 either.** One half is the definition of NP-complete. The other half says that NP is closed under reductions.

## Statement 1, both directions

"Back" is the direction "P = NP implies B in P". Each project in this table has it.
The dates come from git: the oldest version of that file in which we read the statement, or the first version of the file.

| Project, commit, licence | Statement 1 | Statement 3 | Machines | Date |
|---|---|---|---|---|
| **Isabelle**, [`Cook_Levin`](https://github.com/isabelle-prover/mirror-afp-devel/blob/1ee6551ab74c361620f6d33a66031b88ad4a6fbc/thys/Cook_Levin/NP.thy#L697) in the Archive of Formal Proofs, Frank J. Balbach, `1ee6551`, BSD | `NP_complete_imp`, line 697; `P_eq_NP`, line 692 | `NP_complete_reducible`, line 637 | several tapes | entry 8 January 2023; read in the version of 10 January 2023 |
| [complexitylib](https://github.com/SamuelSchlesinger/complexitylib/blob/1d31cd7627ebca5290ae808c15ed74a49d227baa/Complexitylib/Classes/NP/Reduction.lean#L121), Samuel Schlesinger, `1d31cd7`, Apache 2.0 | `NPComplete.mem_P_iff_P_eq_NP`, line 121 | `NPComplete.transfer`, line 104 | several tapes, its own | statement 1: 14 August 2026; statement 3: 28 July 2026 |
| [cslib-frontier](https://github.com/cslib-community/cslib-frontier/blob/40cc92943ebeeae48d4d1ac962f24858c5c94f44/CslibFrontier/Computability/Complexity/Reduction.lean#L396), Samuel Schlesinger, `40cc929`, Apache 2.0 | `NPComplete.mem_P_iff`, line 396 | for hardness: `NPHard.trans`, line 350 | several tapes, CSLib | 9 November 2026 |
| [makedotfun/pvsnp](https://github.com/makedotfun/pvsnp/blob/f8141379457febf6e8944e043a7ce4614d30b041/PvsNP/Units/m2_karp_compl_iff.lean#L4166), `f814137`, Apache 2.0 | `npc_mem_P_iff`, line 4166; also `PEqualNP.Library.L018` in `m2_npc_in_p.lean`, line 1174 | [`m2_npc_transfer`](https://github.com/makedotfun/pvsnp/blob/f8141379457febf6e8944e043a7ce4614d30b041/PvsNP/Units/m2_npc_transfer.lean#L6) | **Mathlib's, with stacks, as ours** | 26 and 27 November 2026 |
| [dean-jordan/p-vs-np](https://github.com/dean-jordan/p-vs-np/blob/49e7ba37f3762d835585a0624c788021cf3d3259/PvsNP/Complexity/Reductions.lean#L252), `49e7ba3`, no licence file | `NPComplete.p_eq_np_iff_mem_P`, line 252 | `NPComplete.of_reduction`, line 247; named there "Cook's Proposition 1(b)" | one tape, its own | 26 November 2026 |
| [mcmorrod-web/lean-complexity-theory](https://github.com/mcmorrod-web/lean-complexity-theory/blob/bb0a43d7a918bc494ebec5e910b443acec746a1d/LeanComplexity/CookLevin.lean#L1813), `bb0a43d`, Apache 2.0 | `P_eq_NP_iff_of_NPComplete`, line 1813 | not found as a statement | Mathlib's, with stacks | 3 December 2026 |
| [formal-papers](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Computability/Complexity/KarpReduction/Basic.lean#L744), Google DeepMind, `a83cc06`, Apache 2.0 | `IsNPComplete.inP_iff_eq`, line 744; also `pEqNP_iff_inP_of_isNPComplete_bool` in `PvsNP.lean`, line 458 | `IsNPComplete.of_manyOneReducible`, line 753 | Mathlib's, with stacks | 4 December 2026 |
| [Attia-Ahmed/cobham](https://github.com/Attia-Ahmed/cobham/blob/bd92939a7da2b7b52b67c658fa1271382b15dfd0/CobhamLean/Core/Part03.lean#L4550), `bd92939`, Apache 2.0 | `inP_iff_pEqNP_of_npComplete`, line 4550 | `NPComplete.transfer`, line 2071 | one tape, its own | 5 December 2026 |
| [atlas-lean](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/library/CSLibExt/Computability/Complexity/Consequences.lean#L62), Meta, `59c1512`, Apache 2.0 with a line added against use for training models | `NPComplete.mem_P_iff_P_eq_NP`, line 62 | for hardness: `NPHard.of_polyManyOneRed` in `Basic.lean`, line 64 | Mathlib's, with stacks | 17 December 2026 |
| [DamirXolnazarov/computational-complexity-lab](https://github.com/DamirXolnazarov/computational-complexity-lab/blob/b46117ddd6d43836b477d4f60bd5f5d6dbcb5452/lean/Theorems/Karp.lean#L72), `b46117d`, MIT | `NPCompleteB_in_P_iff`, line 72 | not found | Mathlib's, with stacks | 25 December 2026 |

- We found no `sorry` and no `axiom` in the files named here. The files they import were not checked for this.
- `metavert-io/hard-to-decide` (`49f9201`, 12 December 2026, MIT) has the formal-papers statements too. Its file says that they come from there.
- An archived copy of complexitylib (`PalomarArchive`, `b673821`, 19 August 2026) has both statements as well.
- In cslib-frontier "P = NP" means: for every way to write inputs as bits, in one universe of types.

**Models without machines.** These have a statement of the same shape, but no machine is run:

- [mkduong-ai/p-vs-np-lean](https://github.com/mkduong-ai/p-vs-np-lean/blob/4d1b0ee40b1094486359e69fa2100bb61718a21a/src/PNP/PvsNP/Routes/Unified.lean#L35) (`4d1b0ee`, MIT, 2 December 2026): `np_complete_in_p_iff_positive`, both directions. "P" and "NP" are any two families with P inside NP.
- [rjwalters/lean-genius](https://github.com/rjwalters/lean-genius/blob/cdf4f0f68af711f82131b4b1a4fa014777870eb8/proofs/Proofs/PvsNP.lean#L1047) (`cdf4f0f`, no licence file):
  `P_eq_NP_implies_NPC_in_P`, line 1047, `NPC_in_P_implies_P_eq_NP`, line 1063, and `NPComplete_of_reduce`, line 889.
  There a program is any function with any number of steps written beside it, so its P is not the usual P.
- [abs0luty/p-vs-np](https://github.com/abs0luty/p-vs-np/blob/2e22d899e6eec74d5dfdc6d52c08e72d6d48a418/lean/PVNP/Results.lean#L115) (`2e22d89`, no licence file): `eq_of_complete_in_P`, only from "B in P" to "P = NP".

## Statement 2: A is in NP exactly when A reduces to B

**Found once as one statement for every NP-complete B.** It is
[`m2_npc_reduces_characterizes`](https://github.com/makedotfun/pvsnp/blob/f8141379457febf6e8944e043a7ce4614d30b041/PvsNP/Units/m2_npc_reduces_characterizes.lean#L55)
in makedotfun/pvsnp (`f814137`, 27 November 2026), with Mathlib's machines. It says the same for coNP and the opposite of B.

**For one fixed problem**, without machines: [`mem_NP_iff_le_ntmAccept`](https://github.com/PierreSenellart/descriptive-complexity/blob/675b4309f9e0f8c7ac6ac6c2c7a8b8c2f259449e/DescriptiveComplexity/Problems/Machine.lean#L103)
in PierreSenellart/descriptive-complexity (`675b430`, Apache 2.0). The reductions there are written in logic.
cslib-frontier has the same form for SAT and three other problems in `Fagin/Ordered/Completeness.lean`, also with reductions in logic.

[`not_polyTime_iff_P_ne_NP`](https://github.com/lefttosolve2/open-math-agents/blob/68bf044d7ab35bae89426f2b54bbc0418b7edcdd/proofs/ComplexityTheory.NP_ne_coNP.R4.H3.lean#L5176)
in open-math-agents (`68bf044d`, copy of 23 December 2026, by Sy-Zhang, with parts by others named there), with Mathlib's machines: explicit 3-SAT is outside P exactly when P ≠ NP.
That is statement 1 for one language. It has two assumptions, `H1` and `H2`; both have their own proof files in the same project (we saw them, without `sorry`, and did not build them). `satL_complete`, just above it, says that this language is NP-complete.

**As two halves.** One half is the definition of NP-complete. The other is "NP is closed under reductions". These have the second half:

- cslib-frontier, `PolyTimeReducible.mem_NP` in `Classes/NP/Witness.lean`, line 359;
- formal-papers, `InNP.of_manyOneReducible`, line 709 of the file above;
- mcmorrod-web, `mem_NP_of_manyOnePolyReduces` in `TotalSearchTFNP.lean`, line 534;
- Rocq, `red_inNP` (see below), and the projects in `composition-prior-art.md`.

## Only a part of it

| Project, commit | What is there | What we did not find |
|---|---|---|
| [LeanMillenniumPrizeProblems](https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/603053dc267cf3efe422f438eb78098c0ececd6f/Problems/PVersusNP/Millennium.lean#L1734) `603053d`, Apache 2.0, Mathlib's machines, file since 11 July 2026 | Cook's 1(b), line 375, and 1(c), lines 1720 to 1764, under the condition that machines compose | back |
| [Larim133612/pnp-lean](https://github.com/Larim133612/pnp-lean/blob/c58b054ad5bbb3fab602fcbf6060b2581edca281/Pnp/TM2/Compose.lean#L620) `c58b054`, no licence file, 27 November 2026 | the same two without the condition: `npComplete_transfer`, `clay_of_npComplete_in_p` | back |
| [starpos/lean-np-complete](https://github.com/starpos/lean-np-complete/blob/72a959ca6179763ede06f869588fc400b659fc32/NPComplete/CookLevin/GeneralSAT.lean#L25) `72a959c`, Apache 2.0, one tape | `sat_InP_implies_PeqNP`, `threeSAT_InP_implies_PeqNP` | a statement for every B; back |
| [solresol/lean-np-hardness](https://github.com/solresol/lean-np-hardness/blob/8c84bfbe0b077f2aa9267b56e86aa78cc8803ca6/LeanNPHardness/ComplexityClasses.lean#L176) `8c84bfb`, no licence chosen, Mathlib's machines, file since 19 August 2026 | statement 3: `NPComplete.of_reduction` | statement 1 |
| [RBarish-UTokyo/NPCompleteness-Lean4](https://github.com/RBarish-UTokyo/NPCompleteness-Lean4/blob/5b2a587059094d045be8e4f718a93ad89fa06005/Complexity/Reductions.lean#L42) `5b2a587`, Apache 2.0, one tape, 2 October 2026 | statement 3: `NPComplete.transfer` | statement 1 |
| [Archon4CR/ComplexityReduction](https://github.com/Archon4CR/ComplexityReduction/blob/310cf39b56e3298fb73b4e89b5714f61c5f7367f/ComplexityReduction/Core/NPClass.lean#L165) `310cf39`, no licence file, file since 3 August 2026 | statement 3: `transfer` | statement 1 |
| [jfearnley/NPCompleteness](https://github.com/jfearnley/NPCompleteness/tree/962c0b4dab) `962c0b4`, Apache 2.0; Phylliida; alonamaloh | hardness along reductions | statement 1 |
| Rocq, [coq-library-complexity](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/Complexity/NP.v#L217) `14b5f41`, CeCILL, a lambda calculus | `red_inNP`, line 217; `red_NPhard`, line 254 | statement 1; P is defined there, line 137 |

**The plan in Mathlib.** Pull request [#8931](https://github.com/leanprover-community/mathlib4/pull/8931) of 9 December 2023, by the account hmonroe, was closed without a merge.
It defines P, NP and NP-complete. Its list of things to do says: "An NP complete language is in P iff P=NP". Mathlib at `4aa7503` has no such statement.

## Where we looked, and what we did not see

- **Full text of every Lean file** in fresh or recent copies: cslib, cslib-frontier, atlas-lean, formal-papers, Tau Ceti (it has the definitions only, `TauCeti/Computability/ComplexityClasses.lean`),
  math3-lean, formal-conjectures, one copy of formal-conjectures-proofs, lean-genius, Mathlib, and the projects of `composition-prior-art.md`.
- **Newly copied for this search:** 51 repositories that GitHub lists under "np-complete", "np-hardness", "cook-levin", "complexity theory" and "P vs NP". GitHub counts 65 for the last words; we took a part of them.
- **How:** by names, and by a small program that lists every theorem with "if and only if" and a word for complete or hard.
  It reads each statement up to `:=`. A statement hidden in other words can be missed.
- **Isabelle:** all of the Archive at `1ee6551`. Outside `Cook_Levin` we found neither statement.
- **Rocq:** the two libraries of uds-psl. **Agda:** `desi-ivanov/agda-kp-np`, none found.
- **Metamath, Mizar, HOL Light, ACL2:** our copies do not contain the word "NP-complete". So none found, 27 December 2026. Of ACL2 we have only a part.
- **open-math-agents:** first (`8afc9a70`) GitHub gave us only 201 of 446 files. Then we found a full copy on our disk (`68bf044d`, 23 December 2026) and searched the text of all its 176,571 Lean files:
  642 use words of this subject. A small program listed their statements about "P = NP" or "P ≠ NP". One is statement 1 for 3-SAT, see above. We found no statement for every B. Files added after 23 December were seen only in part.
- **Not searched:** GitHub's search of all code, which needs an account, and the Palomar registry.
- **Books:** the Isabelle file names items 2 and 3 of Theorem 2.8 in Arora and Barak, "Computational Complexity: A Modern Approach". We did not open the book.

**So what is ours?** Only a proof on our own definitions, in the form the page needs. It is a textbook fact, and the proof is short once machines compose.

## For the statement's comment

> Prior art (search of 27 December 2026, `research/lean/np-complete-fast-prior-art.md`): known, and formalized before us in Isabelle
> (Frank J. Balbach, `NP_complete_imp`, January 2023) and in at least nine Lean projects; Cook's Proposition 1(b) and 1(c) state two of the parts.
