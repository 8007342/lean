# SAT is in NP, and the theorem of Cook and Levin: who had it before us

- **Date:** 28 December 2026. **By:** a subagent of Claude. No second AI has checked this search yet.
- **Searched for:** formal proofs, in any proof assistant, that SAT is in NP, and of the theorem of Cook and Levin (SAT is NP-complete).
- **Our statement:** `sat_mem_np : SAT ∈ NP`, branch `work/4276-satn`, for Mathlib's machines with stacks (`Turing.FinTM2`), in polynomial time.
- **Result: both are known, and both were formalized before us, many times.**
- **In Lean 4, with a proved running time:** yes. We found 14 separate projects. In eight of them the machines are Mathlib's stack machines, as ours.
- **The nearest:** `sat_mem_NP` in mcmorrod-web/lean-complexity-theory (3 December 2026). Its definitions of P and NP have nearly the same form as ours.
- **The oldest proof of SAT in NP that we found:** Rocq, by Lennard Gäher and Fabian Kunze (paper of 2021; `sat_NP` is in their copy of February 2021). The oldest on Turing machines: Isabelle, by Frank J. Balbach (January 2023).
- **Older still, for the theorem of Cook and Levin:** ACL2, by Ruben Gamboa and John Cowles (2004). We could not open their paper.
- "Read" below means: we read the statement and the end of its proof in the source, and searched the files by text for `sorry` and `axiom`. **We built nothing.** We did not read each long proof about a machine.

## Before Lean

| Work | SAT is in NP | Cook and Levin | Model | Running time | Read? |
|---|---|---|---|---|---|
| **ACL2**, Ruben Gamboa and John Cowles, ["A Mechanical Proof of the Cook-Levin Theorem"](https://www.cs.uwyo.edu/~ruben/static/pdf/tm2sat.pdf), TPHOLs 2004 | not known to us | the translation from machines to formulas is proved correct | nondeterministic Turing machines | bounds are proved for extra functions that count costs. They are not tied to the machines | **No.** The paper did not open. This row comes from two later texts, see below |
| **Rocq**, Lennard Gäher and Fabian Kunze, [coq-library-complexity](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v#L480), ITP 2021, `14b5f41`, CeCILL | `sat_NP : inNP SAT`, line 480 of `SAT_inNP.v` | `CookLevin : NPcomplete SAT`, line 145 of `theories/NP/SAT/CookLevin.v` | the lambda calculus L, call by value. Turing machines are a step on the way | **proved**, in L | source: yes. Paper: did not open |
| **Isabelle**, Frank J. Balbach, [`Cook_Levin`](https://isa-afp.org/entries/Cook_Levin.html) in the Archive of Formal Proofs, 8 January 2023, BSD | [`SAT_in_NP`](https://github.com/isabelle-prover/mirror-afp-devel/blob/5b9151dd5d2967857d8ac44e14baa2ded64732d7/thys/Cook_Levin/Satisfiability.thy#L3081), line 3081 of `Satisfiability.thy` | NP-hardness of SAT, in the same entry | Turing machines with several tapes | **proved**: one machine with 22 tapes, at most `398 + 300 * n ^ 4` steps | SAT in NP: yes. Hardness: only the entry's summary, the file did not open |
| **Isabelle**, [poly-reductions](https://github.com/rosskopfs/poly-reductions), several authors, `d741d95`; older copy: wimmers/poly-reductions, `b2d7c58` | **none found** | `cook_levin : IMP_SAT ∈ NP_hard`, hardness only. **Not finished**: it stands under an assumption, and the proof of that step is left open | a small language with loops, IMP- | in part | the statement: yes. That a step is open: from arXiv 2609.18261, and files with `sorry` or `oops` are there |

**On the ACL2 work.** Two later texts agree on its running time, and we read both:

- Balbach's document for the Isabelle entry, section 1.2. It says that the time is measured in a different model than the machines, and that the authors themselves call this the major weakness.
- The survey of Setareh Harfi and Hadi Shafei, [arXiv 2612.18470](https://arxiv.org/abs/2612.18470) (December 2026), section 4. It calls this work the earliest of those that it covers.

Neither text says whether SAT in NP is proved there. So we do not claim it, and we do not deny it.

## Lean 4, with a proved running time

In each project of these two tables NP is defined with a real machine, and SAT in NP is a theorem about a machine that is built and whose steps are counted.
The date is that of the oldest version of the named file in git. A file may have been moved, so the theorem may be older.

### Mathlib's machines with stacks, as ours

| Project, commit, licence | SAT is in NP | Cook and Levin | Date |
|---|---|---|---|
| [EdouardBonnet/cook-levin](https://github.com/EdouardBonnet/cook-levin/blob/3481a9c/proofs/Lax429075Proofs/Certificates.lean#L88) `3481a9c`, Apache 2.0 | `sat_in_np`; at most `100(n+1)^4` steps | `cook_levin` | 10 September 2026 |
| [JoshuaTan42/millennium-cook-levin](https://github.com/JoshuaTan42/millennium-cook-levin/blob/879c483/CookLevin.lean#L796) `879c483`, Apache 2.0 | `sat_in_np` | `cook_levin` in `Pkg.lean`, line 600 | 5 October 2026 |
| [solresol/lean-np-hardness](https://github.com/solresol/lean-np-hardness/blob/5addc48/LeanNPHardness/SatVerifyMachine.lean#L690) `5addc48`, no licence file | `encodedSAT_inNP` | `encodedSAT_NPComplete`, line 693 | 15 October 2026 |
| [Larim133612/pnp-lean](https://github.com/Larim133612/pnp-lean/blob/c58b054ad5bbb3fab602fcbf6060b2581edca281/Pnp/CookLevin/SAT.lean#L549) `c58b054`, no licence file | `sat_in_np` | `sat_np_complete` in `NPComplete.lean` | 27 November 2026 |
| **[mcmorrod-web/lean-complexity-theory](https://github.com/mcmorrod-web/lean-complexity-theory/blob/bb0a43d7a918bc494ebec5e910b443acec746a1d/LeanComplexity/CookLevin.lean#L3212)** `bb0a43d`, Apache 2.0 | **`sat_mem_NP`**; the checker takes at most `n^2 + 14n + 12` steps, after a change of the code | `cook_levin_SAT_complete`, line 10496 | 3 December 2026 |
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/4deea3d41/TauCeti/Computability/SAT/CookLevin.lean#L31), its contributors, `4deea3d`, Apache 2.0 | `satLang_inNP`; the checker came with [pull request 55271](https://github.com/TauCetiProject/TauCeti/pull/55271), with a cubic bound | `satLang_npComplete`, line 54 | 12 December 2026 |
| [atlas-lean](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/library/CSLibExt/Computability/Complexity/SatVerifierTM.lean#L823), Meta, `59c1512`, Apache 2.0 with an added line | `satDec_mem_NP` | `cook_levin_SAT_np_complete`, just below | 17 December 2026 |
| [DamirXolnazarov/computational-complexity-lab](https://github.com/DamirXolnazarov/computational-complexity-lab/blob/b46117ddd6d43836b477d4f60bd5f5d6dbcb5452/lean/Theorems/SatInNP.lean#L65) `b46117d`, MIT | `SATB_in_NPB`; at most `2n^2 + 14n + 12` steps | none found for SAT | 25 December 2026 |

- In EdouardBonnet's project the folder `concepts` states each lemma as an `axiom`. That is the form of the Lax archive. The folder `proofs` proves them, also the running time (`verifier_polynomial`).
- JoshuaTan42 has one `sorry`, for "SAT is in P". That is the open problem, and `cook_levin` does not use it.

### Other machines

| Project, commit, licence | SAT is in NP | Cook and Levin | Machines | Date |
|---|---|---|---|---|
| [complexitylib](https://github.com/SamuelSchlesinger/complexitylib/blob/1d31cd7627ebca5290ae808c15ed74a49d227baa/Complexitylib/SAT/Headline.lean#L43), Samuel Schlesinger, `1d31cd7`, Apache 2.0 | `SAT.language_mem_NP`; the checker takes quadratic time | `SAT.NPComplete_language` | several tapes, its own | **29 May 2026**, the oldest date in Lean that we found |
| [DominicBreuker/cook-levin-lean](https://github.com/DominicBreuker/cook-levin-lean/blob/fb3e61c/CookLevin/Theorem.lean#L52) `fb3e61c`, MIT | `SATStr_inNP` | `cook_levin`, line 42; it follows the Rocq work | one tape, its own | 18 September 2026 |
| [RBarish-UTokyo/NPCompleteness-Lean4](https://github.com/RBarish-UTokyo/NPCompleteness-Lean4/blob/5b2a587059094d045be8e4f718a93ad89fa06005/Complexity/Membership.lean#L39) `5b2a587`, Apache 2.0 | `sat_inNP`; `55(n+1)^3` steps on stacks, then a proved change to one tape | `sat_np_complete` in `NPCompleteness.lean`, line 35 | one tape, its own | 2 October 2026 |
| [cslib-frontier](https://github.com/cslib-community/cslib-frontier/blob/d5bb549e/CslibFrontier/Computability/Complexity/Problems/SAT/PolyTime.lean#L228), Samuel Schlesinger, `d5bb549`, Apache 2.0 | `SAT.mem_NP` | `SAT_npComplete` in `CookLevin/Completeness.lean`, line 52 | several tapes, CSLib | 15 October 2026 |
| [starpos/lean-np-complete](https://github.com/starpos/lean-np-complete/blob/72a959ca6179763ede06f869588fc400b659fc32/NPComplete/CookLevin/Verifier/SATVerifier.lean#L84) `72a959c`, Apache 2.0 | `sat_inNP` | `sat_NPComplete` in `NPComplete.lean`, line 66 | one tape, Mathlib's TM0 | 29 October 2026 |
| [dean-jordan/p-vs-np](https://github.com/dean-jordan/p-vs-np/blob/49e7ba37f3762d835585a0624c788021cf3d3259/PvsNP/SAT/VerifierMachine.lean#L223) `49e7ba3`, no licence file | `cnfSAT_mem_NP` | `npComplete_CNFSAT` in `SAT/Completeness.lean`, line 62 | one tape, its own | 26 November 2026 |

These also have it, with a remark:

- [Attia-Ahmed/cobham](https://github.com/Attia-Ahmed/cobham/blob/bd92939a7da2b7b52b67c658fa1271382b15dfd0/CobhamLean/Core/Part03.lean#L1973) `bd92939`: `sat_inNP`, `sat_np_complete`. The text of the proof is the same as in RBarish-UTokyo, and the project says that it includes files of others. So we do not count it.
- [wbnns/monteverde](https://github.com/wbnns/monteverde/blob/3fcade9/CrossCheck/CookLevin.lean) `3fcade9`: includes the work of JoshuaTan42, and shows that it fits the result of cslib-frontier. Not counted.
- [makedotfun/pvsnp](https://github.com/makedotfun/pvsnp/blob/f8141379457febf6e8944e043a7ce4614d30b041/PvsNP/Units/m1_sat_npcomplete_tm2.lean) `f814137`: includes the work of DominicBreuker. `m1_sat_npcomplete_tm2` carries it to Mathlib's machines, **under three conditions** in the statement. We did not look for proofs of these.
- [jfearnley/NPCompleteness](https://github.com/jfearnley/NPCompleteness/blob/962c0b4/NPHardness/Problems/Satisfiability.lean#L133) `962c0b4`, Apache 2.0, 9 December 2026: `sat_inNP`, `sat_npComplete`. Here NP means nondeterministic machines with several tapes and a time bound. SAT is for all formulas with and, or, not. We read the statement and the README, and not how the time is proved. So it is not in the count of 14.

## Lean 4, nearly the same

| Project | What is there | What is different |
|---|---|---|
| [formal-papers](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Computability/Complexity/ThreeSAT.lean#L427), Google DeepMind, `a83cc06` | `threeSATLanguage_inNP`, Mathlib's machines, 4 December 2026 | 3-SAT, not SAT |
| [Archon4CR/ComplexityReduction](https://github.com/Archon4CR/ComplexityReduction/blob/310cf39b56e3298fb73b4e89b5714f61c5f7367f/ComplexityReduction/Karp21/PackagedMembership.lean#L142) `310cf39`, file since 3 August 2026 | `satisfiabilityStructured_TMInNP` and `threeSAT_TMInNP`, Mathlib's machines | SAT is carried over from 3-SAT. The project has also a second NP by declared costs (`satisfiabilityInNP`), which runs no machine |
| [open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/68bf044d7ab35bae89426f2b54bbc0418b7edcdd/proofs/ComplexityTheory.NP_ne_coNP.R4.H3.lean#L5121) `68bf044d` | `satL_mem_NP`, Mathlib's machines | 3-SAT, and under the assumption `H1`. `H1` has its own proof file there |
| [descriptive-complexity](https://github.com/PierreSenellart/descriptive-complexity/blob/675b4309f9e0f8c7ac6ac6c2c7a8b8c2f259449e/DescriptiveComplexity/Problems/Sat/Hardness.lean#L420), Pierre Senellart (the paper: with Anton Gnatenko), `675b430`, [arXiv 2609.18261](https://arxiv.org/abs/2609.18261), 22 July 2026 | `sat_mem_NP`, `SAT_NP_complete` | NP is defined by logic. No machine and no steps |
| [CloudyDory/lean-minesweeper-np-complete](https://github.com/CloudyDory/lean-minesweeper-np-complete) `e2e1b25` | hardness of SAT, in a folder `LeanNPHardness` | adapted from solresol's work, as its README says. SAT in NP was not found by our scan |

## Lean 4, by name only

These have a theorem with the right name. The source shows that it says less.

- [FibonacciAi/pnp-lean](https://github.com/FibonacciAi/pnp-lean/blob/b75efe5/PNP/SAT/CookLevin.lean#L81) `b75efe5`: `sat_mem_NP`. In its definition of a verifier the time field bounds only the lengths. No machine runs. The project also has an `axiom` and a `sorry`, and it claims P = NP. **Do not cite it.**
- [Phylliida/lean-cooks-theorem](https://github.com/Phylliida/lean-cooks-theorem/blob/f3b07f5/leanproject/CooksTheorem/SAT.lean#L42) `f3b07f5`: `sat_in_NP`. There NP is defined as "reduces to SAT". The file says so openly.
- [rjwalters/lean-genius](https://github.com/rjwalters/lean-genius/blob/cdf4f0f68af711f82131b4b1a4fa014777870eb8/proofs/Proofs/PvsNP.lean#L638) `cdf4f0f`: SAT is a placeholder that always answers no, and the hard half is an `axiom`.
- AEjonanonymous/Cook-Levin-Lean `c892818`, rajathgadagkar/complexity-theory-lean `c628fb4`, abs0luty/p-vs-np `2e22d89`, bryanweaver/lean-p-np `f81f56d`, mkduong-ai/p-vs-np-lean `4d1b0ee`, skyvanguard/p-vs-np `a826d94`:
  parts of the hard half, from a machine to a formula or a circuit. Our scan found no theorem there that SAT is in NP. We read only the headers of the statements.
- prakol16/circuits `cdf4ce1` (Lean 3, 2023): a plan for Cook and Levin without machines. Not finished, by its own README.

## Mathlib and CSLib

- **Mathlib** (copy of 18 December 2026, `58f6e1a`): no NP, no SAT in NP, no theorem of Cook and Levin.
- [Pull request 8931](https://github.com/leanprover-community/mathlib4/pull/8931) (2023, closed) defines P, NP and NP-complete.
- [Pull request 47687](https://github.com/leanprover-community/mathlib4/pull/47687) (22 December 2026, closed) defines P and NP for `FinTM2` and shows that P lies in NP. Its text does not name SAT.
- Open pull requests [44441](https://github.com/leanprover-community/mathlib4/pull/44441) and [47216](https://github.com/leanprover-community/mathlib4/pull/47216) show that such machines compose in polynomial time.
- We searched titles and texts of pull requests for seven wordings. We read the text of 47687, and only the titles of 44441 and 47216. We did not read the changes themselves.
- **CSLib** (`2fd7d77`): none found. [Pull request 400](https://github.com/leanprover/cslib/pull/400) (closed) defines P, NP and PSPACE.

## Other proof assistants

- **HOL4:** we read the list of all file names. There are Turing machines, and a folder on simple complexity. No file name points to SAT in NP or to Cook and Levin. We did not search inside the files.
- **ACL2:** the same, for the list of its library. No file name points to the work of 2004.
- **Metamath** (`set.mm`, `633dcff`): the words "NP-complete", "Cook-Levin" and "polynomial time" do not occur.
- **Mizar and HOL Light:** no new search. The earlier one (`np-complete-fast-prior-art.md`) did not find the word "NP-complete".
- **Agda:** `desi-ivanov/agda-kp-np` (`4940e40`) is about the knapsack problem and is marked as unfinished. We found nothing for SAT in NP, by GitHub's list of projects and by web search only.

## What we could not open

- The ACL2 paper of 2004: three addresses, no answer.
- The paper of Gäher and Kunze (ITP 2021): two addresses, no answer. We read their source instead.
- The files `Reducing.thy` and `Reduction_TM.thy` of the Isabelle entry: the server was too busy.
- [hexagonmath.org 2610.00152](https://hexagonmath.org/2610.00152v1), a text on AEjonanonymous/Cook-Levin-Lean: no answer.
- GitHub's search of all code needs an account. So a project whose title and summary do not name the subject can be missed.
- open-goat/pequalnp-proofs has 121,450 Lean files. We copied it and **did not search it**.
- The Palomar registry and prove2.me: not opened. A web search shows a page for this theorem on prove2.me as an open task.

## How we searched

- **Copies:** 53 repositories, all of them current copies. A small program listed each theorem with SAT or CNF and a word for NP in its header. Then we read the hits by hand. A statement in other words can be missed.
- **GitHub, by project name and summary:** cook-levin, np-complete lean, np-completeness lean4, p-vs-np lean, pnp lean, SAT NP lean4 turing, SAT in NP lean, NP verifier lean4, and the same subject with coq, rocq, agda, isabelle, hol4 and mizar. For "p-vs-np lean" we saw 40 of 129.
- **Web:** "SAT in NP", "satisfiability NP membership formalized", "Cook-Levin formal proof", "NP-completeness Lean 4", "TM2 polynomial time SAT", and arXiv in the same words.

## What is ours, and whom to credit

- The theorem is a textbook fact. Our part is a proof on the definitions of this site, with our own way to write a formula in bits.
- The page should credit at least Gäher and Kunze (Rocq), Balbach (Isabelle), and the Lean projects with Mathlib's machines.
- Gamboa and Cowles (ACL2) belong in the credit for Cook and Levin. Do not credit them for SAT in NP before someone has read the paper.

> Prior art (search of 28 December 2026, `research/lean/sat-in-np-prior-art.md`): known, and formalized before us in Rocq
> (Lennard Gäher and Fabian Kunze, `sat_NP`), in Isabelle (Frank J. Balbach, `SAT_in_NP`, 2023), and in at least 14 Lean projects,
> eight of them with Mathlib's stack machines, for example `sat_mem_NP` in mcmorrod-web/lean-complexity-theory.
