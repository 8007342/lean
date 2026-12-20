# Plan: towards a second machine-checked proof of Navier-Stokes (C)/(D) and of the Riemann Hypothesis

Status: research and planning, 2026-12-20. Nothing here is built, cloned or run. It extends
`plan/roadmap.md` and `research/lean/millennium-formalisation-status.md` ("the status file").

## How to read this

- **[O]** I opened the source on 2026-12-20. **[W]** Wikipedia said it; I opened Wikipedia, not its source.
- **[L]** A name search of Mathlib v4.37.1 in `lean/.lake/packages/mathlib`. "Not found" is not proof of absence.
- **[J]** This repository's own files. **[M]** Measured on this workstation today (`df`, `free`, `nproc`, `wc`).
- **[S]** Seen only in a search summary, per the status file. **Inf** = my inference. **Unverified** = not checked.
- I built nothing, so "proved" always means "the named source says so".

Sources, cited below by short name:

| Short name | URL |
|---|---|
| NS-Lean | <https://github.com/openai/NavierStokesAndEuler> (README, `lakefile.toml`, `ComparatorChallenges/README.md`, file tree) |
| NS-post | <https://openai.com/index/navier-stokes-solution/> |
| NS-HOL | <https://github.com/hol-light-family/Navier_Stokes> (README, `doc/REPORT.md`, `doc/PAPER_NOTES.md`) |
| RH-blog | <https://leanprover-community.github.io/blog/posts/riemann-hypothesis/> |
| RH-comm | <https://github.com/leanprover-community/riemann-hypothesis> (README, `GUIDE.md`, `lean-toolchain`, file tree) |
| RH-short | <https://github.com/lsernau/grh-lean> (README, `grh-compact/README.md`, file tree) |
| RH-orig | <https://github.com/homeowmorphism/riemann-hypothesis-original> (README) |
| W-RH, W-NS | <https://en.wikipedia.org/wiki/Alp%C3%B6ge%27s_proof_of_the_Riemann_hypothesis>, <https://en.wikipedia.org/wiki/Navier%E2%80%93Stokes_existence_and_smoothness> |
| Zoo | <https://github.com/lean-dojo/BlowupZoo> (README) |

## 0. Findings that change the brief

| # | Finding | Source |
|---|---|---|
| F1 | A second proof of (C) and (D) **in another proof assistant already exists**: HOL Light, about 351,000 lines, 11,340 theorems, made in October 2026 "with Claude ... through Claude Code, as a multi-agent project directed by its initiator". It follows the paper, used the Lean "as a guide where the paper is terse", and was re-checked by an independent C checker | NS-HOL [O] |
| F2 | The Riemann proof has **already been shortened** from about 17 million lines to about 300,000 ("readable") and about 76,000 ("compact") by a team at Anthropic, five days after release. The community repository works on the readable edition | RH-blog, RH-short, RH-comm [O] |
| F3 | **No written proof of RH exists.** RH-short: "no paper comes with it" and "No mathematician has read it through". The only source for the argument is Lean code, plus third-party reading guides | RH-short [O]; W-RH [W] |
| F4 | The RH argument is not classical analytic number theory. Its library proves parts of class field theory, l-adic and Hodge cohomology, Galois representations of eigenforms, p-adic Hodge theory, Shimura varieties, the Siegel-Weil formula and discrete series | RH-comm `GUIDE.md` and tree [O] |
| F5 | The NS discovery reportedly took about 88 hours, a group "on the order of 10,000 concurrent agents" and about 130 billion output tokens; the Lean formalisation took 17 more hours | NS-post [O] |
| F6 | The compact RH edition builds in "one to two hours on 12 cores" with 24 GB. Its Comparator run needs "64 GB of memory and a few hours". This workstation has 62 GB | RH-short [O]; [M] |
| F7 | An earlier, unaided attempt on RH (60 agents, 31 million output tokens, 650 ideas) failed | W-RH [W] |

**Consequence (Inf).** Neither target can be a first, and for NS "a different proof assistant" is taken
too. What is still open is narrower: a Lean formalisation written from the NS *paper* without the
existing Lean, and for RH independent checking, shrinking and explanation. Both are real, and both are
smaller claims than "a second proof".

## 1. What "independent" should mean

| Kind | Worth to mathematics (Inf) | Navier-Stokes | Riemann |
|---|---|---|---|
| **A. Different proof idea** | Highest: new understanding, and it rules out one shared wrong idea | Not realistic. Finding one took 130 billion output tokens (F5). The force route is also argued not to reach zero force [W, W-NS] | Not realistic. F7; the successful route took a specialist six weeks with an unreleased model [W, W-RH] |
| **B. Same idea, new formalisation from the written proof, existing code unseen** | High: tests whether the *paper* is right, which the critics of NS-Lean dispute [S] (arXiv 2610.08144) | **Realistic and the recommended aim.** NS-HOL did this in HOL Light; a Lean one written from the 166-page paper alone does not exist to my knowledge (Unverified) | **Impossible as stated**: there is no written proof (F3). Any reformalisation reads the Lean, so it is a rewrite, not an independent proof |
| **C. Agents that never saw the proof** | Shows the result is re-findable. Only worth something combined with A or B | Enforceable by sandbox: no network, repository absent. Training exposure cannot be ruled out [J, journal README] | Same, and pointless without a written proof to work from |
| **D. Different proof assistant** | Guards against a kernel or library fault | Done (F1) | Not done to my knowledge (Unverified). Would need Mathlib-scale number theory in the other system: not realistic here |
| **E. Independent rebuild and re-check** | Low per repetition ("dozens of people" did it for RH [O, RH-blog]); RH-comm says it is "not looking for claims about your own machine's builds" [O] | Realistic. Value is to us: it proves the platform can hold a proof this size | Realistic for the compact edition (F6) |
| **F. Shorter, clearer, better-stated versions of the existing proof** | High while no human has read the proof through (F3) | Open: I found no compact NS edition (Unverified) | Crowded but unfinished: RH-comm asks for exactly this [O] |

On C: the model writing this plan reports a knowledge cutoff of June 2026, before both releases. The
cutoffs of the prover tiers in our run (`haiku`, `sonnet`) and of local provers are **unverified**, and
Goedel-Prover-V3 dates from December 2026 [J, `research/lean/local-models-and-retrieval.md`].

**Recommended meaning.** NS: kind B in Lean, then F. RH: kinds E and F only; say plainly that we are
not attempting an independent proof.

## 2. The existing proofs

### 2.1 Navier-Stokes (C) and (D)

| Item | NS-Lean | NS-HOL |
|---|---|---|
| Size | `NavierStokes/`: 816 files, 429,279 lines; the closure of (C)+(D) is 609 files, 382,514 lines (counted by NS-HOL `doc/REPORT.md` section 7 [O]). File tree: 22.8 MB of Lean there, plus 1,839 files (10.9 MB) for Euler [O, tree] | `src/`: 173 files, 351,491 lines, 11,340 theorems [O] |
| Depends on | Lean 4.34.0-rc2, Mathlib `v4.34.0-rc2`, Comparator [O, `lakefile.toml`] | HOL Light commit `2828953`, OCaml 4.14.1, its Multivariate library [O] |
| Licence | Apache-2.0 [O, GitHub API] | **None detected** by the GitHub API [O]. Ask before reusing anything |
| Checking | Comparator with `landrun`, `lean4export`, `nanoda_bin`; only `propext`, `Quot.sound`, `Classical.choice` [O] | Three standard axioms; HOLTrace replay of 163,816,060 inferences [O] |
| Rebuild cost | **Not stated** in the README. Inf: similar to the 300,000-line RH edition (1-2 h on 12 cores, 24 GB), so feasible here; measure it at gate 1 | 91.4 CPU-minutes on one core, peak 7.4 GiB. The HOLTrace steps peak at 89 GiB and do not fit here [O] |

Main parts, as NS-HOL `doc/REPORT.md` section 3 lays out the paper's chain [O]:

| Part | Content | HOL lines |
|---|---|---|
| Theorem 4.6, Appendices A-C | The leading profiles | 112,789 |
| Proposition 5.5 | The realized base field | 36,753 |
| Sections 6-9 | Labels, pulses, mean momentum, the correction cycle; gives Theorem 3.1 (the local field near the singular point) | 155,052 |
| Lemma 10.5 | Comparison with unrestricted pressure on R^3; gives (C) | 19,232 |
| Section 10 and the rest | Cutoffs, limits at t = 1, force extension, energy, viscosity scaling, periodisation and periodic uniqueness; gives Theorem 1.1 and (D) | 27,665 |

The construction runs backwards: choose smooth u and p that blow up at t = 1, define the force as the
residual, show the force extends smoothly, then show no other smooth solution of bounded energy exists
[W, W-NS, citing the paper's Lemmas 10.2-10.3]. NS-HOL found "no mathematical error" in the paper and 16
gaps, each handled [O, `doc/REPORT.md` sections 0 and 5].

### 2.2 Riemann Hypothesis

| Item | Original | Readable (RH-comm `main`) | Compact |
|---|---|---|---|
| Size | About 17 million lines [O, RH-blog]; 175,187 modules [W, W-RH]; 239 MB source archive [O, RH-orig] | About 306,000 lines of code, 490,000 in all; `src/Lib` 498 files, `src/New` 307 files [O] | About 76,000 lines of code; `src/Lib` 573 files, `src/New` 219 files [O] |
| Toolchain | Lean v4.33.1 [O, RH-orig] | Lean v4.37.0, a pinned Mathlib commit, Tau Ceti, literature-links [O, `lake-manifest.json`] | Lean v4.35.0, Mathlib commit `56a00585` [O] |
| Licence | **None**; mirrored "for verification only" [O, RH-orig] | Apache-2.0 [O] | Apache-2.0, Copyright Anthropic [O] |
| Rebuild here? | From cache: 105 GB of disk, feasible (333 GB free [M]). From source: "hours on a large machine" and "around 1 TB of temporary files" [O]: **not feasible**. One report: about an hour on 1,000-1,500 cores [W] | Inf: 1-2 h, as for the edition it copies | 1-2 h on 12 cores, 24 GB: feasible. Comparator: 64 GB: **2 GB over** (F6) |

What is proved: Mathlib's `RiemannHypothesis`, the same spelled out, and three statements of GRH for
Dirichlet L-functions [O, RH-comm]. Shape, from `GUIDE.md` [O]: a reduction to a one-sided bound on a
prime sum; an upper bound from a chain of theta lifts between definite unitary groups with a seesaw
identity; a spanning theorem from a second moment; a lower bound from a determinant, congruences, Galois
representations and Selmer groups. An early milestone is described as a descendant of Stepanov's proof
of the Riemann hypothesis for curves [W, W-RH]. The library proves background "often in a weaker form
that suffices here and with its own definitions" [O, `GUIDE.md`], so it is not a reusable library as
it stands (Inf).

Note on this machine [M]: the project tree is a 1.5 GB tmpfs; every rebuild must live on the cache volume.

## 3. Mathematics needed first

### 3.1 Navier-Stokes, route B

| Needed | Used for | Mathlib v4.37.1 [L] |
|---|---|---|
| Smooth calculus: `ContDiff`, bump functions, Faa di Bruno, parametric integrals | Everything | Present (`Calculus/ContDiff/`, `BumpFunction/`, `ParametricIntegral.lean`) |
| Divergence theorem, Fubini, polar coordinates | Energy identities, cylindrical profiles | Present (`DivergenceTheorem.lean`, `PolarCoord.lean`). Cylindrical coordinates: not found |
| Divergence and curl of a vector field | Statements | `def divergence`: not found; `curl`: not found. Laplacian present |
| The Clay statements (C), (D) | Target | Not in Mathlib; in formal-conjectures [J, status file 3.3] |
| Gronwall, Picard-Lindelof | Uniqueness, profile ODEs | Present (`ODE/`) |
| Sobolev inequality, giving the L^6 bound by the gradient on R^3 | Lemma 10.5 (the NS-HOL route) | General Gagliardo-Nirenberg-Sobolev present (`eLpNorm_le_eLpNorm_fderiv`); the R^3 case must be derived |
| Loomis-Whitney inequality | Lemma 10.5 (the NS-HOL route) | Name not found |
| Newtonian potential, regularised kernels | Pressure | Not found |
| Liouville for harmonic functions on R^n | Pressure identity | Complex plane only (`Complex/Harmonic/Liouville.lean`) |
| Riesz transforms on Schwartz functions (the NS-Lean route) | Lemma 10.5 | `SchwartzMap` and Fourier multipliers present; Riesz transform not found |
| Periodic functions on the 3-torus, periodisation | (D) | `UnitAddTorus` and multi-dimensional Fourier series present; periodisation of a compactly supported field: not found |
| Power series in a parameter, holomorphic dependence | Appendix B (the NS-HOL route) | `AnalyticOnNhd` present |
| Heat equation, radial form | Theorem 3.1's last clause | Heat kernel: not found |
| Smooth extension past t = 1 from uniform limits of all derivatives | Lemma 10.3 | Not found (Borel's lemma, Whitney extension: not found) |

Inf: the missing items are few and classical. The bulk, about 300,000 lines in both existing versions,
is the paper's own construction, which no library will supply.

### 3.2 Riemann Hypothesis

| Needed | Mathlib v4.37.1 [L] |
|---|---|
| Zeta: statement, functional equation, Euler product, non-vanishing on Re s >= 1, discreteness of zeros, Hardy's Z | Present (`NumberTheory/LSeries/`) |
| Dirichlet L-functions, non-vanishing, primes in progressions, the prime number theorem with o(x), Wiener-Ikehara | Present (`WeakPNT.lean`, `PrimesInAP.lean`) |
| Jensen's formula, Borel-Caratheodory, Phragmen-Lindelof, three-lines, value distribution | Present |
| Zero-free region, zero counting N(T), Hadamard product for xi, explicit formula, Perron | Not found in Mathlib. Zero-free region exists elsewhere (section 7) |
| Polya-Vinogradov, large sieve | Not found. Selberg sieve set-up present |
| Modular forms, Eisenstein series, Jacobi theta, Hecke ring (definitions), Bessel J | Present, partly |
| Adeles, Hecke characters and their L-functions (definition), class number, Dirichlet units, Dedekind zeta | Present |
| **Class field theory, Artin reciprocity** | Not found |
| **Galois representations of eigenforms**, Frobenius elements | Frobenius present; representations not found |
| **l-adic cohomology** | Definition only (`ElladicCohomology.lean`, 89 lines) |
| **p-adic Hodge theory, crystalline comparison** | Witt vectors, divided powers, B_dR, Fontaine's theta present; the theory not found |
| **Weil representation, theta correspondence, seesaw, Siegel-Weil** | Not found |
| **Shimura varieties, automorphic forms on unitary groups, discrete series** | Not found |
| Selmer groups, formal groups, Siegel's lemma, Haar measure | Present in basic form |
| Riemann hypothesis for curves, Hasse bound, Riemann-Roch | Not found in Mathlib. A repository claims the first (section 7) |

Inf: the bold rows are each a multi-year Mathlib programme by ordinary standards. RH-short supplies
weak, private versions of them in 573 files. That is why route B does not exist for RH.

## 4. Scale estimate

**What we have measured [J, `lean/journal/erdos-1084/`; M].** One easy theorem: 6 agents, 265,403 tokens,
97 s planning and 138 s of prover time, 5 lemmas, 308 lines of proof. So about 53,000 tokens and 47
agent-seconds per accepted lemma, 44 lines per lemma file, about 860 tokens per line.

**Navier-Stokes, route B, all of it (Inf throughout).**

| Quantity | Floor from our run | Multiplier and why | Range |
|---|---|---|---|
| Lines | n/a | NS-HOL 351,000; NS-Lean closure 383,000; RH shrank 4x from readable to compact | 100,000 to 500,000 |
| Lemmas | n/a | NS-HOL has 11,340 theorems, 31 lines each, close to our 44 | 5,000 to 15,000 |
| Tokens | 11,340 x 53,000 = 0.6 billion | x2 to x50 for failed attempts, replanning, harder lemmas, long context | **1 to 30 billion** |
| Agent-hours | 11,340 x 47 s = 150 | x10 to x100: research-level lemmas take minutes to hours, not 28 s | **1,500 to 15,000** |
| Lean check time | 11,340 x 3 compiles x about 45 s / 4 at once = about 110 h | x3 to x20; the 45 s per compile is a guess, not a measurement | 2 weeks to 3 months of continuous checking on this workstation |
| Calendar | n/a | NS-HOL took about one month with the Lean as a guide (F1); we have no guide by choice, and one operator | **6 to 24 months**; to gate 5 (conditional (D)), 2 to 4 months |

**Riemann.** Route A or B: no estimate is honest. The only data are a failure at 31 million output
tokens (F7) and a success whose cost is unpublished. Routes E and F: gate 1 costs hours; a rewrite of one
`Lib` folder (40 to 60 files, 1.5 to 2 MB of Lean [O, tree]) is Inf 2 to 8 weeks.

**Why extrapolating from one run is weak.**

- The theorem was easy, and every lemma was proved at first assignment [J]. Failure rate, the main cost
  driver, was observed as zero.
- About 41,000 tokens per prover look like fixed overhead [J]; per-line cost at scale is unknown.
- No single-agent baseline exists [J]; the coordinator's tokens were not counted [J].
- Planning took 97 s for 5 lemmas. Planning a 166-page paper is a different activity.
- The lemmas were independent. Real developments have deep import chains and rebuild costs.

**Measurements that would tighten it.** (1) Tokens, seconds and compile attempts per accepted lemma on 30
or more lemmas of mixed difficulty, including failures. (2) The same with a single agent. (3) Seconds
per `lake build` of one file importing Mathlib, cold and warm, at 1, 2, 4 and 8 at once. (4) Accepted
lines per week sustained over two weeks. (5) The subscription's real token ceiling per week. (6) Lemmas
per hour as machines are added. Gates 2, 4 and 6 produce these.

## 5. Staged programme

Each gate is checked by `scripts/check_proofs.lua` (three standard axioms, statement locked) [J] and
journaled like `erdos-1084`. Gates 1 and 2 fit in two weeks on this workstation (Inf).

| # | Gate | Pass test | Worth keeping if we stop | Stop or change course if |
|---|---|---|---|---|
| **1** | **Rebuild and check what exists** (week 1). Build RH compact and NS-Lean from their caches on the cache volume, through `queue.submit`; print axioms; record wall time, peak memory, disk | Both builds end clean; the five RH theorems and the two NS theorems show only the three axioms; a table of time, memory and disk exists | We know whether this platform can hold a proof of this size; a reproducible recipe | Either build needs more than 62 GB or 48 h: move all rebuilds to a fleet machine before any other gate. Comparator for RH is expected to fail on memory (F6): record it, do not fight it |
| **2** | **Ladder and cost model** (weeks 1-2). Rungs 1, 2, 4, 5 of the status file's ladder [J]: (C) and (D) stated, with zero-solution and vacuity tests; scaling; the trilinear cancellation; Ladyzhenskaya in 2D. Run each with roles and with one agent, equal token budget | At least 3 of 4 kernel-checked; measurements (1) to (3) of section 4 recorded for 30 or more lemmas | Four board problems proved; the first real cost figures | Roles do not prove more, or the same faster, than one agent: drop the many-agent design (runtime design 15.5 [J]) and replan. Tokens per lemma above 500,000: section 4's upper range is too low; re-estimate before gate 4 |
| **3** | **Statement fidelity** (weeks 3-5). An agent that has seen no formal statement writes (C) and (D) from Fefferman's text; prove it equivalent to the formal-conjectures statement and to NS-Lean's challenge file. NS-HOL did this in HOL Light [O] | Three equivalences kernel-checked, or a precise, checked difference | A Lean audit of the statement everyone relies on; publishable either way | The statements are **not** equivalent: stop the programme and report; that outranks everything else |
| **4** | **Analysis toolkit** (weeks 4-10). Section 7's items 5 to 9: Sobolev L^6 on R^3, Loomis-Whitney, Liouville on R^n, smooth extension past t = 1, periodisation | 4 of 5 proved; sustained accepted lines per week measured | Five Mathlib-shaped results, each a possible contribution | Under 1,500 accepted lines per week after tuning: the full route is over 4 years (Inf, 350,000 / 1,500): stop at gate 5 |
| **5** | **Endgame, conditional.** State Theorem 3.1 as a hypothesis and prove (D) from it: Section 10 with periodic uniqueness. Sandbox: no network, NS-Lean and NS-HOL absent from disk | `theorem_3_1_statement -> ClayD` checked; no `sorry`; statement of Theorem 3.1 reviewed by a person | A paper-faithful Lean proof of about 8% of the argument by HOL line count (Inf from 2.1) | The paper's Section 10 cannot be followed without consulting the existing code: route B is not available to us; switch NS to route F |
| **6** | **Fleet scaling.** Run gate 5's remaining lemmas, or gate 7's first, across the operator's other computers, git carrying the work (runtime design 15.3 [J]) | Lemmas per hour with 4 machines at least 2.5 times one machine | A measured scaling curve for the platform; the framework is shareable | Under 1.5 times: more machines only wait. Fix hand-off and checking before spending more |
| **7** | **(C), conditional.** Lemma 10.5 by the real-variable route, then (C) from Theorem 3.1 | `theorem_3_1_statement -> ClayC` checked | Both Clay alternatives reduced to one stated theorem, in Lean, from the paper | Gate 7 takes more than twice gate 5 per line: the estimate for gate 8 doubles; ask the operator before starting it |
| **8** | **Theorem 3.1.** Theorem 4.6 with its appendices, Proposition 5.5, Sections 6-9: about 87% of the HOL line count (Inf from 2.1) | Each of the three parts checked behind its own stated interface, then joined | Each part alone is a checked chapter of the paper | Any part stalls for 6 weeks with no accepted lemma: publish the conditional results and stop |
| **9** | **Unconditional (C) and (D)**, through `lake comparator` against the formal-conjectures statement, then a compact edition | Comparator accepts; only the three axioms | A second Lean proof, written from the paper | Outward steps (registry, pull requests, announcements) need the operator [J, `CLAUDE.md` 4] |

**Riemann track.** It shares gates 1, 2 and 6 and then stays at section 6: no gate aims at an
independent proof. Revisit only if a written proof is published.

## 6. Cheaper contributions of real value

| Contribution | Why it is real | Cost (Inf) | Caveat |
|---|---|---|---|
| **Port NS-Lean from Lean 4.34.0-rc2 to a current Mathlib** | The repository was last pushed on 2026-09-10 [O, GitHub API]; an unmaintained proof rots | 2 to 6 weeks | Check first that no fork has done it (Unverified) |
| **A compact and a readable NS edition** | RH got both within five days (F2); for NS I found neither (Unverified). NS-HOL counts Lemma 10.5 at 12,982 Lean lines against about 2.5 pages of the paper [O] | Months | Derived work under Apache-2.0: keep notices |
| **Statement audit in Lean** (gate 3) | Statement faults were found and repaired in 2026 in other repositories [J, status file 3.3] | 2 to 3 weeks | None |
| **Mathlib replacements in the RH library** | RH-comm wants to "rely on existing formalization projects when possible" [O]. Where `Lib` re-proves something Mathlib v4.37 has, such as primes in progressions [W lists it in the library; L present], swap it | Days per item | Pull requests need the operator; human-written text and AI disclosure for Mathlib [J] |
| **Dependency map of the compact RH proof** | Which `Lib` results are textbook, which are new, which are weakened forms; the import graph by folder | 1 to 2 weeks | Several reading guides exist already (rh-lean-roadmap, riemann-rev, Rubinstein's notes [O, GitHub search; W]): read them first and add only what is missing |
| **Consequences of RH as Lean theorems** | With `riemannHypothesis` available, classical conditional results become unconditional theorems, for example the prime-counting error bound | Weeks each | Whether this is already done: **unverified** |
| **Rebuild reports** (gate 1) | Low for the community, high for us | Days | RH-comm does not want them posted [O] |

## 7. Problems to add to the board now

"Public Lean proof" is as claimed by the named source; none was built here.

| # | Problem | Size (Inf) | Source | Public Lean proof? | Builds towards |
|---|---|---|---|---|---|
| 1 | u' = u^2, u(0) > 0 blows up exactly at 1/u(0) | A day | Status file, rung 3 | Yes: Zoo `PowerODE.blowup` [O] | NS: the simplest blowup; calibrates the prover on ODE lemmas |
| 2 | Scaling: if u solves unforced NS so does l u(lx, l^2 t); energy scales by l^(2-n) | 1-2 days | Status file, rung 2 | Partly: Zoo, for forces [J] | NS: viscosity scaling is a step of Section 10 [O, NS-HOL] |
| 3 | Zero datum, zero force: the zero field solves (C)'s equations; (C) is not vacuous | 1-2 days | Status file, rung 1 | Sanity theorems exist in HOL Light [O] | NS: gate 2, gate 3 |
| 4 | Trilinear cancellation: the integral of (u.grad)u.u vanishes for smooth, compactly supported, divergence-free u | About a week | Status file, rung 4 | Likely in PDEAtlas (Unverified) | NS: the energy identity behind every uniqueness proof |
| 5 | Sobolev on R^3: the L^6 norm is at most C times the L^2 norm of the gradient | 3-5 days | NS-HOL `doc/REPORT.md` 3.4 | General form in Mathlib [L] | NS: Lemma 10.5 |
| 6 | Ladyzhenskaya's inequality in 2D | About a week | Status file, rung 5 | Not checked | NS: why 2D is regular |
| 7 | Loomis-Whitney in 3D: a function bounded by a product of three two-variable functions | 1-2 weeks | Loomis and Whitney 1949; NS-HOL 3.4 | In HOL Light [O]; Lean: not found [L] | NS: Lemma 10.5 |
| 8 | Liouville: a bounded harmonic function on R^n is constant | 1-2 weeks | Classical; Mathlib has n = 2 [L] | Not found for R^n [L] | NS: the pressure identity |
| 9 | A function smooth on [0,1) whose derivatives all converge uniformly extends smoothly past 1 | 1-2 weeks | The paper's Lemma 10.3 [W] | Inside NS-Lean [O] | NS: force extension |
| 10 | Uniqueness of smooth periodic NS solutions with the same datum and force | 3-6 weeks | Classical; the paper's Corollary 10.6 | Inside NS-Lean (`PeriodicUniqueness.lean`) [O] | NS: gate 5 |
| 11 | Mertens' first theorem: the sum of (log p)/p for p <= x is log x + O(1) | 3-5 days | Mertens 1874 | Mathlib: not found [L]; elsewhere: Unverified | RH: Abel summation and Chebyshev bounds, both in Mathlib [L] |
| 12 | Polya-Vinogradov: a character sum is at most C sqrt(q) log q | 1-2 weeks | Polya 1918, Vinogradov 1918 | Mathlib: not found [L]; a version is in the RH library [W] | RH: a named input of the proof [W] |
| 13 | Zeros of zeta in a disc of radius 1 at height T number O(log T) | 2-3 weeks | Classical (Titchmarsh, ch. 9) | Mathlib: not found; Jensen's formula present [L] | RH: zero counting |
| 14 | The classical zero-free region of de la Vallee-Poussin | 3-6 weeks | de la Vallee-Poussin 1899 | Claimed: YinkaiYu/riemann-hypothesis-zero-free-region-lean4 [O, description only]. PrimeNumberTheoremAnd aims at the classical error term [O, README] | RH: the baseline every later result improves |
| 15 | Hasse bound for a family of curves by Stepanov's method | Several weeks | Stepanov 1969 | Claimed: math-inc/RiemannHypothesisCurves [O, description only] | RH: the proof's early milestone descends from Stepanov [W] |

Order (Inf): 1, 2, 3 this week; 4, 5, 6 and 11 next; then 7 to 9 and 12 to 13 as gate 4.

## 8. Risks

- **Leakage.** Route B's value rests on not reading NS-Lean. One agent with web access spoils it. Sandbox,
  and record in the journal what each agent could reach.
- **The paper is not a library.** NS-HOL found 16 gaps [O]. Filling a gap without the existing code is
  the hard part, and is where a blind agent will be tempted to look.
- **Fast-moving field.** Three of this plan's findings are under four weeks old. Re-check F1, F2 and
  section 6's "not found" lines before each gate.
- **Hardware.** Four Lean checks at once [J, runtime design 15.4]; 62 GB; one GPU. Lean checking, not
  tokens, may set the pace (section 4).

## 9. Questions only the operator can answer

1. Is "a Lean formalisation from the paper, existing Lean unseen" an acceptable meaning of "second,
   independent proof" for NS, given that HOL Light already has one (F1)?
2. Is "no independent proof; checking, shrinking and explaining only" acceptable for RH (F3, F4)?
3. What is the subscription's token ceiling per week, and may the programme use most of it for months?
   Section 4's range is 1 to 30 billion tokens.
4. Which fleet machines, with how much memory and disk? One with 96 GB or more would allow the RH
   Comparator run and four more Lean checks.
5. May gate 1 install HOL Light and OCaml, and place 105 GB of RH cache on the cache volume?
6. Who reviews statements? Gates 3 and 5 need a person to approve one exact statement each.
7. Outward steps: pull requests to RH-comm or Mathlib, a licence question to the NS-HOL authors, and
   any public claim all wait for you [J, `CLAUDE.md` 4].

## Not verified

- Any build, axiom report or Comparator run of any repository named here.
- The NS paper itself (cdn.openai.com not tried); its structure is taken from NS-HOL and Wikipedia.
- alpo.ge, arxiv.org, claymath.org, math.mit.edu: blocked, per the status file. The critiques of
  NS-Lean and of RH are **[S]** only.
- That no compact NS edition, no current-Mathlib port of NS-Lean and no Lean route-B formalisation
  exists: I searched GitHub by name only.
- NS-Lean's build time and memory; the 45 s per compile in section 4; every "Inf" range.
