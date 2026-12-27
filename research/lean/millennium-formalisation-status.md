---
id: lean/millennium-formalisation-status
claim: >
  On 2026-12-20 only the Poincare conjecture is officially solved for Clay's purposes, but
  machine-checked 2026 claims exist for Navier-Stokes (C) and (D), the Riemann hypothesis and the
  BSD rank statement, so this project should aim at understanding known theorems, not at a first proof.
applies_to: [problem-selection, roadmap, status-labels, navier-stokes]
tags: [millennium-problems, lean4, mathlib, navier-stokes, pde, formalisation]
sources:
  - url: https://github.com/google-deepmind/formal-conjectures/tree/main/FormalConjectures/Millennium
    kind: primary-report
    title: Formal Conjectures, Millennium folder (commit e688457)
    year: 2026
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-20
  - url: https://github.com/openai/NavierStokesAndEuler
    kind: primary-report
    title: Finite time blowup for Navier-Stokes and Euler equations (commit f9e8bc5)
    year: 2026
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-20
  - url: https://github.com/lean-dojo/LeanMillenniumPrizeProblems
    kind: primary-report
    title: Millennium Prize Problems in Lean 4 (commit 603053d), with a copy of the Clay PDFs
    year: 2026
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-20
  - url: https://leanprover-community.github.io/blog/posts/riemann-hypothesis
    kind: primary-report
    title: Lean verification of the Riemann Hypothesis (Lean FRO and Mathlib Initiative)
    year: 2026
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-20
  - url: https://en.wikipedia.org/wiki/Millennium_Prize_Problems
    kind: tertiary
    title: Millennium Prize Problems
    year: 2026
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-20
authority: primary
strength: contested
since: 2026-12-20
last_verified: 2026-12-27
status: current
origin: project
---
# Millennium problems: what is open, what is stated in Lean, and a ladder towards Navier-Stokes

## How to read this file

- **[O]** I opened the source itself on 2026-12-20.
- **[S]** I saw the claim only in a search-engine summary of the linked page, because the page was
  blocked. Treat it as a lead, not as evidence.
- **[L]** I searched the Mathlib v4.37.1 checkout in `lean/.lake/packages/mathlib`. "Not found" means
  a name search found nothing. It does not prove absence.
- **Inference** marks my own reasoning. I built no Lean project and ran no proof checker, so "proved
  in Lean" below always means "the named source says so".

This field moved very fast between September and December 2026. Re-check before citing.

## 0. Read again on 2026-12-27

This section is newer than the rest and wins where they differ. Everything in it was opened, unless it says otherwise.

- **Clay's site can be opened now.** Its pages mark Riemann, Birch and Swinnerton-Dyer and Navier-Stokes "Active", Yang-Mills,
  Hodge and P vs NP "Unsolved", and Poincare "Solved". The three conditions of the prize rules are as in section 2.
- **Clay's text of 2026-12-23** (<https://www.claymath.org/news/millennium-prize-problems-update-2/>) covers Riemann, Birch and
  Swinnerton-Dyer, and Navier-Stokes. The older address without "-2" leads to the same page. Wikipedia dates an earlier version
  to 2026-12-04; we did not see that version.
- **Birch and Swinnerton-Dyer, 2026-12-19.** The abstract of OpenAI's paper claims `rank E(Q) = ord_{s=1} L(E,s)` for every
  elliptic curve over Q, and not the leading coefficient. In Lean: `WeierstrassCurve.Affine.Rat.weakBSD`
  (`lean/ComparatorChallenges/BSD.lean`, adapted from formal-conjectures; the proof is in `lean/OAI/NumberTheory/BSD/WeakBSD.lean`).
  The Comparator file permits `propext`, `Classical.choice` and `Quot.sound`. We read the statement and built nothing.
- **Birch and Swinnerton-Dyer, 2026-12-25.** OpenAI claims the full formula for abelian varieties over number fields
  (<https://github.com/openai/math/blob/main/lean/docs/387.md>); over Q in Lean: `strongBSD` (`FCStrongBSD.lean`). No outside check found.
- **Riemann.** arXiv 2611.37492 (Eryk Schiller, 2026-11-27), abstract only: an always-true predicate does not by itself invalidate a
  kernel-checked theorem; the paper "is not a certification of the claimed proof".
- **VP and VNP.** OpenAI (2026-11-23) and Anthropic each claim that they differ. Neither is about P vs NP.
- **Without change:** formal-conjectures (weak and strong BSD and P vs NP "research open"; no Hodge or Yang-Mills file), the vacuity test for
  Hodge, the Yang-Mills archive and its rewrite, the unforced Navier-Stokes package (no commit after 2026-11-20, no certificate).
- **Could not be opened** (connection reset): math.mit.edu, jackmccarthy.org, math.uwaterloo.ca, alpo.ge, kitp.ucsb.edu.

## 1. Summary

| Problem | Clay status | 2026 claims | Accepted? | Faithful Lean 4 statement? |
|---|---|---|---|---|
| Poincare | Solved, prize offered 2010 and declined | Lean formalisations of the known proof | Yes | Yes |
| Navier-Stokes | Not awarded | Forced blowup, (C) and (D), with Lean proof; unforced blowup, incomplete artifact | (C)/(D): machine-checked, no prize. Unforced: not verified | Yes |
| Riemann | Not awarded | Full Lean proof, certified by the Lean FRO and Mathlib Initiative | Formally checked; human understanding pending | Yes, in Mathlib |
| Birch and Swinnerton-Dyer | Not awarded | Rank statement with Lean proof, published 2026-12-19 | One day old; unreviewed | Yes |
| Yang-Mills | Not awarded | Existence part only, with Lean proof | Mass gap still open | None found that is faithful |
| Hodge | Not awarded | Special cases only | Open | None found for the full conjecture |
| P vs NP | Not awarded | None credible found | Open | Yes |

Sources: the sections below. Wikipedia says the Poincare conjecture is the only problem officially
declared solved **[O]** (<https://en.wikipedia.org/wiki/Millennium_Prize_Problems>). I could not
open Clay's own pages. Search summaries say Clay still labels Navier-Stokes and Riemann "Active"
**[S]** (<https://mathworld.wolfram.com/MillenniumPrizeProblems.html>,
<https://www.neoteo.com/en/lean-fro-and-mathlib-certify-the-riemann-hypothesis-proof>).

**Three different questions (inference).** Keep them apart on the board:

1. Does a kernel accept a proof of this formal statement?
2. Does the formal statement say what Clay's text says?
3. Has the community, and then Clay, accepted the result?

## 2. Clay prize rules

- Clay takes no direct submissions. A solution must be published in a qualifying outlet, at least two
  years must pass, and it must gain general acceptance in the mathematical community **[O]** for
  Wikipedia's account, citing <https://www.claymath.org/millennium-problems/rules/>
  (<https://en.wikipedia.org/wiki/Millennium_Prize_Problems>).
- The rules were revised in 2018, and Clay alone decides what counts as a qualifying outlet **[S]**
  (<https://www.claymath.org/wp-content/uploads/2022/03/millennium_prize_rules_0.pdf>).
- How counterexamples are treated: **unverified**. Read the rules PDF.
- Inference: a Lean proof does not by itself start the clock. Publication does. No 2026 claim can
  satisfy a two-year wait before late 2028.

## 3. Navier-Stokes

### 3.1 The official statement

I read Fefferman's text from the copy kept by LeanMillenniumPrizeProblems **[O]**
(<https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/main/Problems/NavierStokes/references/clay/navierstokes.pdf>;
original <https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf>). It asks for a proof
of **one** of four statements, all with viscosity nu > 0 and dimension 3:

| | Domain | Force | Claim |
|---|---|---|---|
| (A) | R^3 | zero | Every smooth, rapidly decaying, divergence-free datum has a smooth global solution of bounded energy |
| (B) | R^3/Z^3 | zero | The same for periodic data |
| (C) | R^3 | smooth, rapidly decaying, **allowed to be nonzero** | Some datum and force have no such solution |
| (D) | R^3/Z^3 | smooth, periodic, decaying in time | The same for periodic data |

- The errata add that the pressure must also be periodic.
- The text records as known: 2D global regularity (Ladyzhenskaya), 3D global solutions for small data,
  3D local-in-time solutions, Leray's weak solutions, and Caffarelli-Kohn-Nirenberg partial regularity.
- The text says uniqueness of weak solutions "is not known". Section 3.4 has newer claims.

### 3.2 Status on 2026-12-20

**Forced blowup, (C) and (D).**

- OpenAI published a paper and a Lean proof on 2026-09-08 and says it does not intend to claim the
  prize **[O]** (<https://openai.com/index/navier-stokes-solution/>).
- The repository states both alternatives for every positive viscosity. Its Comparator configuration
  permits only `propext`, `Quot.sound` and `Classical.choice` **[O]**
  (<https://github.com/openai/NavierStokesAndEuler>).
- formal-conjectures marks (C) and (D) "research solved", links that proof, and leaves (A) and (B)
  "research open" **[O]**
  (<https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Millennium/NavierStokes.lean>).
- A separate HOL Light development says it proves (C) and (D) with no hypotheses **[O]**
  (<https://github.com/hol-light-family/Navier_Stokes>). Inference: a second proof assistant is good
  evidence against a Lean kernel bug.
- Read on Clay's site on 2026-12-27: the text is of 2026-09-11 and names nobody (the later text dates it 2026-09-10). It is older than the unforced claim.
  A second text, of 2026-12-23, calls it a statement about "the excitement surrounding the claims" **[O]**
  (<https://www.claymath.org/news/millennium-prize-problems-update-2/>).
- Clay wrote that the problem "has apparently been settled", as quoted by Wikipedia **[O]**
  (<https://en.wikipedia.org/wiki/Millennium_Prize_Problems>; original blocked on 2026-12-20, open on 2026-12-27:
  <https://www.claymath.org/news/navier-stokes-announcement/>). No prize was awarded.

**Objections, and what they do and do not say.**

- Bastounis, Circelli and Hansen argue that the Lean proof is not a faithful translation of the
  *written* proof **[S]** (<https://arxiv.org/abs/2610.08144>). Inference: that concerns the paper's
  argument. It does not say the formal theorem is unproved.
- Constantin, Ignatova and Vicol argue the method does not extend to a real-analytic force, so not to
  zero force **[O]** for Wikipedia's account
  (<https://en.wikipedia.org/wiki/Navier%E2%80%93Stokes_existence_and_smoothness>; paper **[S]**
  <https://arxiv.org/abs/2609.20803>).
- There is a dispute over research credit (same Wikipedia page, **[O]**). It is not a mathematical matter.

**Unforced blowup, which would refute (A) and (B).**

- Alpoge and Buckmaster posted a 79-page paper and a Lean package on 2026-11-20 **[O]**
  (<https://github.com/tristanbuckmaster/navier-stokes>).
- Their README says the certificate the proof depends on is not in the repository, that it was checked
  by interval arithmetic outside Lean, and that the patched package "was not rebuilt" **[O]** (same URL).
- BlowupZoo, which ported the package, says "the claim is not checked" and counts it as "proved in Lean
  from a certificate that is not released yet" **[O]**
  (<https://github.com/lean-dojo/BlowupZoo/blob/main/NavierStokes/Unforced/README.md>).
- I found no report that the certificate has since been released.

**Verdict (inference).** The Clay problem as worded appears settled through (C) and (D), pending
publication and acceptance. The question most analysts care about, unforced regularity, is claimed
false but not verified. This project cannot be first on (C) or (D).

### 3.3 Lean statements and their fidelity

| Statement | Notes |
|---|---|
| [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Millennium/NavierStokes.lean) **[O]** | All four variants. Equations on closed time t >= 0 with a one-sided time derivative. Includes periodic pressure. **Best one to port** (Apache-2.0) |
| [LeanMillenniumPrizeProblems](https://github.com/lean-dojo/LeanMillenniumPrizeProblems) **[O]** | All four variants. Equations on open time t > 0. Its README history lists repaired faults: a vacuous domain loophole (April 2026) and the wrong smoothness order (September 2026) |
| [BlowupZoo](https://github.com/lean-dojo/BlowupZoo/blob/main/NavierStokes/README.md) **[O]** | (C) and (D), following OpenAI's statement files |

Two traps:

- **Never state "(A) or (B) or (C) or (D)" as one goal.** It is a classical tautology, and a compiled
  test proves it with no fluid dynamics **[O]**
  (<https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/main/Tests/NavierStokes/AggregateIsTrivial.lean>).
- **Junk values.** Lean's `fderiv` is zero where a function is not differentiable, so an equation means
  the PDE only together with smoothness hypotheses **[O]** (<https://github.com/lean-dojo/PDEAtlas>).

### 3.4 What exists in Lean

**In Mathlib v4.37.1 [L]** (browse: <https://github.com/leanprover-community/mathlib4/tree/v4.37.1/Mathlib/Analysis>)

| Topic | Present | Not found |
|---|---|---|
| Distributions | `Distribution/Distribution.lean`: D'(Omega, F), directional derivative, multiplication by smooth functions, injectivity of locally integrable functions. The file says it holds "very few mathematical statements" | Fréchet derivative as one object, structure theory |
| Tempered distributions | `Distribution/TemperedDistribution.lean`: derivative, Laplacian, Fourier transform | |
| Fourier transform | Inversion, L^2 isometry (`Fourier/LpSpace.lean`), multi-dimensional Fourier series (`Fourier/AddCircleMulti.lean`) | |
| Fourier multipliers | `Distribution/FourierMultiplier.lean`, for symbols of temperate growth | Singular symbols |
| Sobolev spaces | Bessel-potential H^{s,p} on the whole space (`Distribution/Sobolev.lean`, `FunctionalSpaces/BesselPotentialSpace.lean`); for s > n/2 the Fourier transform is L^1 | W^{k,p}(Omega) by weak derivatives, traces, extension, H^s product estimate |
| Inequalities | Gagliardo-Nirenberg-Sobolev for compactly supported C^1 functions (`FunctionalSpaces/SobolevInequality.lean`) | Rellich-Kondrachov, Aubin-Lions |
| Evolution | Picard-Lindelof, Gronwall (`ODE/`), Lax-Milgram | Heat semigroup, strongly continuous semigroups, Hille-Yosida |
| Fluids | Laplacian on functions | Divergence of a vector field, Leray projection, any Navier-Stokes content |

Inference: the Leray projection has symbol xi_i xi_j/|xi|^2, which is not smooth at 0. Mathlib's
multiplier API therefore does not apply to it directly. Define it on L^2 instead.

**Outside Mathlib [O]** (READMEs read; nothing built)

| Project | What it says it proves |
|---|---|
| [uda-lab/leray-hopf](https://github.com/uda-lab/leray-hopf) (Apache-2.0) | Global Leray-Hopf weak existence on the 3-torus and R^3, no force |
| [CaffarelliKohnNirenberg](https://github.com/scottnarmstrong/CaffarelliKohnNirenberg) | Partial regularity, plus existence of suitable Leray solutions |
| [PDEAtlas](https://github.com/lean-dojo/PDEAtlas) (mostly Apache-2.0, Lean v4.37.0) | Selected results across Evans chapters 2-12. Its tree has files for Sobolev spaces, Aubin-Lions, the heat equation, the Leray projection and incompressible energy identities |
| [BlowupZoo](https://github.com/lean-dojo/BlowupZoo) (Apache-2.0) | A ladder from u' = u^p to Leray-Hopf nonuniqueness, with Prodi-Serrin uniqueness |
| [rellich-kondrachov](https://github.com/abenenson/rellich-kondrachov) (Apache-2.0) | Compactness of H^1 into L^2, Euclidean and on compact manifolds |
| [torus-fourier-ns-lemmas](https://github.com/BenFrohman/torus-fourier-ns-lemmas) (Apache-2.0) | Sobolev product and Galerkin energy on the 3-torus; some results are conditional |
| [parabolic-basic-theory](https://github.com/willmfeldman/parabolic-basic-theory) (Apache-2.0) | Heat and semilinear heat equations |

- A paper formalises the Galerkin construction of 2D weak solutions on bounded domains **[S]**
  (<https://arxiv.org/abs/2609.33033>).
- I found **no** Lean proof of full 2D global regularity for smooth data, nor of Fujita-Kato local
  well-posedness. I did not search PDEAtlas declaration by declaration, so check there first.

### 3.5 Barriers and recent work

- **Supercriticality.** Tao built a smooth solution of an *averaged* 3D Navier-Stokes equation that
  blows up in finite time while keeping the energy identity. So a proof of regularity must use finer
  structure of the nonlinearity than harmonic-analysis estimates plus energy **[S]**
  (<https://arxiv.org/abs/1402.0290>, JAMS 29 (2016), 601-674).
- **Scaling (inference, elementary).** If u solves the unforced equation, so does
  l u(l x, l^2 t). Its L^2 energy scales by l^(2-n): unchanged in 2D, but tending to zero under zoom in
  3D. That is why energy controls 2D and not 3D. Milestone 2 formalises this.
- **Chen-Hou.** Computer-assisted blowup for 2D Boussinesq and 3D axisymmetric Euler *with boundary*:
  Part I analysis, Part II rigorous numerics **[S]** (<https://arxiv.org/abs/2210.07191>,
  <https://arxiv.org/abs/2305.05660>). In Lean the theorems are implications from stated bounds, and
  eleven numerical comparisons remain open **[O]** (<https://github.com/lean-dojo/BlowupZoo>).
- **Unstable singularities.** Google DeepMind, NYU and Stanford found unstable self-similar solutions
  with neural networks, for porous media and 3D Euler with boundary **[S]**
  (<https://arxiv.org/abs/2509.14185>). These are not Navier-Stokes results.
- **Unforced Euler blowup on R^3** has an OpenAI Lean proof **[O]**
  (<https://github.com/openai/NavierStokesAndEuler>).
- **Nonuniqueness.** BlowupZoo says it proves in Lean that one datum has infinitely many Leray-Hopf
  solutions without force, following Hou, Wang and Yang **[O]**
  (<https://github.com/lean-dojo/BlowupZoo/blob/main/NavierStokes/Nonuniqueness/README.md>).

## 4. The other six problems

### 4.1 Riemann hypothesis

- **Status.** Alpoge released a Lean proof on 2026-11-20. The Lean FRO and Mathlib Initiative "certify
  that both the statement and the proof" are correct, after builds by many people and checks by several
  independent kernels **[O]** (<https://leanprover-community.github.io/blog/posts/riemann-hypothesis>).
- Clay called it "a moment of enormous historic significance" and the route to human understanding
  "arduous", as quoted by Wikipedia **[O]** (<https://en.wikipedia.org/wiki/Millennium_Prize_Problems>).
- **Dissent.** At least one audit paper asks whether a trivially true predicate in the archive matters
  **[S]** (<https://arxiv.org/abs/2611.37492>). I did not resolve this.
- **Statement.** `RiemannHypothesis` is in Mathlib **[L]**
  (<https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/NumberTheory/LSeries/RiemannZeta.lean>).
  No fidelity issue found.
- **Clean-up effort:** <https://github.com/leanprover-community/riemann-hypothesis> **[O]**.

### 4.2 Birch and Swinnerton-Dyer

- **Status.** OpenAI published a proof of the rank statement over Q on 2026-12-19, with a Lean
  formalisation. The leading coefficient is left open in general **[O]**
  (<https://github.com/openai/math/blob/main/lean/docs/386.md>,
  <https://github.com/openai/math/blob/main/history.md>).
- Wikipedia reports that the Lean code compiled for two outside checkers, and that the written proof is
  not peer reviewed **[O]** (<https://en.wikipedia.org/wiki/Birch_and_Swinnerton-Dyer_conjecture>).
  Both checkers' pages were blocked. Treat this as a fresh claim.
- **Statement.** formal-conjectures has weak and strong forms, both still marked "open" at commit
  e688457 **[O]**
  (<https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Millennium/BSD.lean>).
  It asserts the analytic continuation rather than assuming it, which makes it stronger than a version
  that takes continuation as given.
- **Mathlib [L]:** elliptic curves and an `LFunction.lean` for them. Mordell-Weil over number fields:
  **unverified**.

### 4.3 Yang-Mills existence and mass gap

- **Status.** A public Lean archive constructs a 4D pure Yang-Mills theory and says a positive mass gap
  is "outside its scope" **[O]** (<https://github.com/yang-mills-group/OpenAI-YM-20261028>). Clay asks
  for both, so the problem is open.
- Wikipedia says a team led by David Gross verified the existence part **[O]**
  (<https://en.wikipedia.org/wiki/Yang%E2%80%93Mills_existence_and_mass_gap>). A coordinated rewrite says
  a full build, axiom audit and line-by-line audit are "still outstanding" **[O]**
  (<https://github.com/hairer/humanise-yang-mills>).
- **Statement.** LeanMillenniumPrizeProblems marks its version `statement_incomplete`: a
  two-dimensional toy model can satisfy it **[O]**
  (<https://github.com/lean-dojo/LeanMillenniumPrizeProblems>). formal-conjectures has no Yang-Mills file
  in its Millennium folder **[O]**.
- **Mathlib [L]:** no Wightman axioms or lattice gauge theory found.

### 4.4 Hodge conjecture

- **Status.** Open. OpenAI's collection has special cases, such as CM abelian varieties, not the full
  conjecture **[O]** (<https://github.com/openai/math>).
- **Statement.** The LeanMillenniumPrizeProblems version is **vacuously true**, shown by a compiled test
  contributed by Kevin Buzzard **[O]**
  (<https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/main/Tests/Hodge/StatementIsVacuous.lean>).
  formal-conjectures has no Hodge file in its Millennium folder **[O]**.
- **Missing from Mathlib**, per that README: analytic topology on X(C), a Hodge decomposition, the
  cycle-class map and the rational-complex comparison **[O]**. Singular homology is present **[L]**.

### 4.5 P versus NP

- **Status.** Open. I found no credible claim. An OpenAI preprint title claims VP and VNP differ, which is
  an algebraic analogue and not P vs NP **[O]** for the title only (<https://github.com/openai/math>).
- **Statement.** `P_ne_NP` **[O]**
  (<https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Millennium/PvsNP.lean>).
  In LeanMillenniumPrizeProblems an earlier certificate encoding put every language in NP; fixed
  September 2026 **[O]** (<https://github.com/lean-dojo/LeanMillenniumPrizeProblems>).
- **Mathlib [L]:** polynomial-time Turing machine definitions (`Computability/TuringMachine/Computable.lean`).
  No complexity classes P or NP found.

### 4.6 Poincare conjecture

- **Status.** Solved by Perelman. Clay awarded the prize in 2010 and he declined it **[O]**
  (<https://en.wikipedia.org/wiki/Millennium_Prize_Problems>).
- **Lean.** A repository says it proves the smooth and topological forms following Morgan and Tian, with a
  Comparator setup **[O]** (<https://github.com/frenzymath/PoincareConjecture>). formal-conjectures does not
  link a formal proof for dimension 3 **[O]**.
- **Statement.** Mathlib has `Geometry/Manifold/PoincareConjecture.lean` **[L]**. Ricci flow: not found **[L]**.
- Do not confuse this with the *smooth 4D* conjecture, for which OpenAI claims a counterexample, linked
  from formal-conjectures **[O]**
  (<https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Millennium/Poincare.lean>).

## 5. Ladder: 12 known theorems towards Navier-Stokes

Every item is a **known** theorem. Difficulty and effort are my estimates for one person comfortable with
Mathlib; they have not been tested. "Elsewhere" says where a proof seems to exist: read it, credit it, and
check its licence before reusing anything.

| # | Milestone | Difficulty | Missing from Mathlib | Elsewhere |
|---|---|---|---|---|
| 1 | **State it.** Port (A)-(D) and prove sanity lemmas: zero data has the zero solution; divergence is linear | Weekend | `divergence` | formal-conjectures |
| 2 | **Scaling.** If u solves unforced NS so does l u(lx, l^2 t), and its energy scales by l^(2-n) | Weekend | Nothing major | BlowupZoo, for forces |
| 3 | **Toy blowup.** u' = u^2 with u(0) > 0 blows up at 1/u(0); then gradient blowup for Burgers | Weekend, then 1-2 weeks | Method of characteristics | BlowupZoo |
| 4 | **Cancellation.** The integral of (u.grad)u . u is 0 for smooth, compactly supported, divergence-free u | About a week | Vector-calculus wrappers; integration by parts exists | PDEAtlas, likely |
| 5 | **Ladyzhenskaya's inequality in 2D.** \|\|u\|\|_4^2 <= C \|\|u\|\|_2 \|\|grad u\|\|_2 for C^1 compactly supported u | About a week | Little: apply the existing Sobolev inequality to \|u\|^2 | Not checked |
| 6 | **Heat semigroup.** Define by Fourier multiplier; prove semigroup law, L^2 contraction, smoothing | 2-4 weeks | Semigroup API | PDEAtlas, parabolic-basic-theory |
| 7 | **Leray projection** on L^2(R^3): orthogonal projection onto divergence-free fields, commuting with derivatives | 3-6 weeks | Singular multipliers, weak divergence on L^2 | PDEAtlas, leray-hopf |
| 8 | **Energy equality and uniqueness** for smooth solutions with stated decay (torus first) | 1-2 months | Differentiation of spatial integrals in this setting, pressure decay | PDEAtlas, in part |
| 9 | **Local well-posedness** for data in H^s, s > 5/2, by a fixed point | 3-6 months | H^s product estimate, Duhamel formula, Bochner-valued function spaces | None found |
| 10 | **Leray-Hopf existence** on the 3-torus, with the energy inequality | 4-8 months from scratch | Rellich, Aubin-Lions, Galerkin scheme | leray-hopf, CaffarelliKohnNirenberg |
| 11 | **2D global regularity** (Ladyzhenskaya): smooth periodic data give smooth global solutions | 6-12 months | Items 5-9 and higher regularity | None found for smooth data |
| 12 | **The barrier.** Tao's averaged-equation blowup | Research grade | Averaged bilinear operators, the delicate ODE system | None found |

**Order (inference).** Do 1, 2, 4 and 5 first. They are small, they teach the shape of the problem, and
together they explain why 2D works and 3D does not. Item 11 is the best large goal: it is the true 2D
version of (A) and (B), and I found no complete formalisation.

**Traps when stating these.**

- Item 8: Clay's solution class has smoothness and bounded energy but no decay of grad u or p. Do not assert
  the energy equality for that class without proving the decay.
- Item 10: "energy inequality" is not "energy equality". leray-hopf says so explicitly **[O]**
  (<https://github.com/uda-lab/leray-hopf>).
- Item 11 says nothing about 3D. Fefferman writes that the 2D result "gives no hint" about it.

## How it applies

- **Change the framing.** Say "understand and formalise the road to Navier-Stokes", not "solve it".
- **Separate proof status from acceptance (proposal).** The board's `proved` comes from `#print axioms`.
  It cannot express "formally proved elsewhere", "claimed" or "accepted by Clay". A second field could.
- **Port statements from formal-conjectures**, keeping the licence header and the commit hash.
- **Test every statement for vacuity.** The Hodge and P vs NP cases show that plausible statements can be
  trivially true.
- **Consider depending on PDEAtlas** (Lean v4.37.0) rather than rebuilding Sobolev theory. Its
  compatibility with this repo's v4.37.1 is untested.

## Not verified

- Any claymath.org page, including the rules, the status labels and the news posts.
- Any arXiv abstract. All arXiv claims here are **[S]**.
- Any build, axiom report or Comparator run of any repository named here.
- The Riemann dissent, the BSD checks, and whether the unforced certificate has been released.

**Hosts the proxy blocked** (connection reset): claymath.org, arxiv.org, export.arxiv.org, web.archive.org,
terrytao.wordpress.com, quantamagazine.org, nature.com, ams.org, annals.math.princeton.edu, deepmind.google,
lean-lang.org, math.mit.edu, alpo.ge, kitp.ucsb.edu, cims.nyu.edu, nacionale.com, jackmccarthy.org,
johndcook.com, npr.org, scientificamerican.com, palomar-registry.org, leanprover.zulipchat.com,
mathoverflow.net, zenodo.org.

## See also

- `research/web/math-rendering.md`
- `plan/roadmap.md`
