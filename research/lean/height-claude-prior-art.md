# Earlier formal proofs: flows that are the same at every height, 27 December 2026

By an AI model (a subagent of Claude). **Result: the theorem with friction was proved in Lean before us.** For viscosity 0 we found none.
We read sources and built nothing. Antigravity searched on its own; the two are compared at the end.

Our theorem: every smooth periodic start in space that does not depend on the third coordinate has a smooth periodic solution for all times, without
force, for every viscosity ν ≥ 0, and the solution does not depend on that coordinate either (`ns3d_same_height_global`).

## The find

[open-math-agents](https://github.com/lefttosolve2/open-math-agents) at `c4d0ce9` (27 December 2026), Apache-2.0,
`proofs/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H1.R1.H1.lean`, credited to longvvy, commit `b016b4789c` of 19 December 2026.
There is no `sorry` in the file. Its statement is `H1` in the file of the same name without the last `.H1`, under `reductions/`
(credited to leonidasbuechler, 2 December 2026):

```lean
∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
  (∀ x : ℝ³, ∀ s : ℝ, u₀ (x + s • EuclideanSpace.single ⟨2, by decide⟩ 1) = u₀ x) →
  ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 u₀ 0 v p
```

| | open-math-agents | Ours |
|---|---|---|
| Starts | smooth, periodic, the same at every height | the same |
| Definitions | those of Formal Conjectures | the same |
| Viscosity | 1. If w solves this from u₀/ν, then v(x,t) = ν w(x, νt) solves ours, for every ν > 0 (on paper) | every ν ≥ 0, with 0 |
| The solution stays the same at every height | used in the proof, not in the statement | in the statement |
| Proof | a local theory by waves and a bound for the speed; a bound for the speed lets the flow go on | the plane theorems, a maximum principle, a bound for the spin |

**The change of viscosity, checked by hand.** Let w solve the equations with viscosity 1 and pressure q, from the start u₀/ν. Put v(x,t) = ν w(x, νt) and
p(x,t) = ν² q(x, νt). Then ∂ₜv, (v·∇)v, νΔv and ∇p are each ν² times the same term for w, at the time νt. So v solves the equations with viscosity ν from u₀.
Space is not rescaled, so the period stays 1. This needs ν > 0.

## What this changes for other entries

- **`ns-plane-global`.** A flow in the plane that repeats is a flow of this kind, with no vertical part. So the find gives our theorem for the plane, for
  every ν > 0, after two short steps on paper. Our page said: "For flows that repeat we found no other Lean proof." That was wrong.
- **`ns-space-continuation`.** The file `….R2.H1.lean` (credited to erubboli, built on longvvy's) proves for every smooth periodic start with viscosity 1:
  the flow lasts for ever, or its speed gets larger than every number. Our condition, a bounded total steepness, is weaker, and is not there. The page now names it.
- **`ns-space-short-time`.** The same file contains the short time, and so does `….R2.H1.R1.H2.lean` by longvvy, for viscosity 1. An earlier proof, by
  Frohman, was already named on our page. The page now names both.
- **`ns-periodic-uniqueness`.** `….R2.H1.R1.H3.lean` (15 December 2026) has it for viscosity 1, with the pressures. Three earlier ones are on our page.
- **`ns-enstrophy-plane`.** `….R1.H2.R1.H1.R1.H1.lean` bounds the vertical spin of flows that are the same at every height, for viscosity 1. That is a bound for
  the largest spin, not for the total of its squares.
- **`ns-space-slow`, `ns-space-spin`, `ns-space-helicity`, the two on friction to zero, and the two without friction.** Nothing there. All its files on
  periodic flows take viscosity 1. A bounded gradient as a criterion (`….R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1`, `H2`) is a goal there, and we saw no proof of it.
  The files on all of space have starts with a small L³ size as open goals.
- **Our table of 27 December** had looked at the file names of this collection only, and said that it had "no whole statement" on flows. For special
  classes of flows it has.

## Where the search went

Words: 2.5D, two-and-a-half, 2D3C, translation invariant, invariant under vertical translation, independent of x₃ or z, height, passive scalar, lift of a
planar flow, vanishing stretching.

- **The four collections of `plan/prior-art.md`, section 0:** open-math-agents `c4d0ce9` (233,932 file names; the full text of all 51 files whose names speak of
  flows); formal-conjectures-proofs `3ebbe22`; Tau Ceti `c564c68` (all Lean files). The Palomar registry could not be searched: its data server broke off
  every connection.
- **Mathlib** `58f6e1a`, the version we use: it has no equations of flows.
- **BlowupZoo** `4b2cf4d` (all Lean files), NavierStokesAndEuler `f9e8bc5`, tristanbuckmaster/navier-stokes `ad53419`, PDEAtlas `214af29`, theorem-b `36102a6`,
  Frohman's `af36bd2`, `2b8a065` and `22111f0`, FluidGalerkinLean `4d023ac`, log-euler-dini `cd5d257`, EulerBlowupPublic `fd3a158`, NonUniqueEuler `b0deb9f`,
  leray-hopf `e704400`, lean-plasma-mhd `958f724`, Euler_Nonuniqueness `f745562`, Physlib `2723626`, Navier-Stokes-Option-B `48af5ae`, navier-formal `340cfdc`,
  protocol-ns-bivariant `998114b`, weighted-enstrophy-identities `919ef90`, navier-stokes-tao `7281fd5`, navier-stokes-formalization `0b7adbc`,
  formal-conjectures `d3dbc6f`.
- **Web:** five searches. They led to papers, and to no Lean code.
- **Not possible:** `jcamlin/GlobalRegularity` asks for a login. GitHub's code search needs one too. Other proof systems were not searched here.

**Rejected.** Frohman's `BendingRateTests.lean` has a planar field as a test of a definition. PDEAtlas has a plan that says that plane flows do not stretch
their spin. Its wave equation is lifted from the plane, and that is not a flow. Tau Ceti's plane theorems are about the whole plane, not about space.

## The source of the mathematics

- **Not Ladyzhenskaya 1968, and not Ukhovskii and Yudovich 1968**, whom the plan had named. The title of the second is *Axially symmetric flows of ideal and
  viscous fluids filling the whole space* (J. Appl. Math. Mech. 32, 1968, pages 52 to 62). Later papers cite the first (Zap. Nauchn. Sem. LOMI 7, 1968,
  pages 155 to 177) for flows that are symmetric about an axis. We read records and citations, not the two papers.
- **Majda and Bertozzi, *Vorticity and Incompressible Flow*.** We could not open it: Cambridge's server refused. But Bardos, Lopes Filho, Niu, Nussenzveig
  Lopes and Titi (arXiv [1201.2742](https://arxiv.org/abs/1201.2742)) cite its Section 2.3.1 for the name "two-and-a-half-dimensional flows". They say that its
  Proposition 2.7 reduces the existence of such flows for all times to the plane. They speak of weak solutions with friction.
- **The year.** Crossref gives 26 November 2001 for the online record. The paper above cites it as 2002.
- **Who was first is unclear to us.** The files of open-math-agents name Ladyzhenskaya, 1958 and 1959. Her paper of 1959 has "two space variables" in its title
  (Comm. Pure Appl. Math. 12, pages 427 to 433). We did not read it, so the page does not name her for this theorem.

## Compared with Antigravity's search

`research/lean/height-prior-art.md` (`89b268f6`), read after this search was finished. It found none. It says itself that it did not look in open-math-agents,
formal-conjectures-proofs, Mathlib and Palomar. The find is in the first of these. It looked in places that we did not: HOL Light, Isabelle, Rocq,
Metamath and Mizar, with no find. Where both looked, we agree. So the reason why it missed the proof is only that: it did not search open-math-agents.
Its sentence "none found" is out of date with this page.
