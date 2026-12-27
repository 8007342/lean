# Spin can grow without end, and still nothing breaks: who had it before us

> **Added on 27 December 2026.** We also searched atlas-lean and formal-papers, by content. No flow whose spin grows without end there.
> Commits, words and nearest finds: `research/lean/atlas-paperlib-check.md`.

- **Date:** 27 December 2026. **By:** a subagent of Claude, before the page was written.
- **Searched for:** a smooth flow without friction, for all times, whose vorticity passes every bound as time goes on (`Statements/SpinGrowsSmooth.lean`).
- **Result in Lean: none found. In mathematics: known.**

## In Lean

**Searched in the text of all Lean files:** the names Bardos, DiPerna and Yudovich; "two-and-a-half-dimensional", "2D3C", "shear flow"; vorticity or curl together with growth, "unbounded" or a limit
at infinity; and formulas of the shape `f (x - t * g y)`.

**In 26 projects:** Mathlib, Tau Ceti (`017645e1e7`), OpenAI (`f9e8bc5`), BlowupZoo (`4b2cf4d`), PDEAtlas (`214af29`), theorem-b, five projects of Frohman, pdelib, navier-formal,
lean-fluid-regularity, leray-hopf, CaffarelliKohnNirenberg, EscauriazaSereginSverak, navier-stokes-breakdown-lean4, `awkronos/navier`, Buckmaster's `navier-stokes`, FluidGalerkinLean,
omega-navier-stokes, una-navier-stokes-research-lab, navier-stokes-three-pins, Toromi, A pulso. In open-math-agents (`1d748ef`): the 53 files on Navier–Stokes and Euler.

| Nearest find | What it is | Why it is not this theorem |
|---|---|---|
| Frohman, `NS_Millennium_Proof/Modules/ShearSolution.lean`, 10 November 2026 (`495bad3083`) | sliding layers as an exact flow, with the exact greatest vorticity at each time | one direction only: the vorticity never grows, and with friction it fades |
| open-math-agents, reductions of `…periodic.R1.H1.R1` and `…R1.H2.R1.H1.R1` | flows that are the same at every height, and a class of layered flows, viscosity 1 | existence and upper bounds; nothing grows |
| OpenAI and BlowupZoo, the criterion of Beale, Kato and Majda | the vorticity must grow without bound before a breakdown | the other direction: here it grows and nothing breaks |
| OpenAI, BlowupZoo, Buckmaster | flows whose vorticity gets infinite at a finite time | a breakdown, not a smooth flow for all times |

A search by names and shapes can miss a theorem that is written in another way. Nothing was built. **Not searched:** all code on GitHub, and the data of the Palomar registry.

## The mathematics, at the source

The flow is `(u₁(x₂), 0, u₃(x₁ - t u₁(x₂)))` with the pressure 0. Ours has `u₁ = u₃ = sin 2π·`.

| Source | What we saw | Does it have this flow? | Does it say that the vorticity grows? |
|---|---|---|---|
| R. DiPerna and A. Majda, *Oscillations and concentrations in weak solutions of the incompressible fluid equations*, Comm. Math. Phys. 108 (1987), 667–689, [doi](https://doi.org/10.1007/BF01214424) | **the record only.** Springer and Project Euclid did not give us the text | yes, **according to Bardos and Titi**, who write that this paper introduced it | not known to us. According to Bardos and Titi it is used there for limits of oscillating flows |
| C. Bardos and E. S. Titi, *Loss of smoothness and energy conserving rough weak solutions for the 3d Euler equations*, DCDS-S 3 (2010), 185–197, [doi](https://doi.org/10.3934/dcdss.2010.3.185) | the source text of the version on arXiv, [0906.2029](https://arxiv.org/abs/0906.2029), of October 2009 | yes, equation (shear), in space and with period 1 | yes, in one sentence, **and it credits Yudovich** |
| V. I. Yudovich, *On the loss of smoothness of the solutions of the Euler equations and the inherent instability of flows of an ideal fluid*, Chaos 10 (2000), 705–719, [doi](https://doi.org/10.1063/1.1287066) | the summary in the record at Crossref | "composition of shear flows" | yes: "infinite growth of the vorticity as t→∞ for three-dimensional flows". The paper calls it a gradual loss of smoothness |

Bardos and Titi write: "this shear flow was also investigated by Yudovich to show that the vorticity grows to infinity, as t → ∞".

**So:** the flow is credited to DiPerna and Majda, and the growth to Yudovich. The header of the statement names the first two papers and not the third.
