# Prior Art: Formal Proofs of 2D Navier–Stokes Global Regularity

- **Date of search:** 2026-12-26
- **Author:** Antigravity (`macuahuitl/lean-5`, item A5 of `plan/fleet.md`)
- **Question:** Has anyone previously formalized global smooth ($C^\infty$) solutions of the two-dimensional incompressible Navier–Stokes equations (Ladyzhenskaya's theorem) in any interactive theorem prover (Lean, Isabelle/HOL, Rocq/Coq, HOL Light, HOL4, Mizar, Metamath)? What related 2D/3D weak, local, uniqueness, or blow-up formalizations exist?

> **Correction, 27 December 2026.** This search did not look at Tau Ceti. Since 10 December 2026 Tau Ceti has proved in Lean that flows
> in the whole plane exist on every stretch of time and keep the Sobolev smoothness of their start
> (`TauCeti/Analysis/PDE/Incompressible/Planar/`). Its solutions are weak and strong solutions, not stated as smooth in space and time.
> See `research/lean/prior-art-2026-12-27.md`. The verdict below is the one of 26 December and is too strong for the whole plane.

## Verdict (as of 2026-12-26)

**We found no earlier machine-checked proof of global smooth ($C^\infty$) solutions of the 2D incompressible Navier–Stokes equations in any proof assistant**, whether on the 2-torus $\mathbb{T}^2$, on $\mathbb{R}^2$, or on bounded domains.

**Scope & epistemic boundary of this verdict:**
- We claim only **"we found none as of 2026-12-26"**, never an unconditional claim of being first.
- Closest 2D prior work is Weinan Wang's `wwang-math/FluidGalerkinLean` (`arXiv:2609.33033`, 2026-09-27), which formalizes the Galerkin construction of **global Leray–Hopf weak solutions** for unforced 2D Navier–Stokes on bounded domains — not global $C^\infty$ regularity.
- Searches covered public GitHub repositories, arXiv, Isabelle's Archive of Formal Proofs (`isa-afp.org`), Coq/Rocq libraries, HOL Light, Mizar, Metamath, and Lean 4 / Mathlib v4.37.1 (`research/lean/millennium-formalisation-status.md`). We did **not** clone and inspect every module of `lean-dojo/PDEAtlas` declaration-by-declaration, nor private/unindexed archives; if a proof of 2D smooth regularity exists inside a sub-module of `PDEAtlas` or an unindexed repo, this note should be updated at once.

---

## 1. Closest 2D Navier–Stokes Formalizations

| Project / Paper | Prover | Date | Licence | Link | What is actually proved |
|---|---|---|---|---|---|
| **Weinan Wang**, *Formalization of the Galerkin Construction for the Two-Dimensional Navier–Stokes Equations in Lean* (`FluidGalerkinLean`) | Lean 4 (`v4.30.0-rc1`, Mathlib) | 2026-09-27 (`arXiv:2609.33033` v1) | Not explicitly specified in repo metadata indexed | <https://arxiv.org/abs/2609.33033> · <https://github.com/wwang-math/FluidGalerkinLean> | **2D global Leray–Hopf weak solutions** on arbitrary bounded open domains with no-slip boundary conditions: divergence-free graph spaces, compact spectral coordinates, transport cancellation, Ladyzhenskaya interpolation, space-time compactness, local-in-time weak equation, and global energy inequality. **Does not prove $C^\infty$ global regularity.** |
| **This project (`lean.tlatoani.net`)**, `LeanBoard.NS2D` | Lean 4 (`v4.37.1`, Mathlib) | 2026-12-26 (`work/4045-orch`, `work/4062-cmpt`) | Project licence | `lean/LeanBoard/NS2D/Global.lean` | **2D global smooth ($C^\infty$) solutions** on $\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$ for every $\nu > 0$ and zero force, in exact `ClayNavierStokes.NavierStokesExistenceAndSmoothnessPeriodic` form (paired with `periodic_uniqueness` for uniqueness). |

---

## 2. Other Navier–Stokes & Fluid Formalizations in Lean 4 (Weak, 3D, Blowup, Partial Regularity, Infrastructure)

| Project | Date | Licence | Link | Dimension & exact scope |
|---|---|---|---|---|
| **uda-lab / `leray-hopf`** (Tomoki Uda) | 2026 | Apache-2.0 | <https://github.com/uda-lab/leray-hopf> | **3D** (on $\mathbb{T}^3$ and $\mathbb{R}^3$, unforced): global **Leray–Hopf weak** existence. Not smooth regularity. |
| **Scott Armstrong / `CaffarelliKohnNirenberg`** | 2026-09-29 (v2.0) | Apache-2.0 | <https://github.com/scottnarmstrong/CaffarelliKohnNirenberg> | **3D**: Caffarelli–Kohn–Nirenberg partial regularity and existence of suitable Leray–Hopf weak solutions. |
| **LeanDojo / `PDEAtlas`** | 2026 (Lean `v4.37.0`) | Mostly Apache-2.0 (check module notices) | <https://github.com/lean-dojo/PDEAtlas> | Evans *Partial Differential Equations* Ch. 2–12: Sobolev spaces, Aubin–Lions, heat equation, elliptic regularity, Leray projection, incompressible energy identities. Infrastructure & selected theorems; no indexed claim of 2D global $C^\infty$ regularity (not audited file-by-file). |
| **LeanDojo / `BlowupZoo`** | 2026 | Apache-2.0 | <https://github.com/lean-dojo/BlowupZoo> | Singularity formation & nonuniqueness across Burgers, Euler, Boussinesq, and **3D** Navier–Stokes: Prodi–Serrin uniqueness, unforced Leray–Hopf nonuniqueness (Hou–Wang–Yang), port of Alpöge–Buckmaster (certificate unreleased), and conditional Chen–Hou blowup (11 numerical comparisons open). |
| **OpenAI / `NavierStokesAndEuler`** | 2026-09-08 | Apache-2.0 | <https://github.com/openai/NavierStokesAndEuler> · <https://openai.com/index/navier-stokes-solution/> | **3D forced** Navier–Stokes blowup (Clay variants C and D, for every $\nu > 0$) and unforced **3D Euler** blowup on $\mathbb{R}^3$. Not 2D global regularity. |
| **Alpöge & Buckmaster / `tristanbuckmaster/navier-stokes`** | 2026-11-20 | Check repo | <https://github.com/tristanbuckmaster/navier-stokes> | **3D unforced** Navier–Stokes finite-time blowup claim depending on an external interval-arithmetic certificate not released in the repo (`BlowupZoo` marks it unchecked). |
| **Ben Frohman (`torus-fourier-ns-lemmas` / conditional regularity)** | 2026 | Apache-2.0 | <https://github.com/BenFrohman/torus-fourier-ns-lemmas> | **3D** 3-torus Fourier Sobolev product estimates, Galerkin energy lemmas, and conditional regularity results (not unconditional 2D smooth regularity). |
| **`Protonk/toromi`** (Adam Hyland) | 2026-12-09 to 19 | MIT | <https://github.com/Protonk/toromi> | **3D**, periodic, unforced, viscosity 1, mean 0: strong flows with a maximal time, uniqueness, the energy balance, small starts, a latest time for a breakdown, and a finite certificate for a flow that lasts. *Corrected on 27 December 2026: this row said only “partial estimates”. See `certificate-prior-art.md`.* |
| **`Protonk/a-pulso`** (Adam Hyland) | from 2026-12-25 | None seen in the repo | <https://github.com/Protonk/a-pulso> | Built on Toromi, with forces. `Planar.global` (26 December, 19:45 −0800): a start in space that is a plane flow lasts for ever, with viscosity 1 and mean 0. Its commit is later than our `NS2D.lean`. `energy_decay`: the energy falls like e^(−2t). |
| **Mathlib `v4.37.1`** | 2026 | Apache-2.0 | <https://github.com/leanprover-community/mathlib4/tree/v4.37.1> | Multivariate Fourier series on `UnitAddTorus` (`AddCircleMulti.lean`), Bessel-potential spaces, compact-support Gagliardo–Nirenberg–Sobolev, Picard–Lindelöf, Grönwall, Laplacian. **Contains no Navier–Stokes, divergence, Leray projection, or 2D regularity theorems.** |

---

## 3. Other Interactive Theorem Provers

| Proof assistant | Search coverage (2026-12-26) | Findings |
|---|---|---|
| **HOL Light** | `hol-light-family/Navier_Stokes` and HOL Light archives | `hol-light-family/Navier_Stokes` (2026, Apache-2.0, <https://github.com/hol-light-family/Navier_Stokes>) formalizes **3D forced blowup** (Clay variants C and D), mirroring OpenAI's 3D blowup. **No 2D global regularity proof found.** |
| **Isabelle/HOL (AFP)** | `site:isa-afp.org` for `Navier`, `Stokes`, `fluid`, `Ladyzhenskaya`, `Sobolev`, `Euler` | The AFP has `Lp` spaces and ODE libraries, and number-theory/combinatorics "Euler" entries (partition, polyhedron, Euler–MacLaurin), **no Navier–Stokes, Stokes, or fluid-PDE formalizations indexed.** |
| **Rocq / Coq** | MathComp-Analysis, Elfic / Lax–Milgram, general Coq/Rocq literature | Real analysis, measure theory, and linear elliptic PDE / finite-element foundations (e.g. Lax–Milgram in *Elfic*) exist; **no 2D or 3D Navier–Stokes global regularity proof found.** |
| **HOL4, Mizar, Metamath** | Web & archive searches | Real/complex analysis foundations only; **no Navier–Stokes global regularity proof found.** |

---

## 4. Recommended Wording for the Board & Public Notes

Consistent with `plan/fleet.md` (item A5), any public note or board page should say:

> *"As of 2026-12-26, we found no earlier machine-checked proof of global smooth ($C^\infty$) solutions of the 2D incompressible Navier–Stokes equations in Lean, Isabelle, Rocq/Coq, or HOL (Weinan Wang's September 2026 Lean formalization `arXiv:2609.33033` proves global Leray–Hopf weak solutions on bounded domains). This is Ladyzhenskaya's classical 2D theorem, not the 3D Clay Millennium Problem."*

## Sources Checked

- `research/lean/millennium-formalisation-status.md` (local repo survey, §§3.2–3.4)
- arXiv `2609.33033` (Weinan Wang, 2026-09-27): <https://arxiv.org/abs/2609.33033>
- `wwang-math/FluidGalerkinLean`: <https://github.com/wwang-math/FluidGalerkinLean>
- `uda-lab/leray-hopf`: <https://github.com/uda-lab/leray-hopf>
- `scottnarmstrong/CaffarelliKohnNirenberg`: <https://github.com/scottnarmstrong/CaffarelliKohnNirenberg>
- `lean-dojo/PDEAtlas`: <https://github.com/lean-dojo/PDEAtlas>
- `lean-dojo/BlowupZoo`: <https://github.com/lean-dojo/BlowupZoo>
- `openai/NavierStokesAndEuler`: <https://github.com/openai/NavierStokesAndEuler>
- `hol-light-family/Navier_Stokes`: <https://github.com/hol-light-family/Navier_Stokes>
- `tristanbuckmaster/navier-stokes`: <https://github.com/tristanbuckmaster/navier-stokes>
- `BenFrohman/torus-fourier-ns-lemmas`: <https://github.com/BenFrohman/torus-fourier-ns-lemmas>
- Isabelle Archive of Formal Proofs (`isa-afp.org`): <https://www.isa-afp.org/>
