# Which theorem about flows next?

27 December 2026, by an AI agent (Claude). We searched for earlier proofs before the work, not after it.

**How we searched.** Full text of every flow file, in this order: open-math-agents (OMA), formal-conjectures-proofs, Tau Ceti, then BlowupZoo,
theorem-b, Frohman, NavierStokesAndEuler, PDEAtlas, Option-B and about twenty smaller ones. "None found" means: not in these, by words and by the
finds we read. The Palomar registry refused every connection, so it is not covered. Nothing was built. No second AI has tried to refute this list yet;
section 0 of `plan/prior-art.md` asks for that before a page says "none found".

**The pattern.** Tau Ceti has most classical theorems, but for flows of finite energy in all of space. OMA works with our repeating flows, but only at
friction 1. Rescaling carries friction 1 to every friction above 0, not to friction 0. "Size" is a guess in lines of Lean, made from our own files.

**Corrected on 27 December 2026.** Rows A and B said "none found" for all smooth repeating flows. Both were wrong. Toromi and A pulso, by Adam Hyland,
were known to us by name, and nobody had read their theorems. The other rows were compared with these two projects by words and by the names of theorems.

## Candidates

| Statement in plain words | Who has it in Lean | Hardest step for us, size | What a first-time reader gains |
|---|---|---|---|
| **A. Left alone, a flow with friction comes to rest.** Its energy above the mean wind shrinks at least like e^(−8π²νt), as long as the flow is smooth. | Partly: [theorem-b][b], Sept. 2026 at the latest. Repeating flows, every ν > 0, but only for small starts with no mean wind. **Corrected:** for every start in space, [A pulso][pu], 26 Dec. 2026, ν = 1, no mean wind. Other dimensions: none found. | Keep the friction term in the energy balance, and show that a repeating field with mean 0 has steepness at least 4π² times its energy. 150–250 | Stir the tea and wait. It says what friction does, with a clock on it. |
| **B. Trouble can only come early.** A flow with friction that stays smooth up to a time we can compute stays smooth for ever. | In all of space: [Tau Ceti][ev], 7 Dec. 2026, for weak solutions (Leray 1934). **Corrected:** repeating flows, [Toromi][to], 10 Dec. 2026, ν = 1, no mean wind, with a shorter time than ours. | Find one slow moment, start again there with `ns3d_slow_global`, and glue. 150–300; shorter after A | The Millennium question shrinks to a finite stretch of time. |
| **C. In the plane, the greatest spin never grows,** with or without friction. | Without friction, whole plane: [Tau Ceti][ca], 1 Dec. 2026 (all sizes of the spin are kept). With friction, repeating: [OMA][sp], Dec. 2026, inside a proof for ν = 1, as "stays below some bound". This exact form: none found. | Put the square of the spin (its equation is in `Proofs/Enstrophy/Equation.lean`) into our `parabolic_max_principle_torus2`. 80–150 | Why the plane is safe, in one picture: the hottest spot only cools. |
| **D. A small change at the start stays small up to a time T.** | In all of space: Tau Ceti, [Fujita–Kato][fk] and [Kato][ka] solutions, Dec. 2026. Smooth repeating flows: none found. Added later: Tau Ceti has the same bound too, and OpenAI for ν = 0; see `stability-prior-art.md`. | `energy_deriv_le_at` and Grönwall's inequality. 100–200 | What "the start decides the flow" means, and why weather forecasts fade: the factor grows with T. |
| **E. A bound on the speed is enough to go on.** | Yes: [OMA][sb], Dec. 2026, repeating, ν = 1, by erubboli on work of longvvy. | Bound the growth of the steepness by the speed. 200–300 | Compare with our spin criterion. But it is there already. |
| **F. Prodi–Serrin:** a mixed bound in space and time is enough. | In all of space: [Tau Ceti][ps], 7 Dec. 2026. Repeating: [Frohman][fr] only assumes it. The end case L³: OMA states it as a goal; no proof found. | Hölder and Sobolev with mixed exponents. 500–900; the end case is out of reach | Little without a course on norms. E is its simplest case. |
| **G. Uniqueness for all times.** | Yes: on our board, and in theorem-b, Frohman, NavierStokesAndEuler and OMA. | Done | Nothing new. D is the better sequel. |
| **H. Smooth flows are analytic in time.** | None found. | Complex time, or bounds for every derivative. 1000 or more | Very little. |
| **I. Symmetry about an axis, no swirl.** | PDEAtlas has [the reduced equations][ax]. No global theorem found there. | **Impossible for our flows.** A field that repeats and is the same around one axis is the same around every shifted axis. So it depends on height only; without swirl it is constant. | A nice remark, not a theorem to build. |
| **J. Helical symmetry.** | None found. | The same argument, for full helical symmetry: only flows that depend on height are left, and these are simple formulas. | As I. |
| **K. Small starts in weaker measures.** | In all of space: Tau Ceti, [Fujita–Kato][fk] and [Kato][ka]. Repeating, energy times steepness: theorem-b. The Lei–Lin measure (2011): none found. | [Toromi][ts], 10 Dec. 2026, has the Lei–Lin measure for repeating flows, ν = 1. Lei–Lin fits our wave method. 400–700 | "Small" gets wider, but the picture stays that of ns-space-slow. |
| **L. Circulation is kept** (Kelvin), without friction. | Yes: [Tau Ceti][ci], 1 Dec. 2026. Any flow with bounded steepness, so also repeating ones. | The paths of the particles. 400–600 | A lovely picture (smoke rings), but done, and in general form. |
| **M. In the plane without friction, the total squared spin is kept.** | Whole plane: [Tau Ceti][ca]. Repeating: none found. | Integrate `vorticity_carried`. 60–120 | A good remark on the page of C, not a page of its own. |
| **N. Without friction the film can run backwards.** | None found as a theorem about flows. | Change signs; no analysis. 60–120 | Strong contrast with A: friction gives time its direction. |
| **O. Spin can grow without end, and still nothing breaks.** | The example is known (DiPerna–Majda shear flow; [Bardos–Titi][bt], 2010, who credit the growing spin to Yudovich, 2000; see `spin-grows-prior-art.md`). In Lean as a theorem: ours only, in `HeightIndep/Test.lean`; none found elsewhere. | State it well; `stretch_spin` is proved. 30–60 | Growth is not breakdown. It stops a common wrong idea. |
| **P. Mirror symmetry stays, and nothing flows through the walls.** If a smooth periodic flow (any `n`, any `k`, any `ν ≥ 0`, unforced) starts symmetric across `x_k = 0`, it stays symmetric, and nothing flows through `x_k = 0` or `x_k = 1/2` (`v_k = 0` there; particle paths are not formalized). | Core in Lean: `chubbybrookloachh/navier-stokes-lean` (24 Nov 2026, `mirror_invariant`: 3D, `ν > 0`, `x₃ = 0` only; see `research/lean/mirror-prior-art.md`). None found in `TauCeti` (`0866f4c`), `toromi` (`21497d2`), `a-pulso` (`2b29e5a`), `theorem-b` (`36102a6`), `frohman` (`af36bd2`), or `PDEAtlas` (`214af29`). | Show the reflected pair solves `PeriodicSolutionOn`, then apply `NSOn.unique`. 100–150 | Adds every dimension `n`, every direction `k`, `ν = 0` (Euler), and both walls `x_k = 0, 1/2`. |
| **Q. Without outside force, friction forbids every rhythm.** For `ν > 0`, `T > 0`, any `n`, if `v(x, T) = v(x, 0)` everywhere, then `v` is a constant wind (includes steady periodic flows; contrast with `drift` at `ν = 0`). | None found in the six repos above (`TauCeti` `0866f4c`, `toromi` `21497d2`, `a-pulso` `2b29e5a`, `theorem-b` `36102a6`, `frohman` `af36bd2`, `PDEAtlas` `214af29`). | Direct corollary of `comes_to_rest` + `eq_zero_of_integral_box`. 25–40 | Small second theorem / remark alongside `comes_to_rest` (`ns-comes-to-rest`); proved in `LeanBoard/Decay/NoRhythm.lean`. |

Smaller finds: that the fluid keeps its volume is in [Tau Ceti][vo]. We looked at Poincaré's return theorem for steady flows (400–600 lines, none found), but
it needs the paths of the particles too.

## The best three

1. **A, the flow comes to rest.** Everybody has seen it, the statement is one line, and the proof is short. Most of it is known for small starts;
   ours would hold for every smooth flow, as long as it lasts. (Corrected: A pulso has that too, in space.) It is also the first half of B. Put N on the same page as the contrast.
2. **B, trouble can only come early.** It says something exact about the Millennium question without claiming to answer it. The energy alone gives the time E/(2ν³), where E is the
   energy integral of the start. With A it becomes (1 + ln(4π²E/ν²)) / (8π²ν), and that is the reason to do A first. An example on paper: a box of water
   one metre wide, repeating, at 10 cm per second, with friction one millionth. The first formula gives about 160 million years. The second gives about four days.
   *Both formulas are derived by hand here and not yet checked in Lean.*
3. **C, the greatest spin in the plane never grows.** It is the shortest, because the maximum principle is ready. It gives the reason behind two entries that we
   have. O belongs next to it: in space the same quantity can grow for ever.

**Next after these:** D. **Leave alone:** E, G and L (done elsewhere or here), F, H, I, J.

**What a page must say.** A: A pulso had it in space before us, and theorem-b the small starts. B: the theorem is Leray's. Toromi has it for repeating flows, with a shorter time,
and Tau Ceti for all of space. C: Tau Ceti and OMA have
the parts named above. The three theorems are old mathematics; only the exact form in Lean may be new.

[to]: https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/LifetimeEndpoint.lean#L31
[ts]: https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/LifetimeThreshold.lean#L86
[pu]: https://github.com/Protonk/a-pulso/blob/2b29e5af7126a22dc2150f13db99ed2c0e0dbb26/APulso/SlowMode.lean#L82
[b]: https://github.com/AKINTECH-Driven/theorem-b/blob/36102a6dd5cf6c595a53c04da624c491ff072d22/TheoremB/DecayFlow.lean
[ev]: https://github.com/TauCetiProject/TauCeti/blob/c564c6809e20ce0e993ffd41f1f2b6197a11b1ac/TauCeti/Analysis/PDE/Incompressible/EventualRegularity.lean#L76
[ca]: https://github.com/TauCetiProject/TauCeti/blob/c564c6809e20ce0e993ffd41f1f2b6197a11b1ac/TauCeti/Analysis/PDE/Incompressible/CauchyFormula.lean#L269
[ci]: https://github.com/TauCetiProject/TauCeti/blob/c564c6809e20ce0e993ffd41f1f2b6197a11b1ac/TauCeti/Analysis/PDE/Incompressible/Circulation.lean#L150
[vo]: https://github.com/TauCetiProject/TauCeti/blob/c564c6809e20ce0e993ffd41f1f2b6197a11b1ac/TauCeti/Analysis/PDE/Incompressible/VolumePreservation.lean#L63
[ps]: https://github.com/TauCetiProject/TauCeti/blob/c564c6809e20ce0e993ffd41f1f2b6197a11b1ac/TauCeti/Analysis/PDE/Incompressible/ProdiSerrinRegularity.lean#L432
[fk]: https://github.com/TauCetiProject/TauCeti/blob/c564c6809e20ce0e993ffd41f1f2b6197a11b1ac/TauCeti/Analysis/PDE/Incompressible/MildSolution/FujitaKato.lean#L786
[ka]: https://github.com/TauCetiProject/TauCeti/blob/c564c6809e20ce0e993ffd41f1f2b6197a11b1ac/TauCeti/Analysis/PDE/Incompressible/MildSolution/Kato.lean
[sp]: https://github.com/lefttosolve2/open-math-agents/blob/c4d0ce9696a0faac7f7ee4dafd91369f7966020a/proofs/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H2.R1.H1.R1.H1.lean
[sb]: https://github.com/lefttosolve2/open-math-agents/blob/c4d0ce9696a0faac7f7ee4dafd91369f7966020a/proofs/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H1.lean
[fr]: https://github.com/BenFrohman/periodic-ns-classical-continuation/blob/af36bd20b745e053c38d1a9ee76dfda516599fc6/PeriodicNSContinuation/IntegrabilityAttack.lean#L113
[ax]: https://github.com/lean-dojo/PDEAtlas/blob/214af299c1321427e04441c92d96e1a242f38920/PDE/Fluid/Axisymmetric/ReducedNavierStokes.lean
[bt]: https://doi.org/10.3934/dcdss.2010.3.185

## Next proposal (Antigravity, 27 December 2026): Row P — Mirror symmetry stays

### Why Row P

- **Open rows F, H, K** are all 400–1000+ lines and mostly covered elsewhere (`Tau Ceti` for Prodi–Serrin, `Toromi` for Lei–Lin at `ν = 1`).
- **Two tempting alternatives were already found in Lean** during the 27 Dec 2026 source search:
  - Pressure Poisson (`−Δp = trace ((∇u)²)`) is in `TauCetiProject/TauCeti` (`0866f4c`, `TauCeti/Analysis/PDE/Incompressible/Vorticity/Basic.lean:246`).
  - Galilean boost (`galilean_class`) is in `AKINTECH-Driven/theorem-b` (`36102a6`, `TheoremB/Galilean.lean`).
- **Row Q** (`no_rhythm_with_friction`) is clean and unfound, but only ~25–40 lines from `comes_to_rest` — better as a remark next to `comes_to_rest` / `friction_arrow` than as a standalone target.
- **Row P** (`mirror_symmetry_preserved`) is ~100–150 lines. A wider search (`research/lean/mirror-prior-art.md`) found earlier Lean prior art for the core in `chubbybrookloachh/navier-stokes-lean` (24 Nov 2026, `mirror_invariant`: 3D, `ν > 0`, and `x₃ = 0` only). Our theorem extends that to **every dimension `n : ℕ`**, **every coordinate direction `k : Fin n`**, **`ν = 0` (Euler) as well as `ν > 0`**, and **both walls `x_k = 0` and `x_k = 1/2`**, where nothing flows through the wall (`v_k = 0`; particle paths are not formalized).

### Proposed definition and statement (no proof yet)

```lean
/-- Reflection across the hyperplane `x_k = 0`. -/
noncomputable def mirror {n : ℕ} (k : Fin n) (x : Space n) : Space n :=
  x - (2 * x k) • EuclideanSpace.single k 1

theorem mirror_symmetry_preserved {n : ℕ} (k : Fin n) {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T)
    {u₀ : Space n → Space n} {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ}
    (hsol : PeriodicSolutionOn (Icc 0 T) nu u₀ v p)
    (hsym : ∀ x, u₀ (mirror k x) = mirror k (u₀ x)) :
    (∀ t ∈ Icc 0 T, ∀ x, v (mirror k x) t = mirror k (v x t)) ∧
    (∀ t ∈ Icc 0 T, ∀ x, x k = 0 ∨ x k = 1 / 2 → v x t k = 0)
```

### Proof sketch and test plan

1. Show `mirror k` is a linear isometry involution (`mirror k (mirror k x) = x`, preserving inner products and norms).
2. Show the reflected pair `(fun x t => mirror k (v (mirror k x) t), fun x t => p (mirror k x) t)` satisfies `PeriodicSolutionOn (Icc 0 T) nu u₀` (using `hsym` at `t = 0` and 1-periodicity for both `+e_i` and `-e_i`).
3. Apply `NSOn.unique` to deduce `v (mirror k x) t = mirror k (v x t)` on `Icc 0 T`.
4. Evaluate at `x k = 0` (fixed point of `mirror k`) and `x k = 1 / 2` (fixed modulo `e_k` by 1-periodicity) to get `v x t k = -v x t k`, hence `v x t k = 0`.

Non-triviality test: the 2D Taylor–Green vortex `e^(-8π²νt) (sin 2πx cos 2πy, -cos 2πx sin 2πy)` with `p = +(1/4) e^(-16π²νt) (cos 4πx + cos 4πy)` (since the first component of `(v · ∇) v` is `π sin 4πx`) is mirror-symmetric across both `x = 0` and `y = 0`, so nothing flows through `x = 0, 1/2` or `y = 0, 1/2` (`v_k = 0` there).

### Search scope (27 December 2026)

- Searched at source (sparse/blobless clones, keyword grep): `Protonk/toromi` (`21497d2`), `Protonk/a-pulso` (`2b29e5a`), `TauCetiProject/TauCeti` (`0866f4c`), `AKINTECH-Driven/theorem-b` (`36102a6`), `BenFrohman/periodic-ns-classical-continuation` (`af36bd2`), `lean-dojo/PDEAtlas` (`214af29`).
- **Not searched in this pass:** `lefttosolve2/open-math-agents` (skipped due to earlier HTTP 429 rate-limit) and Palomar registry (not accessible).

## Next proposal after R, S, T (Antigravity, 27 December 2026)

Two fresh non-flow candidates (**U** is the #1 pick; **V** is the #2 pick), each roughly 140–300 lines of Lean. **Proposal only — no proof yet.**

| Statement in plain words | Who has it in Lean | Hardest step for us, size | What a first-time reader gains |
|---|---|---|---|
| **U (Geometry / Number Theory — #1 pick). Scherrer's theorem (1946): only squares live on graph paper.** If a regular `n`-gon (`n ≥ 3`, positive radius) has all its corners on the integer grid `ℤ²`, then `n = 4`. No equilateral triangle, regular pentagon, regular hexagon, or `n`-gon with `n ≥ 5` fits on `ℤ²` — whereas in `ℤ³`, both equilateral triangles `(1,0,0),(0,1,0),(0,0,1)` and regular hexagons `(1,-1,0),…,(0,-1,1)` do exist. | None found in local Mathlib v4.37.1 (`packages/mathlib/Mathlib`), `TauCetiProject/TauCeti` (`0866f4c`), `google-deepmind/formal-conjectures` (`43e3765`), `ChironTheCentaur/formal-conjectures-proofs` (`3ebbe22`), or `lefttosolve2/open-math-agents` (`2fbc949`, file-name list only). *Sylvester–Schur was skipped because OMA has `proofs/Erdos683.erdos_683.variant.sylvester_schur.lean` and `proofs/Erdos961.erdos_961.sylvester_schur.lean`.* | Pass once from the circle-vertex definition to consecutive edge vectors `e : ZMod n → ℤ × ℤ` satisfying `e (k + 1) = ζ * e k` (`ζ = exp(±2πi/n)`), then rule out every `n ≠ 4` without cyclotomic polynomials or Niven's theorem: `n = 3, 6` gives `±√3/2 ∈ ℚ` from `ζ = e 1 / e 0 ∈ ℚ(i)`; `n = 5` descends on `‖e 0‖² ∈ ℕ_{>0}` via `w k = e (k + 1) + e (k + 4) = (2 cos (2π/5)) • e k ∈ ℤ²` (`0 < 2 cos (2π/5) < 1`); `n ≥ 7` descends via `w k = e (k + 1) - e k = (ζ - 1) e k ∈ ℤ²` (`0 < 2 sin (π/n) < 1`). **140–210 lines.** | Graph paper with a tilted square landing cleanly on four grid dots, next to a regular pentagon and heptagon shrinking endlessly into smaller lattice copies of themselves. |
| **V (P vs NP — #2 pick). `NP` is closed under intersection (`NP_inter`).** If puzzles `A` and `B` are both in `NP`, then "`A` and `B`" (`fun x => A x && B x`) is also in `NP`. Together with `NP_union` (Row S, `work/4178-npun`), this gives full positive Boolean closure of `NP`, sharpening the contrast with complement (`NP = coNP` is open, while `P` is closed under complement). | Not in Mathlib, not in `LeanBoard/PNP/`, not in `TauCeti` (`0866f4c`), not in `SamuelSchlesinger/complexitylib` (`1d31cd7`, which has `P_inter` for `P` only per `work/4170-osrc`), not found in `open-math-agents` (`2fbc949`, file-name list; `reductions/PudlakFiniteDomain.np_inter_conp_*` is a separate problem). | Self-delimiting certificate encoding (`\|wA\|` unary `true`s + `false` + `wA` + `wB`, bounded by `2 pA \|x\| + 1 + pB \|x\|`) plus a polynomial-time verifier that keeps a copy of `x` and `wB`, runs trimmed `R_A` on `(x, wA)`, then runs trimmed `R_B` on `(x, wB)` and ANDs the two bits. **220–300 lines** reusing `LeanBoard/PNP/{Union,ClosureNP,TableMachine}.lean`. | Two padlocks on one door, opened by a single hint that packs both keys back-to-back with a length marker between them. |

### Statement sketches (no proof yet)

**U — Scherrer's theorem (1946):**

```lean
def IsRegularLatticePolygon (n : ℕ) (v : Fin n → ℤ × ℤ) : Prop :=
  3 ≤ n ∧ ∃ c : ℝ × ℝ, ∃ R : ℝ, 0 < R ∧ ∃ θ₀ : ℝ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ k : Fin n,
      ((v k).1 : ℝ) = c.1 + R * Real.cos (θ₀ + σ * (2 * Real.pi * (k : ℝ) / n)) ∧
      ((v k).2 : ℝ) = c.2 + R * Real.sin (θ₀ + σ * (2 * Real.pi * (k : ℝ) / n))

theorem scherrer_regular_lattice_polygon {n : ℕ} {v : Fin n → ℤ × ℤ}
    (h : IsRegularLatticePolygon n v) : n = 4
```

*Test plan:* the unit square `(0,0),(1,0),(1,1),(0,1)` and the tilted square `(0,0),(3,1),(2,4),(-1,3)` satisfy `IsRegularLatticePolygon 4`, while in `ℤ³` an equilateral triangle `(1,0,0),(0,1,0),(0,0,1)` and a regular hexagon `(1,-1,0),(1,0,-1),(0,1,-1),(-1,1,0),(-1,0,1),(0,-1,1)` exist.

**V — `NP` closed under intersection (using `LeanBoard/Defs/PNP.lean`):**

```lean
theorem NP_inter {A B : DecisionProblem} (hA : A ∈ NP) (hB : B ∈ NP) :
    (fun x => A x && B x) ∈ NP
```

### Search scope & gaps (27 December 2026)

- **Pinned commits checked:** local Mathlib (`v4.37.1`, `packages/mathlib/Mathlib`), `TauCetiProject/TauCeti` (`0866f4c`), `google-deepmind/formal-conjectures` (`43e3765`), `ChironTheCentaur/formal-conjectures-proofs` (`3ebbe22`), `lefttosolve2/open-math-agents` (`2fbc949`, file-name list only).
- **Gaps / not searched:** Palomar registry unreachable; full-text search across OMA, Isabelle AFP, Rocq, and GitHub code has not been run for Scherrer's theorem yet (run the wider search before any site page says "none found").
