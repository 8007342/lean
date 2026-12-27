# A finite certificate for one flow: who has it already?

> **Added on 27 December 2026.** We also searched atlas-lean and formal-papers, by content. No certificate for a flow there.
> Commits, words and nearest finds: `research/lean/atlas-paperlib-check.md`.

27 December 2026, by an AI agent (Claude). This search and our own proof ran at the same time, apart from each other.

**Since then** we have proved a form of it in Lean, in another norm than section 3: `lean/LeanBoard/Statements/SpaceCertificate.lean`, on the board as
`ns-space-certificate`. It has no converse.

**The idea.** Take one start u₀ and a field w that nearly solves the Navier–Stokes equations up to a time T. If an explicit inequality holds between
the error of w and the size of w, the true flow is smooth up to T. If T is late enough, it is smooth for ever.

**Answer.** The idea is known, and **it is already proved in Lean**: [Toromi][to], by Adam Hyland, 10 December 2026, for repeating flows without force.
It also proves the converse: a flow that lasts for ever has such a certificate. On paper the parts are from 2006 and 2007. What we could add is a
simpler statement for every viscosity, in the words of the Clay problem. **Our page `ns-space-trouble-early` needed a correction** (section 3). It is made.

**Marks.** [S] = we read the statement in the source (TeX or Lean). [A] = abstract only. We built nothing and checked no paper's proof.

## 1. Papers

All are about flows that repeat. "Residual" is what is left when w is put into the equations.

| Paper | What it proves | Constants |
|---|---|---|
| [Chernyshenko, Constantin, Robinson, Titi][cc], arXiv 2006, J. Math. Phys. 2007 [S] | In Hᵐ, m ≥ 3: if ‖w(0)−u₀‖ₘ + ∫‖residual‖ₘ < exp(−c∫(‖w‖ₘ+‖w‖ₘ₊₁)) / (cT), the true flow is strong on [0, T]. **Converse:** if it is, a fine enough computation passes the test. | c depends on m; no number |
| [Dashti, Robinson][dr], arXiv 2007 [S] | The same two parts in H¹. Right side: (1/k)(ν³/27T)^¼ · exp(−(k²/2)∫(27k²/(2ν³)·‖Dw‖⁴ + ‖Dw‖‖Aw‖/ν)), with A = −Δ. | k = 9·2^(15/4), about 121 |
| [Robinson, Sadowski][rs], arXiv 2007 [S] | Every flow is smooth after a time that its energy gives, so a finite T is enough. For a whole ball of starts: **if** all flows are regular, the test ends in finite time. | small starts: ‖Du₀‖ up to about 0.007 |
| [Morosi, Pizzocchero][mp], arXiv 2011, and [the smooth version][ms], 2014 [S] | A number R(t) that solves R′ ≥ −νR + (G·D₃ + K·D₄)R + G·R² + ε bounds the distance in H³. Here D₃, D₄ are the sizes of w and ε that of the residual. If D₃ + R ≤ ν/G at one time, the flow lasts for ever. | K = 0.323, G = 0.438 |
| [Morosi, Pernici, Pizzocchero][mr], arXiv 2014 [S, in part] | The method used on three known starts, among them Taylor–Green. Their numbers are "reliable but, admittedly, not certified". | as above |
| [Lima de Jesus Silva][ls], arXiv, September 2026 [S] | With A⁰, A¹ the sums of \|û(k)\| and \|k\|\|û(k)\|: solve y′ ≥ d + (A₁ − ν/2 + A₀²/2ν)y + (A₀/ν)y² + y³/2ν. If A₀ + y < ν at time T, the flow lasts for ever. Used on whole families of starts, with exact fractions. | only 1 and 2; not in Lean; code announced, not yet public |

**The simplest with explicit constants** is the last one, or Toromi's below. Both add up the sizes of the waves, so no Sobolev constant is needed.

**Who says "finite certificate"?** We found no paper that says "semi-decidable" (arXiv search of 27 December). The content is there:

- *Yes-side.* Paper 1 gives the test and its converse up to T; paper 3 gives the T. For one start this needs no assumption about other starts. For a
  whole ball, paper 3 assumes that all flows are regular.
- *What the start must be.* Given by finite data, or by fractions as close to it as we ask. A general real function is no input for a computer.
- *No-side.* A search that has not ended says nothing. The test never shows that a flow breaks down.

## 2. The same in Lean: Toromi

Viscosity 1, period 2π, no force, mean velocity 0, starts in H⁵. Lean 4.33.1, MIT licence, commit `21497d2c`. A text search found no `sorry`, no added
axiom and no `native_decide`. Write W₀ for the sum of |û(k)| and W₋₁ for the sum of |û(k)|/|k|. Each start a gets a number G(a) from 0 to 1. [S]

| In Lean | What it says |
|---|---|
| [`observable_pos_iff_global`][t1] | G(a) > 0 exactly when the flow lasts for ever. |
| [`observable_residual`][t2] | For any reference V on [0, H], with p(t) = exp(−∫₀ᵗW₀(V)²): \|G(a) − p(H)·G(V(H))\| ≤ 3·W₋₁(a − V(0)) + 3∫p·(residual in W₋₁). |
| [`observable_enclosure`][t3] | So G(a) ≥ p(H)(1 − 3W₋₁(V(H))) − that error. If this is above 0, the flow lasts for ever. **This is the certificate.** |
| [`Name.enclose_spec`][t4] | A search over finite lists of fractions finds G(a) to any accuracy. If G(a) > 0, a finer search shows it. |
| [`finite_endpoint_lattice`][t5] | If the flow ends, it ends before 2519/1200 times its energy. **This is "trouble only early".** |
| [`smooth_breakdown_iff_bounded_trials`][t6] | Some smooth start breaks down exactly when a certain family of finite trials exists. Whether it exists is not settled there. |

The accompanying text says that telling G = 0 from the search is a separate question. The follow-up [A pulso][ap] adds forces.

**Elsewhere in Lean:**

- [BlowupZoo][bz], module `Unforced/Outline` [S], has the mirror image: a certificate would prove a *breakdown* without force. It follows the claim of
  Levent Alpöge and Tristan Buckmaster of November 2026. That claim is not checked, neither right nor wrong; the certificate itself is not in Lean.
- [Tau Ceti][tc] [S]: in all of space, solutions depend continuously on the start for a short time. No residual, no test.
- [An odd-viscosity paper][ov] [A] uses finite certificates and Lean, for equations with one more term.
- open-math-agents (commit `1d748efb`, 27 December: all names, and the full text of its Navier–Stokes files), formal-conjectures-proofs, theorem-b, Frohman,
  NavierStokesAndEuler, PDEAtlas, Option-B and about thirty smaller ones: none found.
- The Palomar registry refused the connection again. Of about 100 Lean projects that GitHub lists for "navier-stokes" we read all the short descriptions, not all files.

**What we missed.** Our note of an earlier search (`ns-2d-prior-art.md`) lists Toromi in one line. Nobody had read its theorems.

**Read later the same day, for our other pages:**

| Our page | In Toromi (10 December) or A pulso | What we did |
|---|---|---|
| `ns-comes-to-rest` | [A pulso, `energy_decay`][p1], 26 December 2026: E(t)·e^(2t) never grows, for every start, as long as the flow lasts. The balance is [Toromi, `balance`][p2]. | Corrected. |
| `ns-space-slow` | [`global_of_strict_entry`][p3]: W₋₁ < 2 is enough. With `negative_h1_lattice`, by hand: below about 371ν² for the sum of the squares of all nine slopes. That is at least about 123ν² for the squared operator norm, which is our measure, where ours is ν². | Corrected; the page did not name Toromi. Then corrected again: it set 371 beside our 1, in two different measures. |
| `ns-space-continuation` | [`global_of_wiener`][p4]: a bound on ∫W₀² is enough. `global_of_h3_bound`: a bound in H³. No theorem that a bound on the total steepness is enough. | Named on the page. Its "found no other" stays. |
| `ns-plane-global`, `ns-space-same-height`, `ns-enstrophy-plane` | [A pulso, `Planar.global` and `Planar.enstrophy_rate`][p5], 26 December, 19:45 −0800: plane flows only, ν = 1, mean 0. | Nothing. OMA is earlier on the first two, and our own proof of the third too. |
| `ns-periodic-uniqueness`, `ns-space-short-time` | `StrongRestart.unique` and `MildStrongTime.uniform_local`, 9 December. | Nothing. Both pages already say that others were before us. |
| `ns-space-spin`, both friction-to-zero pages, `ns-space-helicity` | None found. The viscosity is 1 in all theorems on true flows. The words helicity, curl and inviscid do not occur; "vorticity" is in two files, on examples. | Nothing. |

## 3. What this changes for us

1. **Correct `ns-space-trouble-early`** (done). The page said that for flows that repeat we found no formal proof. Toromi has one, dated 10 December 2026. In our
   units its time is E/(742·ν³), where ours is E/(2ν³). (Our conversion, by hand.) Ours covers every viscosity, a mean velocity and the definitions of the Clay problem, and
   has the second time with the logarithm. The row B of `flow-candidates.md` was wrong in the same way.
2. **A certificate page can still be worth it**, as "known, and here in plain words", with Toromi named at the top.
3. **A statement that may suit us.** Derived by hand from Toromi's estimate, *not checked in Lean and not found in this form*. Let the wave numbers k include 2π. If

   W₋₁(w(0) − u₀) + ∫₀ᵀ W₋₁(residual) dt < ν · exp( −(1/2ν) ∫₀ᵀ W₀(w)² dt ),

   then the flow from u₀ is smooth on [0, T]. Why: let x, y, z be W₋₁, W₀, W₁ of the difference u − w. Then x′ + νz ≤ W₀(w)·y + y²/2 + residual, and y² ≤ xz. While x < ν,
   the friction pays for both terms, so x′ ≤ W₀(w)²x/(2ν) + residual. The rest of the friction bounds ∫W₀(u)². That bounds the steepness, and `ns3d_continuation` does the rest.
   With T beyond the time of `trouble_only_early`, the flow lasts for ever.
4. **Size, a guess:** 500 to 900 lines. The hard step is the wave estimate for the difference of two flows. Toromi's files named `Lifetime…` have 6,210 lines, for much more.
   The converse is a second and larger job. We would not repeat it.

Before a page says "none found" for point 3, a second AI should try to refute it.

## 4. Flows that compute

| Paper | What is proved | Space and metric | Viscosity |
|---|---|---|---|
| [Cardona, Miranda, Peralta-Salas, Presas][c1], 2019 [S] | A steady flow can run any Turing machine: a particle enters a region exactly when the machine halts. | sphere S¹⁷, metric made for it | 0 |
| [The same four][c2], 2020 [S] | The same in dimension 3. | sphere S³, metric made for it | 0. With ν > 0 this flow fades as e^(−νt), and only finitely many steps are run. |
| [Cardona, Miranda, Peralta-Salas][c3], 2021 [S] | Not the particle but *the flow itself* computes, in time. | SO(N) × torus, dimension up to about 10³⁵, special metric | 0 |
| [The same three][c4], 2021 [S] | A steady flow in ordinary space that is Turing complete. On the flat torus: every machine with a *bounded* tape. | ordinary R³, infinite energy; flat torus T³ | 0. On T³, a large multiple also runs the bounded machine with ν > 0 before it fades. |
| [Dyhr, González-Prieto, Miranda, Peralta-Salas][c5], 2025 [S] | Steady Turing-complete solutions of Navier–Stokes. | some closed 3-manifolds, metric changed | every ν ≥ 0, because friction (Hodge Laplacian) is exactly 0 on these flows |
| [Tao][t7], 2017 [S] | Every quadratic equation that keeps an energy sits inside the Euler equations of some space. "Evidence" for universality, he says, not a proof of it. [Part II][t8] [A]. | some compact manifold | 0 |

- **On the flat torus with friction, our setting, we found no Turing-complete flow.** The fourth paper gives bounded tapes only.
- These results are about where a particle goes, or whether a flow enters a region. **None says that smooth or not smooth is undecidable.**
- **In Lean: none found** for any of the six. We searched for the authors, Turing with fluid words, Beltrami, Reeb and contact forms.
  The nearest pieces: [Tau Ceti][tb] has the fading steady flows that papers 2 and 4 use, and [CSLib frontier][cs] has computation by differential equations, without fluids.

**For a page that joins the chapters,** two true sentences are safe. *A flow can carry a computation* (section 4, with the space named). *For one start, "smooth for ever"
can be confirmed by a finite calculation, if it is true* (sections 1 and 2). They are two separate facts, and neither says how long the calculation takes.
The page should make no link to the question P = NP.

[to]: https://github.com/Protonk/toromi/tree/21497d2c5f175259ac7baea1776362e619e45592
[p1]: https://github.com/Protonk/a-pulso/blob/2b29e5af7126a22dc2150f13db99ed2c0e0dbb26/APulso/SlowMode.lean#L82
[p2]: https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/FlowEnergy.lean#L79
[p3]: https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/LifetimeThreshold.lean#L86
[p4]: https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/GlobalControlTransport.lean#L119
[p5]: https://github.com/Protonk/a-pulso/blob/2b29e5af7126a22dc2150f13db99ed2c0e0dbb26/APulso/PlanarCoast.lean#L44
[t1]: https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/LifetimeGlobal.lean#L9
[t2]: https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/LifetimeComparisonLaw.lean#L65
[t3]: https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/LifetimeComparisonEnclosure.lean
[t4]: https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/LifetimeSearchComplete.lean#L101
[t5]: https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/LifetimeEndpoint.lean#L31
[t6]: https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/LifetimeSmoothReduction.lean#L16
[ap]: https://github.com/Protonk/a-pulso/tree/2b29e5af7126a22dc2150f13db99ed2c0e0dbb26
[bz]: https://github.com/lean-dojo/BlowupZoo/blob/4b2cf4d4bf75a5683efe83f14066b346d17455c1/NavierStokes/Unforced/Outline.lean
[tc]: https://github.com/TauCetiProject/TauCeti/blob/017645e1e702a05c75900a92601120c608b8fde3/TauCeti/Analysis/PDE/Incompressible/NavierStokesHsSolution/Existence.lean#L470
[tb]: https://github.com/TauCetiProject/TauCeti/blob/017645e1e702a05c75900a92601120c608b8fde3/TauCeti/Analysis/PDE/Incompressible/StationaryEuler.lean
[cs]: https://github.com/cslib-community/cslib-frontier/blob/f84aa21b4157c2dd8dd7d278ae16fc06500f6c0f/CslibFrontier/Computability/Complexity/Classes/ContinuousTime.lean
[ov]: https://arxiv.org/abs/2611.12862
[cc]: https://arxiv.org/abs/math/0607181
[dr]: https://arxiv.org/abs/math/0701341
[rs]: https://arxiv.org/abs/math/0701268
[mp]: https://arxiv.org/abs/1104.3832
[ms]: https://arxiv.org/abs/1405.3421
[mr]: https://arxiv.org/abs/1402.0487
[ls]: https://arxiv.org/abs/2609.16157
[c1]: https://arxiv.org/abs/1911.01963
[c2]: https://arxiv.org/abs/2012.12828
[c3]: https://arxiv.org/abs/2104.04356
[c4]: https://arxiv.org/abs/2111.03559
[c5]: https://arxiv.org/abs/2507.07696
[t7]: https://arxiv.org/abs/1707.07807
[t8]: https://arxiv.org/abs/1902.06313
