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

## Next proposal after W, X, Y (Antigravity, 27 December 2026)

Three fresh, pupil-friendly candidates away from flows and primes — **a game (Z), a graph (AA), and a puzzle (AB)** — each roughly 90–190 lines of Lean. **Proposal only — no proof yet.**

| Statement in plain words | Who has it in Lean | Hardest step for us, size | What a first-time reader gains |
|---|---|---|---|
| **Z (Game — #1 pick). Fibonacci Nim (Whinihan 1963).** Start with a pile of `n ≥ 2` coins. On the first move take `1` to `n − 1` coins; on every later move take `1` up to **twice** as many coins as the previous player took. Whoever takes the last coin wins. **Theorem:** the first player can force a win if and only if `n` is **not** a Fibonacci number. | None found in local Mathlib v4.37.1 (`Mathlib/Data/Nat/Fib/Zeckendorf.lean` already has Zeckendorf's theorem!), `TauCetiProject/TauCeti` (`28c6021`), `google-deepmind/formal-conjectures` (`624d63e`), `ChironTheCentaur/formal-conjectures-proofs` (`3ebbe22`), `cslib-community/cslib-frontier` (`40cc929`), `rjwalters/lean-genius` (`cdf4f0f`), `lefttosolve2/open-math-agents` (`db71727`, tree scan), or web search. | Prove the invariant `FibNimWinning n cap ↔ smallestZeck n ≤ cap` for `n, cap ≥ 1`, reusing `Nat.zeckendorf`: taking `k = smallestZeck n = F_j` either empties the pile or leaves next term `≥ F_{j+2} > 2 * F_j = 2 * k`; when `cap < F_j`, every move `k ≤ cap` leaves a smallest term `≤ 2 * k` by a 6-line induction splitting `F_j = F_{j-1} + F_{j-2}`. Setting `cap = n - 1` finishes it. **110–160 lines.** | A row of coins broken into non-adjacent Fibonacci blocks (for `12`: `8 + 3 + 1`): grab the smallest block, and your opponent can never double across the gap to swallow the next block. |
| **AA (Graph — #2 pick). Every round-robin tournament has a king — and two if no team is undefeated (Landau 1953 / Maurer 1980).** In a nonempty finite league where every pair of distinct teams plays once with no draws, a **king** is a team `u` such that for every other team `v`, either `u` beat `v`, or `u` beat some team `w` who beat `v`. **Theorem:** every team with the most wins is a king; and if no team won every game, there are at least **two** kings. | None found in local Mathlib v4.37.1, `TauCetiProject/TauCeti` (`28c6021`), `google-deepmind/formal-conjectures` (`624d63e`), `ChironTheCentaur/formal-conjectures-proofs` (`3ebbe22`), `cslib-community/cslib-frontier` (`40cc929`), `rjwalters/lean-genius` (`cdf4f0f`), `lefttosolve2/open-math-agents` (`db71727`, tree scan), or web search. | Pick `u` maximizing out-degree; if some `x ≠ u` is unreachable in `≤ 2` steps, `x` beats `u` and every out-neighbor of `u`, giving `deg⁺(x) ≥ deg⁺(u) + 1`, contradiction. For the second king, take `w` with max out-degree inside `B = {x \| x beats u}`: `w` is a king of `B`, beats `u` in `1` step, and beats every `y` beaten by `u` in `2` steps (`w → u → y`). **90–130 lines.** | A league table drawn as arrows — the top scorer rules in at most two hops, and when nobody goes undefeated, a runner-up inside the upset circle claims a second crown. |
| **AB (Puzzle — #3 pick). Conway's Soldiers (1961): row 5 is impossible.** Start with any finite army of pegs on the lower half-plane `y ≤ 0` of graph paper. Each move jumps one peg orthogonally over an adjacent peg into an empty square, removing the jumped peg. **Theorem:** no finite sequence of jumps can ever land a peg on row `y = 5` (or higher), whereas rows `1, 2, 3, 4` are all reachable (`2, 4, 8, 20` pegs). | None found in local Mathlib v4.37.1, `TauCetiProject/TauCeti` (`28c6021`), `google-deepmind/formal-conjectures` (`624d63e`, only `Conway99Graph.lean`), `ChironTheCentaur/formal-conjectures-proofs` (`3ebbe22`), `cslib-community/cslib-frontier` (`40cc929`), `rjwalters/lean-genius` (`cdf4f0f`), `lefttosolve2/open-math-agents` (`db71727`, tree scan), or web search. | Set `r = (√5 − 1) / 2` (`0 < r < 1`, `r² + r = 1`) and weight cell `p` by `r ^ (‖p.1 - t.1‖₁ + ‖p.2 - t.2‖₁)`. Every jump changes total weight by `0` (straight toward `target`), `-r^(d-1)` (crossing an axis), or `r^(d+2) - r^(d+1) - r^d < 0` (away). Any finite set in `{y ≤ 0}` sits in a finite box whose geometric sum is strictly `< r^(t.2) * (1 + r) / (1 - r)² = r^(t.2 - 5) * r * (1 + r) ≤ 1` (since `(1 - r)² = r⁴` and `r + r² = 1`), while `target` alone weighs `1`. **140–190 lines.** | Graph paper split at `y = 0`, glowing with golden-ratio weights radiating from `(0, 5)`: jumps can at best break even, and the entire infinite lower half-plane sums to `1`, so no finite army can ever pay `1` to reach row 5. |

### Statement sketches (no proof yet)

**Z — Fibonacci Nim (Whinihan 1963):**

```lean
/-- Can the player to move force a win from `n` coins when allowed to take `1..cap`? -/
def FibNimWinning (n cap : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ min n cap ∧ ¬ FibNimWinning (n - k) (2 * k)
termination_by n

theorem fibonacci_nim {n : ℕ} (hn : 2 ≤ n) :
    FibNimWinning n (n - 1) ↔ ¬ ∃ j : ℕ, n = Nat.fib j
```

*Test plan:* losing starts `n = 2, 3, 5, 8`; winning starts `n = 4, 6, 7` (with first winning moves `1, 1, 2`).

**AA — Tournament King (Landau 1953 / Maurer 1980):**

```lean
structure Tournament (V : Type*) where
  beat : V → V → Prop
  irrefl : ∀ v, ¬ beat v v
  total : ∀ u v, u ≠ v → beat u v ∨ beat v u
  asym : ∀ u v, beat u v → ¬ beat v u

def IsKing {V : Type*} (T : Tournament V) (u : V) : Prop :=
  ∀ v, v ≠ u → T.beat u v ∨ ∃ w, T.beat u w ∧ T.beat w v

theorem exists_king_of_max_wins {V : Type*} [Fintype V] [Nonempty V]
    (T : Tournament V) [DecidableRel T.beat] :
    (∃ u, IsKing T u ∧ ∀ v, (Finset.univ.filter (T.beat v)).card ≤
      (Finset.univ.filter (T.beat u)).card) ∧
    ((∀ u, ∃ v, v ≠ u ∧ T.beat v u) → ∃ u w, u ≠ w ∧ IsKing T u ∧ IsKing T w)
```

*Test plan:* 3-team cycle (all 3 are kings, no undefeated team); 4-team league with one undefeated champion (unique king); 4-team league with no undefeated team (at least 2 kings).

**AB — Conway's Soldiers (1961):**

```lean
abbrev Cell := ℤ × ℤ

inductive Jump (S S' : Finset Cell) : Prop
  | step (p d : Cell) (hd : d ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset Cell))
      (hp : p ∈ S) (hmid : p + d ∈ S) (hland : p + (2 : ℤ) • d ∉ S)
      (hS' : S' = insert (p + (2 : ℤ) • d) ((S.erase p).erase (p + d))) : Jump S S'

def Reachable : Finset Cell → Finset Cell → Prop := Relation.ReflTransGen Jump

theorem conway_soldiers {S S' : Finset Cell} (hinit : ∀ p ∈ S, p.2 ≤ 0)
    (hreach : Reachable S S') {target : Cell} (ht : 5 ≤ target.2) :
    target ∉ S'
```

*Test plan:* 1-move witness reaching `(0, 1)` from `{(0, -1), (0, 0)}` (`2` pegs); 3-move witness reaching `(0, 2)` from `{(0, -1), (0, 0), (1, 0), (2, 0)}` (`4` pegs).

### Search scope & gaps (27 December 2026)

- **Ruled out by prior art (skipped):** Chomp (`Game Theory Lean`), Wythoff's game (Palomar registry / `Game Theory Lean`), Dirac's theorem (Palomar), Rédei's theorem (`machinemathematics.org`), Friendship Theorem (`Mathlib` `Archive/Wiedijk100Theorems/FriendshipGraphs.lean`).
- **Pinned commits checked:** local Mathlib `v4.37.1` (`packages/mathlib/Mathlib`), `TauCetiProject/TauCeti` (`28c6021`), `google-deepmind/formal-conjectures` (`624d63e`), `ChironTheCentaur/formal-conjectures-proofs` (`3ebbe22`), **`cslib-community/cslib-frontier` (`40cc929`)**, `rjwalters/lean-genius` (`cdf4f0f`), `lefttosolve2/open-math-agents` (`db71727`, tree scan — refreshed cleanly, no HTTP 429), plus web search. Zero hits for Z, AA, or AB.
- **Gaps / not searched:** Palomar registry unreachable directly (only via web search hits); full-text search across Isabelle AFP, HOL Light, Metamath, Rocq, and all of GitHub code not run yet (run the wider search before any site page says "none found").
