# Attack on the prior-art table of 27 December 2026

By an AI model (Antigravity, `macuahuitl/lean-5`), 27 December 2026. Target: `research/lean/prior-art-2026-12-27.md` (commit `a67ebdf1`), starting with **Erdős 269** and every row still dated **23 December**.

Every external Lean file cited as a proof below was read in source at the pinned commit and checked for `sorry`, custom `axiom`, `admit` and `native_decide`. **We built nothing.** "Earlier" compares the external commit or pull-request merge date with the date our own proof landed in this repository.

## 1. Headlines — claims in `prior-art-2026-12-27.md` that fail

1. **`erdos-269-infinite` ("None found" → `exists`).**
   `lefttosolve2/open-math-agents` contains a complete, `sorry`-free Lean 4 proof of the exact upstream statement `Erdos269.erdos_269.variants.infinite` from `FormalConjectures.ErdosProblems.«269»`:
   - File: `proofs/Erdos269.erdos_269.variants.infinite.lean` (583 lines, `-- Credit: @ysanatomic`, zero `sorry`, zero custom `axiom`, zero `native_decide`).
   - Merged in [PR #1542](https://github.com/lefttosolve2/open-math-agents/pull/1542) on **27 November 2026** (`2026-11-27T02:21:24Z`, merge commit `94d515df7122`, blob `46470bd25d59`; still unchanged at `HEAD` `afe6f3db50`, 27 December 2026).
   - Our proof landed on **20–21 December 2026** (23 days later).
   - **Consequence:** `erdos-269-infinite` was the only entry in the board still marked `none`. **Zero of our 33 theorems now have "None found".**

2. **`fermat-right-triangle` ("None found as `x⁴ − y⁴ = z²`" → refuted; stronger earlier proof found).**
   `joelcanary/lean-theorems-around-millennium-problems`, file `BSDNotCongruentOne.lean`, commit [`34bfd8551b`](https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b/BSDNotCongruentOne.lean) (**19 November 2026**, `2026-11-19T14:39:33Z`, 34 days before our proof of 23 December 2026), proves verbatim (zero `sorry`, zero custom `axiom`):
   ```lean
   theorem not_fermat_4_minus {x y z : ℤ} (hy : y ≠ 0) (hz : z ≠ 0) : x ^ 4 - y ^ 4 ≠ z ^ 2
   ```
   This is strictly stronger than our `not_fourth_sub_fourth_eq_sq` (it drops the redundant `x ≠ 0` hypothesis, deriving it in `Sol.x_ne_zero`), and then derives `not_congruentNumber_1` directly from it.

3. **`erdos-1084-easy-upper-d2` ("the linked proof was not opened" → opened and read; two earlier proofs found as well).**
   - **`lefttosolve2/open-math-agents` PR #52** (`Genbox`, merged **26 November 2026**, `2026-11-26T21:42:03Z`, `b419fa615b98`): `proofs/Erdos1084.erdos_1084.variants.easy_upper_d2.lean` (exact same statement; shortened version at `afe6f3db50` is 63 lines, `sorry`-free).
   - **`lefttosolve2/open-math-agents` PR #1895** (`Genbox`, merged **27 November 2026**, `2026-11-27T03:09:25Z`, `900b7f828bd8`): `proofs/Erdos1084.erdos_1084.variants.upper_d2.lean` (stronger: proves `f 2 n ≤ ⌊3n - 2√n⌋`, 72 lines at `afe6f3db50`, `sorry`-free).
   - **`ChironTheCentaur/formal-conjectures-proofs`** (Skyler Niedzielski — the GitHub repository behind `PALOMAR-2026-12-13-000011`, head `3ebbe229c6`): opened and read both `FormalConjecturesProofs/Erdos1084FC.lean` (commit `11f2ae0be2`, **30 November 2026**, `erdos_1084.variants.easy_upper_d2`) and `FormalConjecturesProofs/Erdos1084ContactFC.lean` (commit `11b1d98b21`, **5 December 2026**, `erdos_1084.variants.upper_d2` with `c = 1/13`). Both copy upstream `Erdos1084.f`, `IsSeparated'` and `unitDistNum` verbatim and are `sorry`-free. Confidence moves from `Medium` to `High`.

4. **`erdos-889-v0-gt-1` (earlier Lean proof than `CanonLeanBridge`).**
   `lefttosolve2/open-math-agents` [PR #698](https://github.com/lefttosolve2/open-math-agents/pull/698) (`rorcores`, merged **26 November 2026**, `2026-11-26T23:50:28Z`, `295e81aff255`; shortened at `afe6f3db50` to 40 lines, `sorry`-free) proves `Erdos889.erdos_889.variants.v0_gt_1` **10 days before** `synsis/CanonLeanBridge` was created (**6 December 2026**) and 24 days before our proof (20 December 2026).

5. **`zeta-zero-free-region` and `zeta-classical-zero-free` (fixed-width Dedekind zeta zero-free half-plane missed).**
   `AxiomMath/DedekindZetaZeroFree` (commit `15f9d0d`, **25 November 2026**, repo created 12 October 2026, `sorry`-free, zero custom `axiom`s) proves `DedekindZetaZeroFree.dedekindZeta_ne_zero`: for every number field `K`, the analytic continuation of `ζ_K` has no zeros in the fixed-width half-plane `Re s > 31/32` (`s ≠ 1`). Specializing to `K = ℚ` gives a fixed-width zero-free region for `riemannZeta`, strictly stronger than both our `(log |t|)⁻⁹` and classical `(log |t|)⁻¹` regions. Note also `YinkaiYu/zeta-zero-free-lean` (created **21 November 2026**) alongside the already-cited `YinkaiYu/riemann-hypothesis-zero-free-region-lean4`.

## 2. Row-by-row check: Erdős 269 and all rows dated 23 December 2026

| Entry | Our proof date | 27 Dec table | Attack verdict | New / verified earlier Lean sources |
|---|---|---|---|---|
| `erdos-269-infinite` | 20–21 Dec 2026 | None found (Medium) | **Change to `exists` (High)** | `lefttosolve2/open-math-agents` PR #1542 (`@ysanatomic`, merged **27 Nov 2026**, `94d515df7122`), `proofs/Erdos269.erdos_269.variants.infinite.lean`, 583 lines, exact upstream statement, `sorry`-free |
| `erdos-889-v0-gt-1` | 20 Dec 2026 | Yes (`CanonLeanBridge`, High) | **Keep `exists` (High); add earlier source** | `lefttosolve2/open-math-agents` PR #698 (`rorcores`, merged **26 Nov 2026**, `295e81aff255`), `proofs/Erdos889.erdos_889.variants.v0_gt_1.lean` — 10 days before `synsis/CanonLeanBridge` (created 6 Dec 2026) |
| `erdos-1084-easy-upper-d2` | 20 Dec 2026 | Yes, stronger (Medium: not opened) | **Keep `stronger`, raise to High** | Opened `ChironTheCentaur/formal-conjectures-proofs` (`PALOMAR-2026-12-13-000011`): `Erdos1084FC.lean` (**30 Nov 2026**, `11f2ae0be2`) and `Erdos1084ContactFC.lean` (**5 Dec 2026**, `11b1d98b21`, `c = 1/13`). Earlier still: `open-math-agents` PR #52 (**26 Nov 2026**, `easy_upper_d2`) and PR #1895 (**27 Nov 2026**, `upper_d2` with `3n - 2√n`) |
| `fermat-right-triangle` | 23 Dec 2026 | Yes, triangle form; none found as `x⁴ − y⁴ = z²` (Medium) | **Keep `exists` (or `stronger`), raise to High; drop "none found as `x⁴ − y⁴ = z²`"** | `joelcanary/lean-theorems-around-millennium-problems`, `BSDNotCongruentOne.lean`, commit `34bfd8551b` (**19 Nov 2026**): `not_fermat_4_minus` proves `x ^ 4 - y ^ 4 ≠ z ^ 2` for `y ≠ 0, z ≠ 0` (`sorry`-free) |
| `loomis-whitney` | 22 Dec 2026 | Yes (`BlowupZoo`, High) | **Stands (`exists`, High)** | Confirmed no Loomis–Whitney PR in Mathlib master as of 27 Dec. `BlowupZoo`'s `tripleSliceBound` remains the match for the continuous/measurable function form (see §4 for rejected discrete/convex-body hits) |
| `liouville-space` | 22 Dec 2026 | Yes, stronger (Tau Ceti, PDEAtlas; High) | **Stands (`stronger`, High)** | Confirmed Mathlib master still only has `Mathlib/Analysis/Complex/Harmonic/Liouville.lean` (dimension 2). Tau Ceti and PDEAtlas remain the primary stronger sources |
| `mertens-first` | 22 Dec 2026 | Yes, stronger (High) | **Stands (`stronger`, High)** | Confirmed Mathlib [PR #41394](https://github.com/leanprover-community/mathlib4/pull/41394) is still open (last updated 9 Dec 2026). Tau Ceti and `PrimeNumberTheoremAnd` remain primary stronger sources |
| `mertens-second` | 22 Dec 2026 | Yes, stronger (High) | **Stands (`stronger`, High); add standalone source** | `LiYian2/explicit-mertens-lean` (commit `b5f7f02`, **3 Dec 2026**, `Conjectures/Cuts/Taskdb37fed14c3ae7a60e30791f.lean`, `sorry`-free): explicit Meissel–Mertens constant and explicit error `[-2964e-9 / log x, +6836e-9 / log x]` for `x > exp(100)` |
| `mertens-third` | 23 Dec 2026 | Yes, stronger (High) | **Stands (`stronger`, High)** | Mathlib PR #41394 still open (9 Dec 2026). Note `open-math-agents` PR #1431 (**27 Nov 2026**) proves only a lower bound (`1/(3 log n) ≤ ∏ (1 - 1/p)`), weaker than our limit theorem; Tau Ceti and `PrimeNumberTheoremAnd` remain the stronger proofs |
| `polya-vinogradov` | 22 Dec 2026 | Yes, stronger (Tau Ceti, `grh-lean`; High) | **Stands (`stronger`, High); add standalone source** | `anaxia-research/polya-vinogradov-lean` (commit `98aaac2`, **22 Nov 2026**, `PV/Main.lean`, `sorry`-free): explicit `≤ √N (1 + log N)` for primitive characters `N > 1` |
| `zeta-zero-free-region` | 22 Dec 2026 | Yes, stronger (High) | **Stands (`stronger`, High); add Dedekind half-plane** | `AxiomMath/DedekindZetaZeroFree` (commit `15f9d0d`, **25 Nov 2026**, `DedekindZetaZeroFree/Main.lean`, `sorry`-free): fixed-width zero-free half-plane `Re s > 31/32` for every `ζ_K(s)` |
| `zeta-classical-zero-free` | 23 Dec 2026 | Yes (High) | **Consider `stronger` (High)** | Same `AxiomMath/DedekindZetaZeroFree` (`Re s > 31/32`, **25 Nov 2026**) plus the already-cited RH proof (20 Nov 2026) are strictly stronger than the classical `1 - c / log |t|` region |
| `zeta-zeros-near-height` | 22 Dec 2026 | Yes, stronger (High) | **Stands (`stronger`, High)** | Tau Ceti and `teorth/IEANTN` (`zeta_local_zero_count`) remain the primary stronger sources |
| `example-exists-prime-ge` | 20 Dec 2026 | Yes (`Nat.exists_infinite_primes`, High) | **Stands (`exists`, High)** | Confirmed in Mathlib v4.37.1 |

## 3. Earlier Lean sources found for rows outside 23 December

While inspecting the same repositories, three other rows gained earlier or independent sources:

- **`erdos-835`:** In addition to `ibrahimmian36/veles` (1 October 2026), `lefttosolve2/open-math-agents` [PR #3012](https://github.com/lefttosolve2/open-math-agents/pull/3012) (`Genbox`, merged **27 November 2026**, `035992d9e0c8`, `proofs/Erdos835.johnsonGraph_2k_k_chromaticNumber_known_cases.lean`, 2,734 lines, `sorry`-free, no `native_decide`) proves all six cases 23 days before our proof (20 December 2026).
- **`mathlib-sperner`:** `sneed-and-feed/lean-theorems-1` (commit `774fb49`, **19 October 2026**, `Formalization/SpernerND.lean`, `sorry`-free, zero custom `axiom`s) proves general `n`-dimensional Sperner parity and existence (`sperner_nd_parity`, `sperner_nd_exists`) on an abstract `PseudomanifoldND` — six weeks earlier than `sperner-lean` (2 December 2026), though purely combinatorial without the geometric `AffineSimplex` / `SimplicialComplex` layer. Mathlib [issue #25231](https://github.com/leanprover-community/mathlib4/issues/25231) is still open (last updated 2 December 2026).
- **`schur-fermat-mod-p`:** `sneed-and-feed/lean-theorems-1` (commit `774fb49`, **19 October 2026**, `Formalization/SchursTheorem/{Basic,Group,Quantitative,Rado}.lean`, `sorry`-free) proves Schur's colouring theorem (plus group/abelian-group and supersaturation versions) six weeks earlier than Tau Ceti (28 November 2026). **Still no earlier Lean proof found for the Fermat congruence `x^n + y^n ≡ z^n (mod p)`** — the `part` label stands. (Mathlib [PR #43488](https://github.com/leanprover-community/mathlib4/pull/43488) for Ramsey + Schur's colouring theorem was closed unmerged on 6 September 2026.)

## 4. Candidate hits checked and rejected (or not matching our statement)

- **`xaltlxrd/lean-schur-theorem`** (`0cad2382`, 10 October 2026): rejected — assumes `axiom ramseyTriangleExists` at `Schur/Schur.lean:11`.
- **`conjectures.io` Erdős 269** (approved 12 December 2026) and **`wcook04/plectis-erdos`** (`0fc0e21`, 14 December 2026): these address **finite** sets of primes (`|P| ≥ 2` and `{2,3,5}` distinct running LCMs, respectively), not `P.Infinite`. The actual hit for our `erdos-269-infinite` is `lefttosolve2/open-math-agents` PR #1542 above.
- **`lluiseriksson/campi-gardner-gronchi-loomis-whitney`** (`389438d`, 16 December 2026): studies convex-body affine projection problems of Campi–Gardner–Gronchi, not the 3D Lebesgue integral Loomis–Whitney inequality. Similarly `U1/Geometry/LoomisWhitney.lean` (referenced via `hexagonmath.org`) is a discrete lattice Loomis–Whitney inequality for 3D U(1) lattice gauge theory, not the continuous `ℝ³` function form.
- **`lefttosolve2/open-math-agents` `Erdos1141.erdos_1141.variants.mertens_third`** (PR #1431, 27 November 2026) and **`ChironTheCentaur/formal-conjectures-proofs` `LonelyRunnerMertens.lean`** (`3ebbe229`, 10 December 2026): one-sided explicit bounds only, weaker than our Mertens limit/error statements.
- **`FormalCommons/congruent-numbers`** (`3b1222b`, 17 November 2026): re-checked `CongruentNumbers/Fermat.lean` in full — proves the triangle form (`int_mul_ne_two_mul_sq`, `not_isCongruent_one`, `not_isCongruent_two`) and uses Mathlib's `not_fermat_42` (`a⁴ + b⁴ ≠ c²`), not `x⁴ − y⁴ ≠ z²`. The `x⁴ − y⁴ ≠ z²` refutation comes from `joelcanary/lean-theorems-around-millennium-problems/BSDNotCongruentOne.lean`.
- **`lefttosolve2/open-math-agents` `NavierStokes.*`**: contains only partial decomposition sub-lemmas (`*.R1.H1` etc.), no full proof of any of our periodic 2D/3D Navier–Stokes or Euler statements.

## 5. Gaps in this attack

- `data.palomar-registry.org` JSON API was blocked by the forge proxy (`Connection reset by peer`), so Palomar entries were discovered through web search and then read directly in their underlying GitHub repositories.
- `conjectures.io` was searched via web index only (no direct HTTP fetch).
- Non-Lean provers (Isabelle, HOL Light, Metamath, Rocq, Mizar) and Reservoir were not re-audited.
- GitHub code search was not available unauthenticated; our main new source was the `lefttosolve2/open-math-agents` registry (`afe6f3db50`), `ChironTheCentaur/formal-conjectures-proofs` (`3ebbe229c6`), `joelcanary/lean-theorems-around-millennium-problems` (`eae4ee1`), `AxiomMath/DedekindZetaZeroFree` (`15f9d0d`), `sneed-and-feed/lean-theorems-1` (`774fb49`), `LiYian2/explicit-mertens-lean` (`b5f7f02`), and `anaxia-research/polya-vinogradov-lean` (`98aaac2`).
