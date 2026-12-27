# Plan: The Next Large Navier–Stokes Goal (A6)

- **Date:** 2026-12-26
- **Author:** Antigravity (`macuahuitl/lean-5`, item A6 of `plan/fleet.md`)
- **Lean draft skeleton:** `lean/LeanBoard/Drafts/NSNext.lean` (all Phase 1 lemmas `M1`–`M12` and Phase 2 extension `E1`–`E4` stated and compiling; `M12` assembled without `sorry` from `M8`–`M11`)
- **Context:** After proving global smooth regularity for 2D periodic Navier–Stokes (`lean/LeanBoard/NS2D/Global.lean`), we compare three natural next large goals:
  1. **Local smooth solutions in 3D on the torus $\mathbb{T}^3$**
  2. **"Bounded enstrophy implies smooth" in 3D on $\mathbb{T}^3$** (regularity / continuation criterion)
  3. **Global smooth solutions for the 2D periodic Euler equations** ($\nu = 0$ on $\mathbb{T}^2$)

---

## 1. Three-Way Comparison

| Criterion | (1) 3D Local Smooth NS on $\mathbb{T}^3$ | (2) 3D Bounded Enstrophy $\Rightarrow$ Smooth on $\mathbb{T}^3$ | (3) 2D Periodic Euler ($\nu = 0$ on $\mathbb{T}^2$) |
|---|---|---|---|
| **Mathematical value** | Direct 3D milestone on the Clay `Space 3` periodic equations (Kato / Fujita–Kato local regularity, milestone 10/12 of `research/lean/millennium-formalisation-status.md`). Foundation for every 3D continuation or blowup criterion. | Directly formalises the key 3D claim in `research/lean/ns-2d-story.md` §7: *all of 3D regularity hangs on the enstrophy bound*. Equivalent to: finite-time blowup at $T^*$ forces $\sup_{t < T^*} \|\nabla v(t)\|_{L^2} = \infty$. | Famous classical theorem (Wolibner 1933 / Hölder 1933 / Kato 1967): inviscid 2D flows stay smooth globally, with double-exponential gradient growth. |
| **Mathematical dependencies** | **Self-contained** on `[0, T*]` via 3D Fourier–Galerkin + Riccati $H^2$ barrier. | **Depends on (1)** to extend a smooth solution past $T$ from its limit $v(\cdot, T)$, plus 3D periodic Ladyzhenskaya ($X^{1/2} Y^{1/4} D^{3/4}$) to close $H^2$ from $H^1$. | Needs three heavy new engines: parabolic max principle (if via $\nu \to 0^+$ of 2D NS) or characteristics, logarithmic Biot–Savart / Brézis–Gallouët–Wainger bound, and $H^m$ Kato–Ponce commutators for **every** $m \ge 3$ (no viscosity to absorb top derivatives). |
| **Reuse of `LeanBoard/NS2D/`** | **~80% direct lift** (`Fin 2` $\to$ `Fin 3`). Remarkably, $\sum_{k \in \mathbb{Z}^3} (1 + |k|^2)^{-2} < \infty$ **still converges** with exponent $-2$ (since $2 \cdot 2 = 4 > 3$), so $H^2(\mathbb{T}^3) \hookrightarrow \ell^1(\mathbb{Z}^3)$, the tame product bound, Galerkin energy cancellation, $H^m$/$\partial_t^j$ bounds, Cantor compactness, Fourier bridge, and smooth reconstruction all transfer almost verbatim. | Reuses all of (1) plus `LoomisWhitney.lean` / `SobolevSix.lean` (already proved in this repo!) to derive 3D periodic Ladyzhenskaya $\|f\|_{L^4}^4 \le C \|f\|_{L^2}(\|f\|_{L^2} + \|\nabla f\|_{L^2})^3$. | Reuses `NS2D/Global.lean` only if approached by vanishing viscosity $\nu \to 0^+$; Galerkin cannot preserve $\|\omega\|_{L^\infty}$, so `NS2D`'s Galerkin $H^m$ machinery cannot be reused directly. |
| **What Mathlib v4.37.1 already has** | `UnitAddTorus.mFourierBasis` for arbitrary `Fintype d` (`Fin 3` works out of the box!), `ODE/` Picard–Lindelöf & Grönwall, `SmoothSeries`, `Laplacian`. **Zero missing Mathlib infrastructure.** | Same as (1), plus `LoomisWhitney` / `SobolevSix` already in `LeanBoard`. **Zero missing Mathlib infrastructure.** | **Missing in Mathlib:** parabolic maximum principle, Calderón–Zygmund / Biot–Savart singular integral bounds on $\mathbb{T}^2$, Littlewood–Paley / Kato–Ponce commutators. |
| **Parallelisable pieces on Day 1** | **6 independent modules** (`M1` Heat3D, `M2` Leray3D, `M3` Sobolev3D, `M4` GalerkinCancel3D, `M8` FourierBridge3D, `M10` Series3D/ModeAlgebra3D). | **4 extra modules** after Phase 1 (`E1` 3D periodic Ladyzhenskaya, `E2` 3D $H^1 \to H^2$ linear Grönwall, `E3` continuation past $T$, `E4` final assembly). | Only 2–3 pieces can start before the singular-integral / commutator infrastructure is designed and frozen. |
| **Estimated total size & risk** | ~2,600–3,200 LOC (mostly clean 3D ports of `NS2D`); **low risk**, 1 genuinely new lemma (`M6` Riccati local $H^2$ time $T^*$). | ~1,200 LOC **on top of (1)**; **low-to-medium risk** (`E1` 3D periodic Ladyzhenskaya + gluing smooth solutions at $t = T$). | ~4,500–6,000 LOC; **high risk** (singular integrals and Kato–Ponce commutators in Lean). |

---

## 2. Recommendation: **Candidate (1) as Phase 1, immediately followed by Candidate (2) as Phase 2**

**We recommend Candidate (1) — Local Smooth Solutions for 3D Periodic Navier–Stokes on $\mathbb{T}^3$ — designed from the start so that Candidate (2) ("Bounded Enstrophy Implies Smooth Continuation" in 3D) snaps directly onto it as Phase 2.**

Why this beats choosing (2) alone or (3):
- Choosing (2) alone forces you to build (1) anyway (to extend the solution past time $T$ once $v(\cdot, T)$ is shown smooth). Splitting them into **Phase 1 = Local Smooth 3D Existence** and **Phase 2 = Enstrophy Continuation Criterion** delivers a complete, standalone, kernel-checkable 3D theorem at the end of Phase 1, then upgrades it to the classical 3D conditional-regularity theorem in Phase 2.
- Both phases stay 100% inside the trusted `ClayNavierStokes` vocabulary on `Space 3` (`lean/LeanBoard/Defs/ClayNavierStokes.lean`) and match the fleet's proven `draft_check.lua` workflow.
- Candidate (3) (2D Euler) is a great **later** project once someone wants to build singular integrals / Kato–Ponce commutators, or as a vanishing-viscosity follow-up to `NS2D/Global.lean`.

---

## 3. Why 3D Local Smooth Existence Works with Almost Zero New Machinery

The key mathematical surprise is that **the $H^2$ threshold works identically in 3D**:
1. **3D Lattice summability at exponent $-2$ (`M3a`):** For $k = (k_0, k_1, k_2) \in \mathbb{Z}^3$,
   $$(1 + |k|^2)^2 \ge (1 + k_0^2)^{2/3} (1 + k_1^2)^{2/3} (1 + k_2^2)^{2/3},$$
   and $\sum_{n \in \mathbb{Z}} (1 + n^2)^{-2/3} < \infty$ because $4/3 > 1$ (`Real.summable_one_div_nat_rpow`). Hence $\sum_{k \in \mathbb{Z}^3} (1 + |k|^2)^{-2} < \infty$, giving $H^2(\mathbb{T}^3) \hookrightarrow \ell^1(\mathbb{Z}^3)$ and the exact same tame product bound `advectMode3_tame_bound` for every $r \ge 2$!
2. **Riccati local barrier in $H^2$ (`M6`):** Unlike global 2D regularity, local 3D regularity does **not** need enstrophy conservation or a commutator cancellation at $H^2$. Using `M3c` at $r = 2$:
   $$\frac{d}{dt} \|u_N\|_{H^2}^2 + 2\nu(2\pi)^2 \|\nabla u_N\|_{H^2}^2 \le 2 \|B_N(u_N, u_N)\|_{H^2} \|u_N\|_{H^2} \le C \|u_N\|_{H^2}^2 \|u_N\|_{H^3}.$$
   With $Y_N = \|u_N\|_{H^2}^2$, $D_N = \|u_N\|_{H^3}^2$ the viscous term is $-2\nu(2\pi)^2 (D_N - Y_N)$, so a linear term in $Y_N$ stays. Young's inequality absorbs $\|u_N\|_{H^3}$ into viscosity and yields, with $a = \nu(2\pi)^2$, $K = a + 2C/a$ and $C$ the constant of `M3c` at $r = 2$,
   $$\frac{d}{dt} Y_N(t) + a\, D_N(t) \le K\, (1 + Y_N(t))^2, \qquad Y_N(0) \le Y_0 := \|u_0\|_{H^2}^2.$$
   Since $1/(1 + Y_N) + K t$ does not decrease (comparison with $y' = K y^2$, the exact reverse of `SquareBlowup.lean`), for every $N \in \mathbb{N}$ and every $t \in [0, T^*]$ with
   $$T^* := \frac{1}{2\, K\, (1 + Y_0)} > 0,$$
   we get $1 + Y_N(t) \le 2(1 + Y_0)$ and $\int_0^{T^*} D_N(t)\,dt \le M$ **uniformly in $N$**!
3. **Bootstrap & compactness on $[0, T^*]$ (`M7`–`M11`):** With $Y_N \le M$ and $\int_0^{T^*} D_N \le M$ uniform in $N$ on $[0, T^*]$, every $H^m$ ($m \ge 2$) and every $\partial_t^j u_N$ is bounded uniformly in $N$ on $[0, T^*]$ by linear Grönwall, Cantor diagonalization extracts a smooth limit $\hat{v}$ on $[0, T^*]$, and Fourier reconstruction yields `(v, p)` on $\mathbb{R}^3 \times [0, T^*]$.

---

## 4. Phase 1 Lemma Table: Local Smooth 3D Periodic Navier–Stokes (`M1`–`M12`)

All shared 3D definitions live in `lean/LeanBoard/NS3D/Defs.lean` (drafted in `lean/LeanBoard/Drafts/NSNext.lean`). **First 6 modules can start in parallel on Day 1.**

| ID | Lean declarations (`Drafts/NSNext.lean`) | Target file | Deps | Est. size | Parallel wave |
|---|---|---|---|---|---|
| **M1** | `heatFlow3_*` (semigroup, contraction, smoothing, ODE on $\mathbb{T}^3$) | `NS3D/Heat.lean` | none | ~180 LOC | Wave 1 (optional helper, like L1) |
| **M2** | `lerayMode3_*` (div-free, idempotent, self-adjoint, norm $\le 1$, gradient complement) | `NS3D/Leray.lean` | none | ~180 LOC | Wave 1 (optional helper, like L2) |
| **M3** | `summable_sobolevWeight3_neg_two`, `l1_le_H2_3d`, `advectMode3_tame_bound` | `NS3D/SobolevTorus.lean` | none | ~280 LOC | **Wave 1 (critical path)** |
| **M4** | `galerkinNonlin3_preserves`, `galerkin3_energy_cancel` | `NS3D/GalerkinCancel.lean` | none | ~180 LOC | **Wave 1 (critical path)** |
| **M5** | `galerkin3_global_ode` (global finite-box solutions on $[0, \infty)$ via energy cancel) | `NS3D/GalerkinODE.lean` | M4 | ~260 LOC | Wave 2 |
| **M6** | `galerkin3_local_H2_bound` (Riccati local time $T^* > 0$, uniform $L^\infty_{[0,T^*]} H^2 \cap L^2_{[0,T^*]} H^3$) | `NS3D/LocalH2.lean` | M3, M4, M5 | ~240 LOC | Wave 2 (the one new analytic proof) |
| **M7** | `galerkin3_local_Hm_bound`, `galerkin3_local_time_deriv_bound` (uniform $H^m$ and $\partial_t^j$ on $[0, T^*]$) | `NS3D/LocalBootstrap.lean` | M3, M6 | ~380 LOC | Wave 3 |
| **M8** | `initial_data_to_modes3` (smooth 1-periodic div-free $u_0 \in \mathbb{T}^3 \to$ rapid-decay modes) | `NS3D/FourierBridge.lean` | M3a | ~450 LOC | **Wave 1 (critical path)** |
| **M9** | `diagonal_limit_modes3` (Cantor diagonal + Lipschitz + limit FTC on $[0, T^*]$; includes `ContDiffOn` & `MemH`) | `NS3D/Compactness.lean` | M5, M7 | ~500 LOC | Wave 4 |
| **M10** | `SmoothModes3` calculus (`Modes`, `Series`, `ModeAlgebra` on $\mathbb{R}^3 \times [0, T^*]$) | `NS3D/Series.lean`, `NS3D/ModeAlgebra.lean` | M3a | ~450 LOC | **Wave 1 (critical path)** |
| **M11** | `reconstruct_local_solution3` (smooth 1-periodic $(v, p)$ on $\mathbb{R}^3 \times [0, T^*]$) | `NS3D/Reconstruct.lean` | M10 | ~320 LOC | Wave 2 (after M10) |
| **M12** | `ns3d_local_regularity` (3-line assembly from M8, M9, M11) | `NS3D/LocalGlobal.lean` | M8, M9, M11 | ~20 LOC | **Already assembled in draft** |

---

## 5. Phase 2: "Bounded Enstrophy Implies Smooth" in 3D (`X1`–`X9`, `E4`)

Statements: `lean/LeanBoard/Drafts/NSExtend.lean`. **The route changed.** The first plan went through $H^2$ and $H^m$ bounds up to $T$ (`E2`), a smooth limit at $T$ and a gluing there (`E3`). That needs the Fourier modes of the solution at all times. A local existence time that depends only on the $H^1$ norm makes all of this unnecessary:

1. **One time for all starts (`X2`, `X3`).** With $X, Y, D$ the squared $H^1, H^2, H^3$ norms and $a = \nu(2\pi)^2$: since $\sum_k (1+|k|^2)^{-7/4} < \infty$ in 3D, $(\sum_k |u_k|)^2 \le C(\eta Y + \eta^{-3} X)$ for every $\eta > 0$. This gives $X' + aY \le K(1+X)^5$, so $1 + X \le 2(1+R)$ up to $T = 1/(8K(1+R)^4)$, where $K$ depends only on $\nu$. On the same interval $Y' + aD \le (K' + K'Y)\,Y$ with $\int Y$ bounded, so linear Grönwall gives the $H^2$ hypothesis of `M7`.
2. **One bound for all times (`X5`, `X7`).** The energy never grows, and the enstrophy is bounded by assumption. By Parseval the $H^1$ norm of the modes of $v(\cdot, t_0)$ has one bound $R$ for all $t_0 < T$.
3. **Restart and glue (`X6`, `X8`, `X9`).** Restart at $t_0 = \max(0, T - \tau/2)$. The new solution equals the old one on $[t_0, T)$ by uniqueness on closed intervals, so the two glue in an open overlap. No limit at $T$ is needed. The pressures differ there by a function of time, so both are normalized by $p(x,t) - p(0,t)$. The target speaks only about the velocity, so this is allowed.

| ID | Lean declarations | File (`NS3D/`) | Deps | Size | State |
|---|---|---|---|---|---|
| **X1** | `galerkin3_local_H2_bound_uniform`, `barrier_bound` (comparison with a free power) | `LocalUniform.lean` | M6 | 99 | proved |
| **X2** | `galerkin3_local_H1_bound_uniform` | `LocalH1.lean` | X1 (barrier), M3 | 443 with X3 | proved |
| **X3** | `galerkin3_H2_bound_of_H1` | `LocalH1.lean` | M3, M7 (helpers) | with X2 | proved |
| **X4** | `diagonal_limit_modes3_on` (M9 on a given $[0, T]$; M9 follows from it and M6) | `Compactness.lean` | M5, M7 | small change to M9 | proved |
| **X5** | `initial_data_to_modes3_H1` (Parseval) | `InitialH1.lean` | M8 | 148 | proved |
| **X6** | `ns3d_local_regularity_uniform` (M12 with one time) | `Continuation.lean` | X2–X5, M11 | with E4 | proved |
| **X7** | `halfOpen_energy_le` | `TimeSet.lean` | none | 451 with X8, X9 | proved |
| **X8** | `local_uniqueness` (periodic uniqueness on $[0, T]$) | `TimeSet.lean` | none | with X7 | proved |
| **X9** | `glue_restart` | `TimeSet.lean` | X8 | with X7 | proved |
| **E4** | `ns3d_bounded_enstrophy_extends` (statement in `Drafts/NSNext.lean`) | `Continuation.lean` | X6, X7, X9 | 76 | proved |

`X1` answers the question of one time in $H^2$, but the final theorem uses only its barrier lemma. **E1** (`periodic_ladyzhenskaya_3d`, proved in `Ladyzhenskaya.lean`) is not used on this route. `E2` and `E3` of the first plan are not needed.

What the theorem says and does not say: a smooth periodic solution can stop being smooth at a time $T$ only if its enstrophy is unbounded on $[0, T)$. Whether the enstrophy of every solution without outside force stays bounded is not settled. In November 2026 Levent Alpöge and Tristan Buckmaster claimed a flow without outside force that breaks down. A part of their proof is not public yet, so it is not checked.

---

## 6. Key Traps Checked Before Freezing `Drafts/NSNext.lean`

1. **No `tsum = 0` divergence loophole (lesson from `NS2D` `ae58136`):** Every Sobolev bound in `M7`, `M9`, and `M11` carries **both** `MemH3 (m : ℝ) ...` and `sobolevNormSq3 (m : ℝ) ... ≤ M`, plus explicit `ContDiffOn ℝ ∞ (fun τ => v τ k i) (Icc 0 T)`.
2. **Closed interval `Icc 0 T` with `0 < T`:** On `Icc 0 T` (`0 < T`), `UniqueDiffOn ℝ (Icc 0 T)` holds (every point including `0` and `T` is a limit point inside `Icc 0 T`), and `Set.univ ×ˢ Icc 0 T` is convex, so `hasFDerivWithinAt_tsum_of_convex` works unchanged at both endpoints `t = 0` and `t = T`!
3. **Gluing derivatives at `t = T` in Phase 2 (`E3`):** When gluing a solution on `[0, T)` with a new local solution on `[T, T + δ]` starting from $v_T$, all right time derivatives $\partial_t^j$ at $t = T$ match all left time derivatives at $t = T$ automatically because both sides satisfy the exact same PDE $\partial_t v = \nu \Delta v - (v \cdot \nabla) v - \nabla p$ (so differentiating the PDE inductively expresses every $\partial_t^j v(\cdot, T)$ purely in terms of spatial derivatives of $v_T$!).
4. **3D $H^2$ Riccati trap is a *feature* in Phase 1, not a bug:** In 2D global regularity we had to eliminate $Y^2$ via L5d; in 3D local regularity (Phase 1), $Y' + aD \le K (1 + Y)^2$ directly produces the explicit positive existence time $T^* = 1 / (2 K (1 + Y_0))$ with no commutator needed! (Phase 2 then introduces the 3D commutator + E1 to replace $Y^2$ with the linear bound $C_\nu X^2 Y$.)
5. **3D Fourier–Sobolev `M3a` proof:** Use the 3-factor AM-GM / product inequality
   $$(1 + k_0^2 + k_1^2 + k_2^2)^2 \ge (1 + k_0^2)^{2/3} (1 + k_1^2)^{2/3} (1 + k_2^2)^{2/3}$$
   (since $(1 + a + b + c)^3 \ge (1 + a)(1 + b)(1 + c)$ for $a, b, c \ge 0$ — check: expanding $(1 + a + b + c)^3$ contains $1 + 3(a+b+c) + 6(ab+bc+ca) + 6abc \ge 1 + a + b + c + ab + bc + ca + abc = (1+a)(1+b)(1+c)$!!), then raise both sides to the $-2/3$ power and use `Real.summable_one_div_nat_rpow` with $p = 4/3 > 1$!
