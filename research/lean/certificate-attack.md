# Adversarial Audit: `space_certificate` (`work/4127-cprf` `26e07273`, board texts `work/4132-cent` `137b7fed`)

- **Date:** 2026-12-27
- **Auditor:** Antigravity (`macuahuitl/lean-5`)
- **Targets:** `lean/LeanBoard/Defs/ApproximateFlow.lean`, `lean/LeanBoard/Statements/SpaceCertificate.lean`, `lean/LeanBoard/Proofs/SpaceCertificate.lean`, `lean/LeanBoard/Certificate/{Sup,Space,Time,Theorem,Ball,Test,Example}.lean`, `plan/certificate.md`, and board texts (`lean/problems.json`, `lean/review-guide.json`, `lean/explain/ns-space-certificate.md` on `work/4132-cent`).

## Verdict: **SOUND**

No mathematical bugs, no vacuity, no degenerate time endpoints, and no `sorry` / custom `axiom` / `native_decide` / `admit` in `Certificate/`, `Defs/ApproximateFlow.lean`, or `Proofs/SpaceCertificate.lean` (only the expected `sorry` in `Statements/SpaceCertificate.lean`).

## Constants checked independently

- **`4G + 2H + nu`:**
  - Energy (`energy_rate`): `integral_box_viscous` drops `2 nu int <Delta e, e> <= 0`; pressure and both transport terms (`w` and `e`) vanish; `-(e.grad)w` gives `G X`; residual via Young (`c = nu/2`) gives `(nu/2) X + R/(2 nu)`, so `2 int <force, e> <= (2G + nu) X + R/nu`.
  - Steepness (`steepness_rate`): Green gives `1/2 S' = -int <dt e, Delta e>`; pressure drops out via `divergence_laplacian`; friction gives `-nu Q`; transport `w` gives `G S` via transpose quadratic form `form_le`; `(e.grad)w` gives `G S + H(X + S)` via `second_le` and `||e|| ||D_k e|| <= ||e||^2/3 + ||D_k e||^2`; `(e.grad)e` and residual consume `(3/4) nu Q + (1/4) nu Q = nu Q`.
  - Total (`total_rate`): `Y' <= (2G + nu) X + 4G S + 2H Y + 3R/nu <= (4G + 2H + nu) Y + 3R/nu`. Exact.
- **`3R / nu`:** `2 * R/(2 nu) = R/nu` from energy plus `2 * (R/nu)` from steepness (Young with `c = nu/4`). Exact.
- **`16 nu^2`:** `osc_sq_le` uses `SlowModes.sum_inv_freqNormSq3_sq_le` (`sum_{k != 0} |k|^{-4} <= 52`) to give `||e - c||^2 <= 52 / (2 pi)^4 * Q`; `52 / (2 pi)^4 ~= 0.03336 < 9/256 = 0.03516` (`osc_const_le`). With Young (`c = 3/8 * nu`), `int <(e.grad)e, Delta e> <= (9/256) Q / (3/2 * nu) * S + (3/8) nu Q = (3/(128 nu)) Q S + (3/8) nu Q`. At `S <= 16 nu^2`, this is `(3/8 + 3/8) nu Q = (3/4) nu Q`, leaving exactly `(1/4) nu Q` for the residual. Exact.

## Time endpoints, signs, and non-vacuity

- **Time positivity & endpoints:** `hT : (int ||u0||^2) / (2 nu^3) < T` forces `0 < T` in `space_certificate` / `certificate_global` (similarly in `certificate_global_log`; `certificate` and `certificate_const` take `hT : 0 < T`). Thus `UniqueDiffOn R (Icc 0 T)` holds, `residual nu T w q x t` uses genuine one-sided time derivatives at `t = 0, T` (not junk `0`), and `difference_eq` matches `derivWithin` on `Icc 0 S` with `Icc 0 T` for `0 < S <= T`.
- **Barrier step:** `dist_le_barrier` shifts strictly inside to `delta in (0, t)` via right-continuity from `dist v w 0 < B 0` and applies `image_le_of_deriv_right_lt_deriv_boundary'` on `Icc delta S` where `Ico delta S subset Ioo 0 S subset Ioo 0 T`.
- **Sign & norm checks:** `hG 0`, `hH 0`, `hR 0` at `0 in Icc 0 T` force `G, H, R >= 0`. `size` is the full `H^1` squared norm including the mean. `residual` matches `ClayNavierStokes` signs (`dt w + (w.grad)w - nu Delta w + grad q`).
- **Non-vacuity:** `Certificate/Example.lean` proves `not_exact` (`approx a` is not an exact solution for any pressure when `a != 0`) and invokes `ClayNavierStokes.space_certificate` directly in `gentle_global` with `R = 1/3 > 0`, `nu = 1`, `T = 7/100`.

## Minor non-blocking wording/doc nits

1. `lean/explain/ns-space-certificate.md` (`work/4132-cent`): *"The total steepness of the start is about $5.3$, and our theorem on little steepness allows only $1$."* compares two different norms: `5.3` (`0.54 pi^2 ~= 5.33`) is the Frobenius sum `sum_k int ||D_k u_0||^2`, while `ns3d_slow_global` bounds the operator-norm integral `int ||fderiv R u_0 x||^2 <= 1` (`gentle_steep` proves `> 1.7`). Both exceed `1`, so the conclusion holds; quoting `> 1.7` keeps the comparison in one norm.
2. `lean/problems.json` (`work/4132-cent`), `plain` for `ns-space-certificate`: omits "with friction (`nu > 0`)" and "without outside force" (both are already stated in `notes` and `explain`).
3. `plan/certificate.md` section 2 item 4: writes `S <= Y = B < 16 nu^2`, whereas `certificate` only requires weak `B <= 16 nu^2` (`hBlt`) and `steepness_rate` only requires weak `steepness e <= 16 nu^2`.
4. `Defs/ApproximateFlow.lean`: `IsApprox T w q` alone does not require `0 < T` (vacuous for `T < 0`, degenerate `derivWithin = 0` at `T = 0`); safe because every theorem forces `0 < T` and the docstring already notes this.
