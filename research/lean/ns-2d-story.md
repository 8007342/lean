# Smooth Flows in the Plane Stay Smooth: The Proof in Plain Words

This note tells the story of the Lean 4 proof of Ladyzhenskaya's theorem on the periodic plane (`lean/LeanBoard/NS2D/Global.lean`, planned in `plan/ns-2d.md`).

> **What is proved.** Start with any smooth, incompressible fluid flow $u_0$ in the plane $\mathbb{R}^2$ that repeats every unit square $[0, 1]^2$. Turn on any positive viscosity $\nu > 0$ and no external force. Then there is a velocity field $v(x, t)$ and a pressure $p(x, t)$, both repeating on the same square and smooth ($C^\infty$) in space and time for all $t \ge 0$, that satisfy the Navier–Stokes equations from $u_0$. Combined with `periodic_uniqueness` (`lean/LeanBoard/Statements/PeriodicUniqueness.lean`), the velocity $v$ is also unique.

> **What is not proved.** This theorem is strictly two-dimensional. It says nothing about three-dimensional Navier–Stokes (the Clay Millennium Problem). Section 7 says where dimension 2 is used and what is missing in dimension 3.

---

## 1. Turning a Periodic Fluid into Waves

A flow that repeats on the unit square $[0, 1]^2$ is a sum of plane waves $e^{2\pi i k \cdot x}$, one for each integer frequency pair $k = (k_0, k_1) \in \mathbb{Z}^2$. Each frequency carries a two-component complex amplitude $\hat{u}(k) \in \mathbb{C}^2$.

Moving from physical space $x \in \mathbb{R}^2$ to frequency space $k \in \mathbb{Z}^2$ turns every differential operator into multiplication:

| In physical space | In frequency space |
|---|---|
| Real-valued flow $u(x) \in \mathbb{R}^2$ | Conjugate symmetry $\hat{u}(-k) = \overline{\hat{u}(k)}$ |
| Incompressibility $\nabla \cdot u = 0$ | Orthogonality $k \cdot \hat{u}(k) = 0$ at every frequency $k$ |
| Spatial derivative $\partial_j$ | Multiplication by $2\pi i k_j$ |
| Diffusion (Laplacian) $\nu \Delta u$ | Damping $-\nu (2\pi)^2 |k|^2 \hat{u}(k)$ |
| Smoothness ($C^\infty$) | Amplitudes decay faster than every power of $(1 + |k|^2)$ |

In the first step (`FourierBridge.lean`, L11), we take the smooth, periodic, divergence-free starting flow $u_0$ and compute its Fourier coefficients $\hat{u}_0(k)$ by integrating over the unit square. Integrating by parts $2p$ times along each coordinate axis pushes a factor of $(2\pi i k_j)^{2p}$ onto the coefficient while keeping the integral bounded, which proves rapid decay. Integrating by parts once turns $\nabla \cdot u_0 = 0$ into $k \cdot \hat{u}_0(k) = 0$. Mathlib's multivariate Fourier inversion theorem (`UnitAddTorus.hasSum_mFourier_series_apply_of_summable`) then guarantees that summing the waves back recovers $u_0(x)$ at every point.

---

## 2. Cutting the Infinite System Down to a Finite Box

The full Navier–Stokes equations couple every frequency $k$ to every pair of frequencies $m$ and $k - m$ through the quadratic advection term $(u \cdot \nabla) u$, whose $k$-th mode is a convolution sum over all $m \in \mathbb{Z}^2$. Pressure enforces incompressibility by projecting out the component parallel to $k$ at each mode (the Leray projection $P_k$).

An infinite system of coupled nonlinear differential equations is hard to solve directly. Instead, for each cutoff $N \in \mathbb{N}$, we restrict the fluid to the symmetric square of frequencies
$$B_N = \{ k \in \mathbb{Z}^2 \mid -N \le k_0 \le N,\; -N \le k_1 \le N \}.$$
Modes outside $B_N$ are set to zero, and the nonlinearity is projected back onto $B_N$ and made divergence-free by $P_k$.

Why a **symmetric** box? Because $-k \in B_N$ whenever $k \in B_N$. That single symmetry guarantees that the truncated nonlinearity preserves real-valued flows (`GalerkinCancel.lean`, L5a).

Now the truncated problem is an ordinary differential equation in a finite-dimensional Euclidean space (one complex vector per frequency in $B_N$) with a polynomial right-hand side. A local solution exists by Picard–Lindelöf (`GalerkinODE.lean`, L6). Could a finite-box solution still explode in finite time, the way $y' = y^2$ does?

No — because of **exact energy cancellation** (`GalerkinCancel.lean`, L5b). Even inside the finite box $B_N$, the nonlinear term transfers energy between frequencies without creating or destroying any total energy:
$$\operatorname{Re} \sum_{k \in B_N} \langle B_N(u, w)(k),\, w(k) \rangle = 0.$$
The proof is pure finite-sum algebra: rewrite the convolution with a skew-Hermitian kernel using $k \cdot \hat{u}(k) = 0$ and $\hat{u}(-k) = \overline{\hat{u}(k)}$, and the imaginary part vanishes. As a result, the total kinetic energy $\sum_{k \in B_N} |\hat{u}_N(k)|^2$ can only decrease under viscosity. Bounded energy prevents finite-time blowup, so the finite-box ODE has a smooth global solution $u_N(t)$ for every $N$ and all $t \ge 0$ (`GalerkinODE.lean`, L6).

---

## 3. Why 2D Never Blows Up: The Four-Step Regularity Ladder

To take the limit $N \to \infty$, we need bounds on the solutions $u_N(t)$ that **do not grow with $N$**. Because smoothness in space is rapid decay in frequency, we measure the $H^m$ size of a flow by the weighted sum
$$\|u\|_{H^m}^2 = \sum_{k \in \mathbb{Z}^2} (1 + |k|^2)^m |\hat{u}(k)|^2.$$
The proof climbs the entire ladder $m = 0 \to 1 \to 2 \to \text{all } m \to \text{all time derivatives}$, and each rung uses a different mechanism.

### Rung 1: Energy ($H^0$) and Enstrophy ($H^1$) — Zero Vortex Stretching (`AprioriH1.lean`, L7)
Differentiating any weighted sum $\sum_{k \in B_N} c(k) |\hat{u}_N(k)|^2$ along the Galerkin ODE gives a single master identity (`galerkin_weighted_hasDerivWithinAt`):
$$\frac{d}{dt} \sum_{k \in B_N} c(k) |\hat{u}_N(k)|^2 = -2\nu(2\pi)^2 \sum_{k \in B_N} c(k) |k|^2 |\hat{u}_N(k)|^2 - 2\operatorname{Re} \sum_{k \in B_N} c(k) \langle B_N(u_N, u_N)(k), \hat{u}_N(k) \rangle.$$

- Taking $c(k) = 1$ kills the nonlinear term by energy cancellation (L5b).
- Taking $c(k) = |k|^2$ measures **enstrophy** (the squared norm of the 2D vorticity $\omega = \partial_1 u_2 - \partial_2 u_1$). In two dimensions, vorticity is a scalar carried by the flow without stretching, and remarkably that exact cancellation survives the finite-box cutoff (`GalerkinCancel.lean`, L5c):
  $$\operatorname{Re} \sum_{k \in B_N} |k|^2 \langle B_N(u_N, u_N)(k), \hat{u}_N(k) \rangle = 0.$$

Both energy and enstrophy therefore decrease monotonically for every $N$, and integrating the viscous term gives a uniform-in-$N$ bound on $\sup_{t \in [0, T]} \|u_N(t)\|_{H^1}^2$ and $\int_0^T \|u_N(t)\|_{H^2}^2\,dt$. Viscosity does not act on the mean flow, the wave $k = 0$. Its part of the second bound comes from the energy, which is bounded on all of $[0, T]$.

### Rung 2: The Crucial $H^2$ Barrier (`AprioriH2.lean`, L8)
This is the hardest estimate in the proof. If you naively bound the nonlinear term at level $c(k) = |k|^4$ without cancellation, you get $Y' \le C Y^2$ (a Riccati equation, which blows up in finite time!).

To avoid that trap, `AprioriH2.lean` stays entirely on the Fourier side and exploits **commutator symmetrisation**:
1. Pair $B_N(u, u)$ with $|k|^4 \hat{u}(k)$ and subtract its complex conjugate. Because the advection kernel is skew-Hermitian, the top-order $|k|^4$ terms cancel identically (the Fourier twin of L5d, `galerkin_H2_top_cancel`), leaving only the difference $||k|^4 - |n|^4|$ between interacting frequencies $k$ and $n$.
2. An elementary algebraic inequality (`weight_le`) bounds $||k|^4 - |n|^4| \min(|k|, |n|)$ by a sum of products of one factor of order $|k - n|$ and two factors of order $|n|^2$ and $|k|^2$. Setting $a(k) = |k| |\hat{u}(k)|$ (whose $\ell^2$ norm is the already-bounded enstrophy $\sqrt{X}$) and $b(k) = |k|^2 |\hat{u}(k)|$ (whose $\ell^2$ norm is $\sqrt{Y}$), the entire nonlinear term reduces to the single trilinear sum
   $$F = \sum_{k, n \in B_N} a(k - n)\, b(n)\, b(k).$$
3. Now comes the **2D lattice count** (`trilinear_le`). Write $|k|_\infty = \max(|k_0|, |k_1|)$. In each term, order the two frequencies: say $|n|_\infty \le |k|_\infty$. A weighted Young inequality (`tri_pointwise`) bounds the term by
   $$\varepsilon\,\frac{1 + |k|_\infty}{1 + |n|_\infty}\, b(k)^2 + \frac{a(k - n)^2\, b(n)^2}{4\varepsilon}.$$
   The second part sums to at most a constant times $X Y / \varepsilon$: **linear** in $Y$, because the enstrophy $X$ is bounded. For the first part, add $1/(1 + |n|_\infty)$ over all $n$ in the square of radius $R = |k|_\infty$. In the plane only $8j$ lattice points have $|n|_\infty = j$, so the sum is at most $8(1 + R)$ (`sum_inv_supF_le`). That leaves $8 \varepsilon (1 + |k|_\infty)^2\, b(k)^2$, which the viscous dissipation $D = \sum |k|^6 |\hat{u}(k)|^2$ (together with $Y$) can absorb.

Choosing $\varepsilon = \nu \pi / 192$ absorbs the first part completely into viscosity, leaving the **linear** differential inequality
$$Y'(t) \le K Y(t) - \nu (2\pi)^2 D(t), \qquad K = \nu(2\pi)^2 + \frac{2304 E}{\nu},$$
where $E = \|u_0\|_{H^1}^2$ is independent of $N$. Multiplying by $e^{-Kt}$ shows $e^{-Kt} Y(t)$ is non-increasing, bounding both $\sup_{[0, T]} \|u_N\|_{H^2}^2$ and $\int_0^T \|u_N\|_{H^3}^2\,dt$ uniformly in $N$.

*(Note: The planned periodic Ladyzhenskaya inequality on $[0, 1]^2$ was also proved independently in `LadyzhenskayaTorus.lean` (L4), and is valuable in its own right; staying on the Fourier side in `AprioriH2.lean` avoided switching back and forth between physical space and Fourier modes.)*

### Rung 3: All Higher Spatial Norms $H^m$ (`SobolevTorus.lean` L3, `AprioriHm.lean` L9)
Once $H^2$ is bounded uniformly in $N$, every further rung $m \ge 2$ follows from it directly, without climbing one by one. In dimension 2, $\sum_{k \in \mathbb{Z}^2} (1 + |k|^2)^{-2} < \infty$ (`summable_sobolevWeight_neg_two`, L3a), which implies that $H^2$ controls the $\ell^1$ sum of Fourier coefficients (`l1_le_H2`, L3b) and yields a **tame product bound** (`advectMode_tame_bound`, L3c): for every $r \ge 2$,
$$\|(u \cdot \nabla) w\|_{H^r}^2 \le C_r \left( \|u\|_{H^2}^2 \|w\|_{H^{r+1}}^2 + \|u\|_{H^r}^2 \|w\|_{H^3}^2 \right).$$
Plugging this with $r = m$ into the weighted energy identity at level $m$ puts the top-order factor $\|u_N\|_{H^{m+1}}$ inside viscosity (via Young's inequality) and leaves a linear Grönwall inequality whose growth rate is governed by $\int_0^T \|u_N\|_{H^3}^2\,dt$, which is already bounded at Rung 2 (`galerkin_Hm_differential`). This gives uniform-in-$N$ bounds on every $H^m$ norm for $m \ge 2$; $m = 0, 1$ follow because the norms grow with $m$.

### Rung 4: All Time Derivatives $\partial_t^j u_N$ (`TimeDeriv.lean`, L10)
Because $u_N$ solves the Galerkin ODE $\partial_t u_N = \nu \Delta u_N - B_N(u_N, u_N)$, differentiating both sides $j$ times in time expresses $\partial_t^{j+1} u_N$ by the Leibniz rule as a finite linear combination of $\Delta(\partial_t^j u_N)$ and bilinear terms $B_N(\partial_t^p u_N, \partial_t^{j-p} u_N)$ with $p \le j$. Applying the tame product bound (L3c) inductively in $j$ gives uniform-in-$N$ bounds on **every** time derivative $\partial_t^j u_N$ in **every** spatial norm $H^m$ on $[0, T]$.

---

## 4. Sending the Box Size to Infinity (`Compactness.lean`, L12)

We now have a sequence of Galerkin solutions $u_N(t)$ ($N = 0, 1, 2, \dots$) with uniform-in-$N$ bounds on every mode, every spatial weight $(1 + |k|^2)^m$, and every time derivative $\partial_t^j u_N$. How do we extract a single limit trajectory $\hat{v}(t)$?

The Lean proof avoids heavy functional-analytic compactness machinery (no Rellich–Kondrachov, no Aubin–Lions, no weak-to-strong bootstrap) by using the uniform time-derivative bounds directly:

1. **Countable Cantor diagonalization.** List all tuples $(k, i, j, q)$ where $k \in \mathbb{Z}^2$ is a frequency, $i \in \{0, 1\}$ is a component, $j \in \mathbb{N}$ is a time-derivative order, and $q \in \mathbb{Q}_{\ge 0}$ is a nonnegative rational time. At each tuple, the sequence $N \mapsto \partial_t^j u_N(q)_i(k)$ lies in a fixed compact closed ball in $\mathbb{C}$. A Cantor diagonal argument extracts a single strictly increasing subsequence $\varphi(n)$ along which every tuple converges.
2. **Uniform Lipschitz extension to all real times $t \ge 0$.** Because the $(j+1)$-st time derivative is bounded uniformly in $n$ on $[0, T]$, the $j$-th derivative is uniformly Lipschitz on $[0, T]$. An $\varepsilon/3$ triangle inequality against a nearby rational $q$ proves that $\partial_t^j u_{\varphi(n)}(t)_i(k)$ is Cauchy — and hence converges to a limit $g_j(t)_i(k)$ — at **every** real $t \ge 0$, and the limit $g_j$ is continuous on $[0, \infty)$.
3. **Smoothness in time via the Fundamental Theorem of Calculus.** For each finite $n$,
   $$D_n^j(t) - D_n^j(0) = \int_0^t D_n^{j+1}(s)\,ds.$$
   Dominated convergence passes the limit inside the integral, giving $g_j(t) - g_j(0) = \int_0^t g_{j+1}(s)\,ds$. Differentiating this integral identity shows $g_j' = g_{j+1}$ on $[0, \infty)$ for every $j$. Setting $\hat{v} = g_0$, every mode $\tau \mapsto \hat{v}(\tau)_i(k)$ is therefore $C^\infty$ on $[0, \infty)$ with $j$-th derivative $g_j$.
4. **Uniform Sobolev bounds and summability.** On every finite subset $F \subset \mathbb{Z}^2$, the partial sum $\sum_{k \in F} (1 + |k|^2)^m |g_j(t)(k)|^2$ is the limit of the corresponding finite partial sums for $u_{\varphi(n)}$, hence bounded by the same constant $M$. Because all terms are nonnegative, bounding every finite partial sum proves both **summability** (`MemH m`) and the infinite-sum bound $\le M$ (`summable_of_sum_le`).
5. **Passing to the limit in the ODE.** Reality, incompressibility, and $\hat{v}(0) = \hat{u}_0$ pass to the limit mode-by-mode (once $\varphi(n) \ge \max(|k_0|, |k_1|)$, frequency $k$ lies inside $B_{\varphi(n)}$). In the nonlinear sum $\operatorname{advectMode}(u_{\varphi(n)}, u_{\varphi(n)})(k)$, the uniform $H^6$ bound dominates the $m$-th summand by $C(k) (1 + |m|^2)^{-2}$, which is summable in $m$ by L3a. Dominated convergence (`tendsto_tsum_of_dominated_convergence`) proves that $\hat{v}(t)$ satisfies the infinite-mode projected Navier–Stokes ODE for every $k \in \mathbb{Z}^2$ and $t \ge 0$.

---

## 5. Rebuilding the Velocity Field and the Pressure (`Modes.lean`, `Series.lean`, `ModeAlgebra.lean`, `Reconstruct.lean`, L13–L14)

Now we walk back from frequency space to physical space:
- Define the **velocity** by summing the Fourier series and taking its real part:
  $$v(x, t) = \operatorname{Re} \sum_{k \in \mathbb{Z}^2} \hat{v}(t)(k)\, e^{2\pi i k \cdot x}.$$
  Because $\hat{v}(t)$ satisfies the reality condition $\hat{v}(-k) = \overline{\hat{v}(k)}$, the imaginary part of the sum is identically zero (`evalScalar_im_eq_zero`), so real multiplication in physical space matches complex convolution in frequency space.
- Define the **pressure** explicitly by its Fourier coefficients (`pressureMode`):
  $$\hat{p}(t)(0) = 0, \qquad \hat{p}(t)(k) = \frac{i\, k \cdot \operatorname{advectMode}(\hat{v}(t), \hat{v}(t))(k)}{2\pi |k|^2} \quad (k \neq 0).$$
  The multiplier $|i k_j / (2\pi |k|^2)|$ is bounded by $1$ for every $k \in \mathbb{Z}^2$ (`norm_pressureFactor_le`), so $\hat{p}$ automatically inherits the same smooth-in-time rapid decay as $\operatorname{advectMode}(\hat{v}, \hat{v})$. Algebraically (`sub_lerayMode`), multiplying $\hat{p}(t)(k)$ by $2\pi i k$ gives back exactly **minus** the piece $(I - P_k)\operatorname{advectMode}(\hat{v}, \hat{v})(k)$ that the Leray projection removed, which is what $-\nabla p$ on the right-hand side needs.

To prove that $v$ and $p$ are jointly $C^\infty$ on $\mathbb{R}^2 \times [0, \infty)$ (including the boundary $t = 0$) and solve the PDE pointwise:
- `Series.lean` proves termwise differentiation and `ContDiffOn ℝ ∞` for infinite series on any convex `UniqueDiffOn` set (`hasFDerivWithinAt_tsum_of_convex` via the Mean Value Theorem and dominated convergence), and applies it to `SmoothModes` on $\mathbb{R}^2 \times [0, \infty)$.
- `ModeAlgebra.lean` shows that sums, polynomially bounded Fourier multipliers, and convolutions of `SmoothModes` stay `SmoothModes` (so both $\operatorname{advectMode}(\hat{v}, \hat{v})$ and $\hat{p}$ are `SmoothModes`, and Cauchy multiplication turns the product $(v \cdot \nabla) v$ into the convolution series).
- `Reconstruct.lean` puts the pieces together: termwise differentiation turns the infinite-mode ODE $\partial_t \hat{v} = \nu \Delta \hat{v} - P(\operatorname{advectMode}(\hat{v}, \hat{v}))$ into the pointwise identity
  $$\partial_t v + (v \cdot \nabla) v = \nu \Delta v - \nabla p$$
  at every $(x, t) \in \mathbb{R}^2 \times [0, \infty)$, with $\nabla \cdot v = 0$, $v(x, 0) = u_0(x)$, and both $v$ and $p$ 1-periodic and smooth.

Finally, `Global.lean` (L15) chains L11 (`initial_data_to_modes`), L12 (`diagonal_limit_modes`), and L13–L14 (`reconstruct_periodic_solution`) in three lines to prove `ns2d_global_regularity`.

---

## 6. Map of the 17 Lean Modules

All files live under `lean/LeanBoard/NS2D/` and share one definitions file (`Defs.lean`). The final theorem `ns2d_global_regularity` is stated using only the trusted `ClayNavierStokes` definitions from `lean/LeanBoard/Defs/ClayNavierStokes.lean`.

| Module | Role in the proof |
|---|---|
| `Defs.lean` | Shared Fourier types (`Freq`, `Mode2`, `sobolevNormSq`, `MemH`, `RapidDecay`, `lerayMode`, `advectMode`, `galerkinNonlin`, `IsGalerkinSol`, `evalMode`) |
| `Heat.lean` (L1) | Standalone heat semigroup on $\mathbb{T}^2$: semigroup law, $H^s$ contraction, strong continuity, infinite smoothing, modewise heat equation |
| `SobolevTorus.lean` (L3) | 2D lattice summability $\sum (1+|k|^2)^{-2} < \infty$, $H^2 \hookrightarrow \ell^1$, and the tame Moser product bound for $r \ge 2$ |
| `LadyzhenskayaTorus.lean` (L4) | Standalone 2D periodic Ladyzhenskaya inequality on $[0, 1)^2$ |
| `GalerkinCancel.lean` (L5) | Reality/incompressibility preservation plus exact finite-box energy, 2D enstrophy, and $H^2$ top-order cancellations |
| `GalerkinODE.lean` (L6) | Global existence on $[0, \infty)$ for every finite-box Galerkin system $N$ |
| `AprioriH1.lean` (L7) | Master weighted energy identity and uniform-in-$N$ $H^1$ / $L^2_t H^2_x$ bounds |
| `AprioriH2.lean` (L8) | Fourier commutator symmetrisation + 2D lattice-count trilinear bound closing the uniform $H^2$ / $L^2_t H^3_x$ estimate |
| `AprioriHm.lean` (L9) | One differential inequality for each $m \ge 2$: all uniform $H^m$ / $L^2_t H^{m+1}_x$ bounds |
| `TimeDeriv.lean` (L10) | Differentiating the Galerkin ODE inductively to bound all $\partial_t^j u_N$ in all $H^m$ uniformly in $N$ |
| `FourierBridge.lean` (L11) | Smooth 1-periodic divergence-free $u_0 \mapsto$ rapidly decaying real divergence-free modes recovering $u_0$ |
| `Compactness.lean` (L12) | Cantor diagonal over $(k, i, j, q)$ + uniform Lipschitz extension + limit FTC + dominated convergence in `advectMode` |
| `Modes.lean`, `Series.lean`, `ModeAlgebra.lean` (L13) | `SmoothModes` calculus: convex-set termwise `ContDiffOn ℝ ∞`, multipliers, and Cauchy-product convolutions |
| `Reconstruct.lean` (L13–L14) | Explicit Fourier pressure, pointwise PDE verification, divergence-free, periodicity, and smoothness |
| `Global.lean` (L15) | 3-line assembly of `ns2d_global_regularity` from L11, L12, and L13–L14 |

---

## 7. Why Dimension 2 Works — and Where Dimension 3 Breaks

One fact about the plane carries the proof:

**No vortex stretching (L5c → L7).** In 2D, the curl of $(u \cdot \nabla) u$ equals $(u \cdot \nabla) \omega$, so the enstrophy can never grow. In 3D, vorticity is a vector and gains a stretching term $(\omega \cdot \nabla) u$ that can amplify enstrophy, and no bound like the one in the plane is known. With an outside force it can become infinite: OpenAI published a Lean proof of such a blow-up in September 2026. Without a force there is a claim of a blow-up from November 2026 that has not been verified (`research/lean/millennium-formalisation-status.md`).

**The rest is not the obstacle.** The $H^2$ step (L8) counts the $8j$ lattice points on the edge of each square, so this particular argument is written for the plane. But the step itself has a 3D counterpart: if the enstrophy of a 3D flow stays bounded, a slightly different estimate, $\int |\nabla u|\,|\nabla^2 u|^2 \le C X^{1/2} Y^{1/4} D^{3/4}$, again gives a linear inequality for $Y$, and the flow stays smooth. That is classical. So what 3D lacks is the one bound that the plane gives for free.
