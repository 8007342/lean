# When Can a Smooth Flow in Space Stop Being Smooth? The Proof in Plain Words

This note tells the story of the second 3D theorem, `ns3d_bounded_enstrophy_extends` (`lean/LeanBoard/NS3D/Continuation.lean`, planned in `plan/ns-next.md`, Phase 2). The first one, that every smooth start has a smooth solution for a short time, has its own note.

> **What is proved.** Take a smooth, incompressible flow in space that repeats on the unit cube, with viscosity $\nu > 0$ and no outside force. Suppose it is smooth for all times before $T$, and the integral of the squared gradient $\int |\nabla v|^2$ over one cube stays below some number $E$ on the whole interval $[0, T)$. Then the flow continues smoothly past $T$.
>
> **Turned around.** If a flow stops being smooth at a time $T$, then $\int |\nabla v|^2$ exceeds every bound before $T$.

> **What is not proved.** Nothing here says that $\int |\nabla v|^2$ stays bounded. Without outside force that is not settled. In November 2026 Levent Alpöge and Tristan Buckmaster claimed a flow without outside force that breaks down. A part of their proof is not public yet, so it is not checked.

The integral $\int |\nabla v|^2$ measures how strongly the fluid turns. For these flows it equals the integral of the squared vorticity, called the *enstrophy*. (The Lean statement measures the gradient by its operator norm. That changes the number by a factor of at most 3, so "bounded" means the same.)

The result is classical. This is a formal proof of it, not a new theorem.

---

## 1. The Idea: Restart Shortly Before the End

The short-time theorem alone does not help. From each time $t_0 < T$ it restarts the flow for *some* time, but that time could shrink as $t_0$ approaches $T$, and then the restarts never get past $T$.

So the proof first improves the short-time theorem: the time $\tau$ depends only on the viscosity and on one number,
$$R = \int |u_0|^2 + \int |\nabla u_0|^2 .$$
Every start with the same bound $R$ gets the same $\tau$ (`ns3d_local_regularity_uniform`).

For our flow one $R$ serves at all times before $T$:

- the energy $\int |v|^2$ never grows, because friction only removes it (`halfOpen_energy_le`);
- the gradient part is at most $E$, by assumption.

Now restart at $t_0 = T - \tau/2$, or at $0$ if that is negative. The new solution lives for the time $\tau$, so it reaches past $T$.

## 2. One Time for All Starts

As in the plane, the flow is written as a sum of waves $\hat u(k)$, $k \in \mathbb{Z}^3$, and cut off to finitely many. Write
$$X = \sum_k (1 + |k|^2)\,|\hat u(k)|^2, \qquad Y = \sum_k (1 + |k|^2)^2\,|\hat u(k)|^2 .$$
$X$ holds energy and gradient together; $Y$ also sees second derivatives. Friction works on $Y$; the nonlinear term $(u \cdot \nabla) u$ works against it. The question is which one wins.

The key is a bound on the sum of all wave amplitudes. For every $\eta > 0$,
$$\Big(\sum_k |\hat u(k)|\Big)^2 \le C\,(\eta\, Y + \eta^{-3} X).$$
It holds because $\sum_k (1 + |k|^2)^{-7/4}$ is finite in three dimensions. The factor $\eta$ is what matters: the part with $Y$ can be made so small that friction absorbs it. What remains (`LocalH1.lean`) is
$$X' + a\,Y \le K\,(1 + X)^5, \qquad a = \nu (2\pi)^2,$$
where $K$ depends only on $\nu$. The number of waves does not appear.

This inequality does not keep $X$ bounded for all time: $x' = x^5$ runs to infinity in finite time. But it cannot do so at once. If $X \le R'$ at the start, then $1 + X \le 2(1 + R')$ up to the time
$$\tau = \frac{1}{8 K (1 + R')^4},$$
and here $R'$ is $3R$, by Parseval's identity (`InitialH1.lean`). The classical exponent is 3. A cruder estimate made the proof shorter, and for this theorem any power will do.

On the same interval the bound on $X$ gives one on $Y$, and then on all higher derivatives, as in the short-time theorem. So the limit of the cut-off flows is a smooth solution on all of $[0, \tau]$.

## 3. The Two Solutions Are the Same Flow

Between $t_0$ and $T$ there are now two solutions, the old and the new one, equal at $t_0$. The integral of the squared difference $\int |v - w|^2$ is zero at $t_0$ and can grow at most in proportion to itself. So it stays zero (`local_uniqueness`). The project had this argument for all times at once; here it is needed on a short interval, up to a time before $T$ (`TimeSet.lean`).

## 4. Glueing, and a Trap With the Pressure

Use the old flow before $T$ and the new one from $T$ on. The two agree on the whole stretch from $t_0$ to $T$, not just at a point, so around every time one of them alone describes the result, and it is smooth.

The pressure needs care. The equations contain only its gradient, so the two pressures may differ by a function of time, and glued as they are they could jump at $T$. The proof subtracts from each pressure its value at the origin. After that they agree on the overlap (`NSOn.pressure_eq`). This is why the theorem promises the same *velocity* before $T$ and says nothing about the pressure.

No limit of the flow at $T$ is ever taken. The first plan did take one, and needed bounds on all derivatives up to $T$. The restart makes them unnecessary.

---

## 5. What It Does Not Say

- **It does not solve the Millennium Problem, and it is not half of a solution.** It names a quantity that must exceed every bound if a flow breaks down. It gives no way to keep that quantity bounded.
- **It does not say that a breakdown exists.** Whether a flow of this kind, without outside force, ever breaks down is not settled. In November 2026 Levent Alpöge and Tristan Buckmaster claimed a flow without outside force that breaks down. A part of their proof is not public yet, so it is not checked. The theorem is true either way. If none breaks down, the turned-around form speaks about nothing. If the claim holds, it speaks about their periodic flow.
- **It is about periodic flows without outside force.** Flows in all of space need another argument for the short-time step.
- **In the plane the assumption is free.** There the enstrophy cannot grow. In space a vortex can be stretched, which makes it spin faster, and the enstrophy can grow.

The theorem itself is not empty: `ContinuationTest.lean` checks that a flow that is not constant, one that starts as $(\sin 2\pi y, 0, 0)$, meets all of its conditions together.

## 6. Where to Find Each Step

| Step | File in `lean/LeanBoard/NS3D/` | Main theorem |
|---|---|---|
| Comparison with $y' = K y^{n+1}$ | `LocalUniform.lean` | `barrier_bound` |
| One time for all starts, then the bound on $Y$ | `LocalH1.lean` | `galerkin3_local_H1_bound_uniform`, `galerkin3_H2_bound_of_H1` |
| $X$ at the start, from energy and gradient | `InitialH1.lean` | `initial_data_to_modes3_H1` |
| The limit on a given interval | `Compactness.lean` | `diagonal_limit_modes3_on` |
| Energy, uniqueness, glueing | `TimeSet.lean` | `halfOpen_energy_le`, `local_uniqueness`, `glue_restart` |
| The theorem and its turned-around form | `Continuation.lean` | `ns3d_bounded_enstrophy_extends`, `ns3d_enstrophy_unbounded_of_not_extends` |
