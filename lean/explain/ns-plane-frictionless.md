by: Claude

Take a flow $u_0$ in the plane. It is smooth, it has no divergence, and it repeats with period $1$ in both directions. There is no friction and no outside force. We look for a velocity $v$ and a pressure $p$ that start from $u_0$ and stay smooth for all times $t \ge 0$.

This is known mathematics since 1933, by [Witold Wolibner](ref:paper-wolibner). The equations without friction are Euler’s. Clay’s prize problem asks for friction and is about space. This theorem is outside of it.

[With friction](ref:paper-ns-plane-global) the proof used that friction calms small waves. Nothing calms them here. The plan is to follow the spin of the fluid instead.

## A solution for a short time
lean: euler2_local

Write the flow as waves, keep finitely many, and let their number grow. This gives a solution [for a short time in space](ref:paper-ns-space-frictionless-short). A flow in the plane is a flow in space that does not depend on the third direction. Two smooth solutions with the same start are equal, so it never comes to depend on it.

One thing is important for later. The length of the short time depends only on one number, the size of the start and of its derivatives up to the third.

## The flow carries its spin along
lean: vorticity_carried

In the plane the vorticity is one number $\omega$ at each point. Without friction it obeys
$$\partial_t \omega + v\cdot\nabla\omega = 0.$$
So a small piece of fluid keeps its value of $\omega$ wherever it goes. If $|\omega| \le W$ at the start, then $|\omega| \le W$ at all times.

This step needs the plane. In space a flow can stretch its own vorticity.

## Why that is not enough yet
lean: gradient_log_bound

We need a bound on $\nabla v$, and $\omega$ is only one combination of its entries. A bound on $\omega$ alone does not bound $\nabla v$. It nearly does. With $G$ a bound for $|\nabla\omega|$, the proof shows
$$|\nabla v| \le C\,\bigl(\delta\,G + W\,(1 + \log(1/\delta))\bigr) \qquad\text{for every } 0 < \delta \le 1.$$
For large $G$ take $\delta = 1/G$. Then only the logarithm of $G$ is left. The proof uses means with the weights of a Gaussian bell, so it needs no theory of singular integrals.

## Fast growth, but no infinity
lean: carried_lt_barrier, euler2_apriori

How fast can $y = \max|\nabla\omega|$ grow? The equation for $\omega$, differentiated once, gives $y' \le |\nabla v|\,y$ up to a constant. With the bound above,
$$y' \le C\,y\,(1 + \log y).$$
[Growth that runs away](ref:finite-time-growth) comes from $y' = y^2$. This inequality allows less. Its solutions grow like $e^{e^{Ct}}$. That is very fast, but it is a number at every time.

The maximum may jump from place to place, so it has no derivative in the usual sense. The proof compares with a curve that the maximum can never touch. After $\nabla\omega$, the second derivatives follow in the same way, and with them the size that the first step needs.

## Join the pieces
lean: extend, every_time, global_of_every_time2

Fix any time $T$. Up to $T$ the size is bounded by one number. So the short time is the same after each restart, and finitely many restarts reach $T$.

This gives a solution up to $1$, one up to $2$, one up to $3$, and so on. They have the same start, so their velocities agree. Each pressure is set to $0$ at one point, and then the pressures agree too. Together they are one solution for all times.

## The statement, and a test
lean: plane_euler_global, euler_plane_global

The locked statement uses the definition from Clay’s problem, with $0$ for the viscosity. The definition asks nothing of the viscosity, so this is allowed. Then the friction term is $0$.

[A small test in Lean](ref:paper-euler-plane-test) takes two shear flows that cross. Each alone would stay as it is. Together they must change, so the theorem is not only about flows that stand still in time.

Close theorems in Lean were there before ours, [by Matei Coiculescu](ref:paper-coiculescu-plane) and [by Jianuo Xu](ref:paper-xu-plane). They treat the whole plane, not flows that repeat.

In space the same claim fails, if a proof of November 2026 is right: [some smooth flow breaks down](ref:paper-euler-breakdown).

[Another theorem here](ref:paper-ns-plane-friction-to-zero) says how close a flow with little friction stays to this one.
