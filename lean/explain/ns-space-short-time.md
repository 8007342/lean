by: Claude

Take a flow $u_0$ in space. It is smooth, it has no divergence, and it repeats with period $1$ in every direction. Let the viscosity be $\nu > 0$, with no outside force. We look for a time $T > 0$, a velocity $v$ and a pressure $p$. They start from $u_0$ and stay smooth for $0 \le t \le T$.

This is known mathematics, and [Clay’s text on the prize problem](ref:paper-clay-short-time) says so. The prize problem asks about all times. Nothing here answers it.

The plan: write the flow as a sum of waves, keep only finitely many of them, and solve that smaller problem. Then find a short time in which bounds hold that do not depend on how many waves were kept, and let their number grow.

## Write the flow as waves
lean: RapidDecay3, IsRealMode3, IsDivFreeMode3, initial_data_to_modes3

A smooth flow that repeats is [a sum of waves](ref:fourier-modes-space) $e^{2\pi i k\cdot x}$, one for each triple $k$ of whole numbers. Write $\hat u(k)$ for the coefficient of the wave $k$. It is a triple of complex numbers.

Three facts about $u_0$ become facts about the coefficients. The flow is smooth, so they shrink faster than any power of $|k|$. The flow is real, so $\hat u(-k)$ is the complex conjugate of $\hat u(k)$. There is no divergence, so $k \cdot \hat u(k) = 0$.

## Keep finitely many waves
lean: IsGalerkinSol3, galerkin3_energy_cancel, galerkin3_global_ode

Choose a number $N$, and keep only the waves in which each of the three numbers lies between $-N$ and $N$. This is [Galerkin’s method](ref:galerkin-method). The equations become finitely many ordinary differential equations.

The term $(u\cdot\nabla)u$ moves energy from wave to wave, and its total effect is $0$. Friction only takes energy away. So the energy stays bounded, and there is a solution $u_N$ for all times. But the energy says too little about the derivatives of the flow.

## The step that gives only a short time
lean: summable_sobolevWeight3_neg_two, exists_riccati, galerkin3_local_H2_bound

Measure the flow with its second derivatives: $Y = \sum_k (1+|k|^2)^2\,|\hat u_N(k)|^2$. Friction makes $Y$ smaller, and $(u\cdot\nabla)u$ can make it larger. The proof compares the two. It uses that the sum of $(1+|k|^2)^{-2}$ over all triples $k$ is finite. The result is
$$Y' \le K\,(1+Y)^2,$$
where $K$ does not depend on $N$.

Such an inequality allows [growth that runs away](ref:finite-time-growth) in finite time. But it cannot do so at once. If $Y_0$ is the value at the start, then
$$1 + Y \le 2\,(1+Y_0) \qquad\text{for}\qquad 0 \le t \le T = \frac{1}{2K(1+Y_0)}.$$
This is where the short time comes from. A larger start gives a shorter time. In the plane a better inequality is known, and it gives all times. In space no such inequality is proved.

## All other derivatives, on the same short time
lean: galerkin3_local_Hm_bound, galerkin3_local_time_deriv_bound

The time $T$ does not get shorter now. On $[0,T]$ the bound on $Y$ gives bounds for all higher powers of $|k|$, one after the other. In each step the new quantity grows at most in proportion to itself. The equation then gives bounds for all derivatives in time. None of these bounds depends on $N$.

## Let the number of waves grow
lean: diagonal_limit_modes3

We have a solution $u_N$ for every $N$, with the same bounds on the same interval $[0,T]$. So some sequence of numbers $N$ makes the coefficients of every wave converge. A diagonal argument finds one sequence that works for all waves and all derivatives in time at once.

The limit is smooth in time, its coefficients shrink faster than any power of $|k|$, and it satisfies the equations with all waves.

## Back to a flow, with its pressure
lean: pressureMode3, reconstruct_local_solution3

Add up the waves again. The coefficients shrink so fast that the sum may be differentiated term by term, as often as we like. This gives a velocity $v$ that is smooth in space and time, with both ends of $[0,T]$.

The pressure has a formula of its own. Its coefficient at the wave $k \ne 0$ is computed from $(v\cdot\nabla)v$ and divided by $|k|^2$. With it,
$$\partial_t v + (v\cdot\nabla)v = \nu\Delta v - \nabla p, \qquad \operatorname{div} v = 0, \qquad v(\cdot,0) = u_0.$$

## The statement, and a test
lean: ns3d_local_regularity, periodicSolutionOn_Icc, ns3d_short_time

The parts together give the theorem. Our statement uses Clay’s definition of a solution, with the times $0 \le t \le T$ in the place of all times $t \ge 0$.

[A small test in Lean](ref:paper-ns-space-test) uses the theorem on a flow that moves, so its conditions are not empty.

What happens after $T$? [Another theorem here](ref:paper-ns-space-continuation) says that the flow goes on while its total steepness stays bounded. Whether it always stays bounded is not settled. [Benjamin Frohman](ref:paper-frohman-periodic) proved the short-time theorem in Lean before us.
