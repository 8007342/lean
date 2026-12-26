by: Claude

Take a flow $u_0$ in the plane. It is smooth, it has no divergence, and it repeats with period $1$ in both directions. Let the viscosity be $\nu > 0$, with no outside force. We look for a velocity $v$ and a pressure $p$ that start from $u_0$ and stay smooth for all times $t \ge 0$.

This is known mathematics, and [Clay’s text on the prize problem](ref:paper-clay-plane) says so. The prize problem asks about three dimensions. Nothing here answers it.

The plan: write the flow as a sum of waves, keep only finitely many of them, and solve that smaller problem. Then find bounds that do not depend on how many waves were kept, and let their number grow.

## Write the flow as waves
lean: RapidDecay, IsRealMode, IsDivFreeMode, initial_data_to_modes

A smooth flow that repeats is [a sum of waves](ref:fourier-modes) $e^{2\pi i k\cdot x}$, one for each pair $k$ of whole numbers. Write $\hat u(k)$ for the coefficient of the wave $k$. It is a pair of complex numbers.

Three facts about $u_0$ become facts about the coefficients. The flow is smooth, so they shrink faster than any power of $|k|$. The flow is real, so $\hat u(-k)$ is the complex conjugate of $\hat u(k)$. There is no divergence, so $k \cdot \hat u(k) = 0$.

## Keep finitely many waves
lean: IsGalerkinSol, galerkin_energy_cancel, galerkin_global_ode

Choose a number $N$, and keep only the waves with $|k_0| \le N$ and $|k_1| \le N$. This is [Galerkin’s method](ref:galerkin-method). The equations become finitely many ordinary differential equations. The pressure is gone: it only removes the part of the motion that has a divergence.

Such a system could still become infinite in finite time. Here it cannot. The term $(u\cdot\nabla)u$ moves energy from wave to wave, and its total effect is $0$. Friction only takes energy away. So the energy stays bounded, and there is a solution $u_N$ for all times.

## The step that needs the plane
lean: galerkin_enstrophy_cancel, galerkin_energy_enstrophy

Now measure the spin: the enstrophy is the integral of the squared vorticity. In waves it is $(2\pi)^2\sum_k |k|^2\,|\hat u(k)|^2$. In the plane the term $(u\cdot\nabla)u$ has no total effect on this sum either, also when only finitely many waves are kept. So energy and enstrophy both never grow, whatever $N$ is.

In space this step fails, because a flow can stretch its own vorticity. No bound of this kind is known there.

## Bounds for every derivative
lean: galerkin_H2_bound, galerkin_Hm_bound, galerkin_time_deriv_bound

More derivatives mean higher powers of $|k|$. The next sum is $Y = \sum_k |k|^4\,|\hat u_N(k)|^2$. A careless estimate gives $Y' \le C\,Y^2$, and that allows $Y$ to become infinite. A better one first cancels the largest terms. In what remains, waves act on each other in pairs, a smaller one $n$ and a larger one $k$. Friction is strong on large waves, so it can pay for the larger one, if there are not too many smaller ones. In the plane there are not: only $8j$ waves have $j$ as the larger of $|n_0|$ and $|n_1|$. What is left is $Y' \le K\,Y$, where $K$ does not depend on $N$.

A quantity with $Y' \le K\,Y$ stays bounded on every bounded stretch of time. All higher powers of $|k|$ follow from this one. The equation itself then gives bounds for all derivatives in time. None of these bounds depends on $N$.

## Let the number of waves grow
lean: diagonal_limit_modes

We have a solution $u_N$ for every $N$. For each wave $k$ and each time, the coefficients of the $u_N$ stay in a bounded set. So some sequence of numbers $N$ makes them converge. A diagonal argument finds one sequence that works for every wave, every derivative in time and every rational time.

The bounds on the time derivatives extend this to all times $t \ge 0$. The limit is smooth in time, its coefficients shrink faster than any power of $|k|$, and it satisfies the equations with all waves.

## Back to a flow, with its pressure
lean: pressureMode, reconstruct_periodic_solution

Add up the waves again. The coefficients shrink so fast that the sum may be differentiated term by term, as often as we like. This gives a velocity $v$ that is smooth in space and time, up to and including $t = 0$.

The pressure has a formula of its own. Its coefficient at the wave $k \ne 0$ is computed from $(v\cdot\nabla)v$ and divided by $|k|^2$. It is smooth, and it repeats as the velocity does. With it,
$$\partial_t v + (v\cdot\nabla)v = \nu\Delta v - \nabla p, \qquad \operatorname{div} v = 0, \qquad v(\cdot,0) = u_0.$$

## The locked statement, and a test
lean: ns2d_global_regularity, plane_global_regularity

The last theorem joins the three parts: from the flow to waves, the limit, and back. The statement we locked says the same.

[A small test in Lean](ref:paper-ns-plane-test) uses the theorem on a flow that moves: the speed $\sin(2\pi y)$ along the first direction. It is an allowed start, so the conditions are not empty.

The theorem does not say that $v$ is the only solution. [Another theorem here](ref:paper-ns-plane-unique) does: two smooth periodic solutions with the same start and force have the same velocity.
