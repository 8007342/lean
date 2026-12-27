by: Claude

Take a smooth flow $v$ in space that repeats with period $1$ in every direction, with viscosity $\nu > 0$ and no outside force. Suppose we know it for $0 \le t < T$. Its total steepness at the time $t$ is
$$S(t) = \int_{[0,1)^3} \|\nabla v(x,t)\|^2\,dx.$$
Assume that $S(t) \le E$ for one number $E$ and all $t < T$. Then the flow goes on smoothly up to some later time $T' > T$.

This is known mathematics. [A review of Jean Leray’s paper of 1934](ref:paper-leray-review) has it for flows in all of space. Whether there always is such a number $E$ is **not settled**, and nothing here answers it. In November 2026 Levent Alpöge and Tristan Buckmaster claimed a flow without outside force that breaks down. A part of their proof is not public yet, so it is not checked. The theorem is true either way.

The plan: start the flow again shortly before $T$, with a new solution that lives long enough to get past $T$. Then show that the old and the new flow are the same where both exist, and join them.

## One time for all starts
lean: summable_sobolevWeight3_rpow, barrier_bound, galerkin3_local_H1_bound_uniform

[The short-time theorem](ref:paper-ns-space-short-time) is not enough. It starts the flow again at any time $t_0 < T$, but only for some time. That time could get shorter and shorter as $t_0$ comes near $T$.

So we need one time $\tau$ that serves for many starts. Write the flow as [a sum of waves](ref:fourier-modes-space), and let $X = \sum_k (1+|k|^2)\,|\hat u(k)|^2$ and $Y = \sum_k (1+|k|^2)^2\,|\hat u(k)|^2$. The proof finds
$$X' + a\,Y \le K\,(1+X)^5, \qquad a = \nu(2\pi)^2,$$
where $K$ depends only on $\nu$. This allows [growth that runs away](ref:finite-time-growth), but not at once. If $X \le R'$ at the start, then $1 + X \le 2(1+R')$ up to the time $\tau = 1/(8K(1+R')^4)$. So $\tau$ depends only on $\nu$ and on $R'$.

## The new solution is smooth
lean: galerkin3_H2_bound_of_H1, initial_data_to_modes3_H1, ns3d_local_regularity_uniform

While $X$ is bounded, $Y$ is bounded too, and then all higher derivatives, as in the short-time theorem. The limit of the flows with finitely many waves is a smooth solution on all of $[0,\tau]$.

$X$ at the start is at most $3$ times the energy and the total steepness together. So the time $\tau$ depends only on $\nu$ and on a bound for these two.

## Start again shortly before the end
lean: halfOpen_energy_le, halfOpen_slice

For our flow one bound serves at every time before $T$. The energy $\int |v|^2$ never grows, because friction only takes it away. The total steepness is at most $E$, by assumption. This is the only place where the assumption is used.

So every start at a time $t_0 < T$ gets the same $\tau$. Take $t_0 = T - \tau/2$, or $t_0 = 0$ if that is negative. The new solution $w$ starts from $v(\cdot,t_0)$ and lives up to $t_0 + \tau$, which is later than $T$.

## The old and the new flow are the same
lean: energy_deriv_le_at, local_uniqueness

Between $t_0$ and $T$ there are two solutions, $v$ and $w$, and they agree at $t_0$. The integral of $|v-w|^2$ is $0$ at $t_0$ and grows at most in proportion to itself. So it stays $0$, and $v = w$.

## Join them, with the pressure
lean: NSOn.pressure_eq, glue_restart

Use the old flow before $T$ and the new one from $T$ on. They agree on a whole stretch of time before $T$, and not only at one moment. So the joined velocity is smooth.

The pressure needs care. The equations contain only $\nabla p$, so the two pressures may differ by a number that depends on the time. The proof subtracts from each pressure its value at the point $0$. After that they agree. This is why the theorem promises the same velocity before $T$, and says nothing about the pressure.

## The statement
lean: ns3d_bounded_enstrophy_extends, ns3d_continuation

The steps together give the theorem. The size $\|\nabla v\|$ in the Lean statement is the largest stretch of a unit vector. More usual is the sum of the squares of the nine partial derivatives. The two squares differ by a factor of at most $3$, so “bounded” means the same. For these flows the integral of that sum is the integral of the squared vorticity, called the enstrophy. We argue this here; it is not proved in Lean.

## Turned around: what must happen at a breakdown
lean: ns3d_breakdown

A consequence, also proved in Lean. Suppose that a smooth flow for $0 \le t < T$ cannot go on past $T$. Then $S(t)$ gets larger than every number before $T$: for each $E$ there is a time $t < T$ with $S(t) > E$.

This does not say that a flow ever breaks down. If no flow does, the sentence is true and speaks about nothing. If the claim of Alpöge and Buckmaster holds, it speaks about their periodic flow. For the theorem itself, [a small test in Lean](ref:paper-ns-space-test) shows that a flow that moves meets all its conditions.

[Benjamin Frohman proves in Lean](ref:paper-frohman-periodic) that a periodic flow goes on if other, stronger measures of it stay bounded.

[Another theorem here](ref:paper-ns-space-spin) watches the highest spin instead, added up over time, and it needs no friction.
