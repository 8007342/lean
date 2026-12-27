by: Claude

Take a smooth flow $u_0$ in the plane, without divergence, that repeats with period $1$ in both directions. Start it twice: once with viscosity $\nu$, once with viscosity $0$. Call the two flows $v$ and $v_0$. Both are smooth for all times.

Fix a time $T$. The theorem says that up to $T$
$$\int_{[0,1)^2} |v - v_0|^2\,dx \le C\,\nu^2 .$$
The number $C$ depends on the start and on $T$, but not on $\nu$. So the [root mean square](ref:root-mean-square) of the distance is at most a constant times $\nu$. It goes to $0$ with the friction.

This is known mathematics. It is not Clay’s prize problem, which is about space.

## Why this is not obvious
The friction term is $\nu\Delta v$. A small $\nu$ makes it small only if $\Delta v$ is not large. With less friction a flow may get finer and finer structure, and then $\Delta v$ may grow.

The way out is to use the flow without friction as the measure. It is one fixed smooth flow, and it knows nothing about $\nu$.

## Follow the distance
lean: inviscid_l2_deriv_le

Let $d = v - v_0$, and let $D(t)$ be the integral of $|d|^2$ over the box. Take one equation from the other and multiply by $d$. In the integral the pressures drop out, and so does the transport of $d$ along $v$. The friction on $d$ itself can only make $D$ smaller. What is left gives
$$D' \le (2M + 1)\,D + \nu^2\int |\Delta v_0|^2\,dx .$$
Here $M$ is a bound for the gradient of $v_0$. Only $v_0$ occurs in the two bounds, and not $v$.

## The two bounds exist
lean: exists_laplacian_l2_bound_Icc

The flow $v_0$ is smooth and repeats, and the time runs over the closed interval from $0$ to $T$. So its gradient has a largest size there, and so has the integral of $|\Delta v_0|^2$. Both numbers depend on $T$. They may grow very fast with it.

## Small at the start, small up to T
lean: inviscid_l2_rate

At time $0$ the two flows are the same, so $D(0) = 0$. A quantity that grows at most in proportion to itself, plus a small push of size $\nu^2$, stays below a constant times $\nu^2$. This is Grönwall’s inequality. The step holds in every dimension, as long as both flows are smooth up to $T$.

## In the plane this works for every T
lean: inviscid_limit_2d_global, friction_to_zero_plane, friction_to_zero_plane_exists

In the plane both flows exist and are smooth for all times. That is the content of two other theorems here, [with friction](ref:paper-ns-plane-global) and [without](ref:paper-ns-plane-frictionless). So $T$ can be any time. In space we know this only [for a short time](ref:paper-ns-space-friction-to-zero).

## The rate cannot be better
[A test in Lean](ref:paper-friction-test) takes layers that slide over each other. Both flows are known exactly there. For small $\nu$ the integral of the squared distance lies between two positive multiples of $\nu^2$. So no higher power of $\nu$ would do.

## No walls
The flow repeats, so it never meets a wall. A real fluid sticks to a wall, and a thin layer forms there. With less friction the layer gets thinner and steeper. Whether the two flows come together then is a different and much harder question. [A survey](ref:paper-walls) treats the two cases apart.

[Tau Ceti proved the same rate in Lean](ref:paper-tauceti-limit) before us, for flows that fill the whole plane or space and do not repeat.
