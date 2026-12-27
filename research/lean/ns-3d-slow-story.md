# When Friction Wins From the Start: Flows in Space With Little Steepness

This note tells the story of the third 3D theorem, `ns3d_slow_global` (`lean/LeanBoard/NS3D/SlowFlow.lean`). The name says "slow". The condition is about the gradient of the velocity, called steepness here, and not about the speed.

> **What is proved.** Take a smooth, incompressible flow $u_0$ in space that repeats on the unit cube, with viscosity $\nu > 0$ and no outside force. If $\int \|\nabla u_0\|^2 \le \nu^2$ over one cube, a smooth periodic solution starts from $u_0$ and lasts for all times $t \ge 0$.

> **What is not proved.** Nothing is said about a start above the bound. Whether every start has a smooth solution for ever is not settled. In November 2026 Levent Alpöge and Tristan Buckmaster claimed a flow without outside force that breaks down. A part of their proof is not public yet, so it is not checked.

The result is classical ("small data"). It was also proved in Lean before us, see section 4.

## 1. A Contest With the Same Factor on Both Sides

Write the flow as waves $\hat u(k)$, cut off to finitely many, and
$$G = \sum_k |k|^2 |\hat u(k)|^2, \qquad L = \sum_k |k|^4 |\hat u(k)|^2 .$$
$G$ is the squared gradient up to the factor $4\pi^2$. `SlowModes.lean` proves
$$G' \le -2a\,L + 4\pi\sqrt{52\,G}\,L, \qquad a = 4\pi^2\nu .$$

In the continuation theorem the nonlinear term came with a power that friction could not absorb for ever, so the time was short. Here both terms carry the same factor $L$, and only the size of $G$ decides. Below $\pi^2\nu^2/52$ the nonlinear term is at most half of the friction. So $G$ falls, stays below, and never gets out.

The number 52 is a bound for $\sum_{k \ne 0} |k|^{-4}$. The proof counts the points on the shells of cubes. The true sum is smaller, and nothing here is the best possible.

## 2. The Mean Velocity Drops Out

The wave $k = 0$ is the mean velocity. It carries all other waves along and changes only their phases, so it gives nothing to $G'$. This is why the statement needs no bound on the speed: a uniform wind may be as fast as one likes.

## 3. From Every Finite Time to All Times

The bound on $G$ holds on every $[0, T]$, so the construction of the short-time theorem gives a smooth solution on every $[0, T]$. By uniqueness the solution up to $n$ and the one up to $n + 1$ have the same velocity. With each pressure set to 0 at the origin, the pressures agree too. `global_of_every_time` joins them into one solution.

## 4. Others Before Us

- **Toromi**, by Adam Hyland, dated 10 December 2026, has `global_of_strict_entry`. For viscosity 1, period $2\pi$ and mean velocity 0, a flow lasts for ever if $\sum |\hat u(k)|/|k| < 2$. Its `negative_h1_lattice` bounds that sum by $\sqrt{2519/150}$ times the root of the total steepness. Together they allow $16\pi^4 \cdot 600/2519 \approx 371.2$ times $\nu^2$ for period 1, if the squares of all nine partial derivatives are added. The two projects measure steepness differently: ours takes the squared operator norm. That is between a third of the sum and all of it. So in our measure Toromi covers at least $371.2/3$, about $123\,\nu^2$, and ours covers $\nu^2$. We worked this out by hand. Our page first set 371 beside our 1, and that compared the two wrongly. Until 27 December 2026 this note did not name Toromi.
- **theorem-b**, by Konstantinos Tsantakos, published on 13 November 2026, has `theorem_B_community_periodic_data_ens`: the same class of solutions, from the same definitions, with a free mean velocity. Its condition is $\kappa \cdot E \cdot Z < (2\pi\nu)^4$. Here $E$ is the energy without the mean, $Z$ is our $G$, and $\kappa$ is some constant without a number. Ours bounds the gradient alone and has a number. Neither statement contains the other. If the constant in ours is left open, ours follows from theirs, since $E \le Z$. We argue this and did not prove it in Lean.
- **Morosi and Pizzocchero** (arXiv 0909.3707) give an explicit number on paper: $\|\operatorname{curl} u_0\| \le 0.407$ for period $2\pi$, viscosity 1 and mean 0. Rescaled to period 1, the sum of the squares of all nine partial derivatives has an integral of at most $2\pi \cdot 0.407^2 \approx 1.04$ times $\nu^2$. Ours asks for at most 1, but of the operator norm. The two are close, and we claim no improvement.

`lean/journal/ns-3d/README.md` has the whole list, with what we did not look at.

## 5. How Small Is It?

For the shear flow $(A \sin 2\pi y, 0, 0)$ the integral is $2\pi^2 A^2$. So the condition is $A \le \nu/(\pi\sqrt 2) \approx 0.225\,\nu$. In a box of side $\ell$ this reads $A \le 0.225\,\nu/\ell$. For water, with $\nu$ about $10^{-6}$ square metres per second, and $\ell$ one metre, that is about $0.2$ micrometres per second. (A shear flow is smooth for ever at any speed. It only serves to show the size of the bound.)

## 6. Where to Find Each Step

| Step | File in `lean/LeanBoard/NS3D/` | Main theorem |
|---|---|---|
| The sum over the waves is at most 52 | `SlowModes.lean` | `sum_inv_freqNormSq3_sq_le` |
| The steepness never grows | `SlowModes.lean` | `galerkin3_slow_H1_bound` |
| The start, from the flow to the waves | `InitialH1.lean` | `initial_data_to_modes3_grad` |
| Solutions on every $[0, T]$ are one solution | `SlowFlow.lean` | `global_of_every_time` |
| The theorem | `SlowFlow.lean` | `ns3d_slow_global` |
| Some flow that is not constant meets the condition | `SlowFlowTest.lean` | `slow_not_const` |
