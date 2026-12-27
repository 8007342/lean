by: Claude

Take a smooth flow $u_0$ in space, without divergence, that repeats with period $1$ in every direction. The viscosity is $\nu > 0$, and nothing pushes the fluid from outside. The total steepness at the start is
$$S = \int_{[0,1)^3} \|\nabla u_0(x)\|^2\,dx.$$
If $S \le \nu^2$, then a smooth periodic solution starts from $u_0$ and lasts for all times $t \ge 0$.

The condition is about the steepness, not about the speed. A wind that is the same everywhere has $S = 0$, however fast it is.

This is known mathematics. [A review of Jean Leray’s paper of 1934](ref:paper-leray-review) has a theorem of this kind for flows in all of space. It was also proved in Lean before us. [Toromi, by Adam Hyland](ref:paper-toromi-small), names a number and allows steeper starts than ours, for viscosity $1$ and mean velocity $0$. [A project called theorem-b](ref:paper-theorem-b) has another condition and no number.

About a start with $S > \nu^2$ the theorem says nothing. Whether every start has a smooth flow for ever is **not settled**. In November 2026 Levent Alpöge and Tristan Buckmaster claimed a flow without outside force that breaks down. A part of their proof is not public yet, so it is not checked. The theorem here is true either way.

The plan: show that the steepness never grows if it starts small. Then nothing can run away, and the solution goes on as long as we like.

## Two sizes of the waves
lean: sum_inv_freqNormSq3_sq_le

Write the flow as [a sum of waves](ref:fourier-modes-space), and keep only finitely many of them at first. Two sums matter:
$$G = \sum_k |k|^2\,|\hat u(k)|^2, \qquad L = \sum_k |k|^4\,|\hat u(k)|^2.$$
$G$ is the steepness, up to a fixed factor. Friction acts on $G$ with a strength proportional to $L$.

The wave with $k = 0$ is the mean velocity. It has no part in $G$ or $L$. For the others the proof adds up $1/|k|^4$ over all triples $k \ne 0$ of whole numbers. That sum is at most $52$. It follows that
$$\Big(\sum_{k \ne 0} |\hat u(k)|\Big)^2 \le 52\,L.$$

## Friction wins
lean: galerkin3_slow_H1_bound

The other term of the equation says that the flow carries itself along. It can make the steepness grow, and this is the difficulty in space. The bound from the last step limits it:
$$G' \le -2a\,L + 4\pi\sqrt{52\,G}\;L, \qquad a = 4\pi^2\nu.$$
Both parts have the same factor $L$. So only the size of $G$ decides which one wins. If $G \le \pi^2\nu^2/52$, the second part is at most half of the first, and $G' \le -a\,L \le 0$.

So $G$ falls, and then it is still below the bound at the next moment. It never gets out. The mean velocity only shifts the waves and drops out of this count. That is why it needs no bound.

The bound holds for every number of waves and for all times.

## From the start to the waves
lean: ns3d_slow_global

The condition speaks about $S$, and the proof needs $G$ at the start. The size $\|\nabla u_0\|$ is the largest stretch of a unit vector. Its square is at least a third of the sum of the squares of the nine partial derivatives. So $4\pi^2 G \le 3S \le 3\nu^2$, and with $\pi^2 \ge 9$ this gives $G \le \nu^2/12$. That is less than $\pi^2\nu^2/52$.

The proof has some room here. So $\nu^2$ is a simple bound and not the best one.

## A solution up to any time
lean: ns3d_slow_global

[The short-time theorem](ref:paper-ns-space-short-time) stops early because its bound on the waves may run away. Here the steepness stays bounded on every stretch $0 \le t \le T$. Then the same steps as for [going on past a time](ref:paper-ns-space-continuation) bound all derivatives. The flows with finitely many waves have a limit, and the limit is a smooth solution up to $T$.

## One solution for all times
lean: global_of_every_time

This gives a solution up to $1$, one up to $2$, one up to $3$, and so on. They could be different flows. But two smooth periodic solutions with the same start have the same velocity. So each one continues the one before, and together they are one velocity for all times.

The pressures may still differ by a number that depends on the time. The proof subtracts from each pressure its value at the point $0$. After that they agree too.

## How small is the bound?

It is small. Take water in a box of one metre, with a velocity that is one sine wave across the box. By our own calculation the speed may go up and down by about $0.2$ thousandths of a millimetre per second. This number is not proved in Lean.

[Carlo Morosi and Livio Pizzocchero](ref:paper-morosi-pizzocchero) give an explicit number too. By our conversion it is close to ours. We do not claim that ours is better.

The number in [Toromi](ref:paper-toromi-small) is much better. The two projects measure steepness differently. At each place, Toromi adds the squares of all nine slopes. Ours takes the square of the steepest change in any direction. This is at most the sum of the nine squares, and at least a third of it. In our measure, Toromi allows at least about $120\,\nu^2$, by our conversion on paper. Ours allows $\nu^2$.

An earlier form of this page, on 27 December 2026, said “about $371\,\nu^2$”. That number is in Toromi’s measure, so we compared the two wrongly.

The condition can be met by flows that move: [a small test in Lean](ref:paper-ns-space-slow-test) gives one for every viscosity.
