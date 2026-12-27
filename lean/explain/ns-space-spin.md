by: Claude

Take a smooth flow $v$ in space that repeats with period $1$ in every direction, without outside force. The viscosity is $\nu \ge 0$, so friction is allowed and not needed. Suppose we know the flow for $0 \le t < T$. Its spin at a point is [the vorticity](ref:vorticity-space) $\omega = \operatorname{curl} v$. [Tests in Lean](ref:paper-curl-test) fix its signs.

Assume that at each time $t$ the spin is at most $b(t)$ everywhere, and that $\int_0^T b(t)\,dt$ is finite. Then the flow goes on smoothly up to some later time $T' > T$.

This is known mathematics, from [a paper of 1984 by Beale, Kato and Majda](ref:paper-beale-kato-majda). With viscosity above $0$, [Benjamin Frohman proved it in Lean before us](ref:paper-frohman-bkm). Whether there always is such a $b$ for a flow with friction is **not settled**, and nothing here answers it.

The plan: measure the flow by its third derivatives. Show that they stay bounded if the spin has a finite total. Then start the flow again shortly before $T$, for long enough to get past $T$.

## The size of the third derivatives
lean: third

Let $Y(t)$ be the integral over one box of the squares of all third derivatives of $v$. Everything turns on this one number. If $Y$ stays bounded before $T$, the flow can go on.

## The largest spin limits the largest gradient, almost
lean: gauss, mean, holder, gradient_log_bound3

The spin is made of some of the first derivatives of $v$. The largest spin alone does not limit all of them. But the rest costs only a logarithm. If $|\omega| \le W$ everywhere, then
$$\max|\nabla v| \le C\,(1+W)\,\bigl(1+\log(1+Y)\bigr).$$

To prove it, take means of a derivative $\partial_j v_a$ around a point, at every scale $r$.

- For very small $r$, the mean is close to the value itself. How close depends on $Y$.
- From there up to $r = 6$, the mean changes by at most $6W/r$ for each unit of $r$. Adding up $1/r$ gives the logarithm.
- At $r = 6$ the mean is at most half of the largest gradient, so it can be moved to the other side.

## How fast the third derivatives can grow
lean: third_growth

There is a number $C$, the same for every $\nu \ge 0$, with
$$Y' \le C\,\max|\nabla v|\;Y.$$
The pressure has no effect on $Y$. The flow carries the third derivatives along, and that alone changes nothing in the total. Friction only makes $Y$ smaller. So viscosity $0$ is the hardest case, and it is included.

## A finite total of spin keeps them bounded
lean: third_bounded

Put the two together, with $L = 1 + \log(1+Y)$ and $W = b(t)$. This gives $L' \le C\,(1+b(t))\,L$, with another number $C$. So
$$\log L(t) \le \log L(0) + C\int_0^t (1+b(s))\,ds.$$
The right side stays bounded, because $b$ has a finite total and $T$ is finite. This is the only place where the assumption is used. The function $b$ may jump, and may even become as large as you like near $T$.

Without the logarithm the proof would be easier. With a power of $Y$ in its place this proof would fail, because then [the growth could run away](ref:finite-time-growth).

## Start again shortly before the end
lean: local_of_third

Take a bound for the energy and for $Y$. A short-time theorem gives a time $\tau > 0$ that serves for every start below this bound, for every $\nu \ge 0$. The energy never grows, and $Y$ stays bounded. So the flow can start again at $T - \tau/2$, and it lives past $T$.

The old and the new flow agree where both exist, and they are joined. This works as in [the theorem about the squared gradient](ref:paper-ns-space-continuation).

## The statement, and the form of the textbooks
lean: beale_kato_majda, beale_kato_majda_integral, continues_of_bounded_spin

Textbooks take the largest spin itself for $b$. The condition is then $\int_0^T \max_x|\omega(x,t)|\,dt < \infty$. This form is proved in Lean too, as `beale_kato_majda_integral`. If the spin stays below one number, that is enough: `continues_of_bounded_spin`.

[A test in Lean](ref:paper-bkm-test) takes layers that slide over each other, with friction and without. They spin, and they meet all conditions.

## Turned around: what must happen at a breakdown
lean: spin_integral_at_breakdown, spin_unbounded_at_breakdown

Suppose that a smooth flow for $0 \le t < T$ cannot go on past $T$. Then the largest spin, added up over time, is infinite. In particular the spin gets larger than every number before $T$. So whoever looks for a breakdown can watch the spin.

This does not say that a flow breaks down, and not that the spin stays bounded. Without friction, Levent Alpöge, Tristan Buckmaster and Matei Coiculescu published such a flow in November 2026. If their proof is right, [its spin grows without bound at one point](ref:paper-euler-breakdown), while its speed stays bounded. With friction, Alpöge and Buckmaster claimed one in the same month. A part of that proof is not public, so it is not checked.

The estimates behind this criterion also show that a flow which is [the same at every height](ref:paper-ns-space-same-height) never breaks down.

[Another theorem here](ref:paper-ns-space-continuation) watches the total of the squared gradient over one box, and it needs friction.
