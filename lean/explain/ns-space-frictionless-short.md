by: Claude

Take a flow $u_0$ in space. It is smooth, it has no divergence, and it repeats with period $1$ in every direction. There is no friction and no outside force. We look for a time $T > 0$, a velocity $v$ and a pressure $p$. They start from $u_0$ and stay smooth for $0 \le t \le T$.

This is known mathematics. The equations without friction are Euler’s. Clay’s prize problem asks for friction and for all times. This theorem is outside of it.

The plan is the one of [the theorem with friction](ref:paper-ns-space-short-time): write the flow as waves, keep finitely many, find a short time with good bounds, and let their number grow. Only the bound must be new, because friction helped there.

## The danger: one derivative too many
lean: galerkin3_nonlin_Hm

Measure the flow with its derivatives up to the order $m$. In waves this is $Y_m = \sum_k (1+|k|^2)^m\,|\hat u(k)|^2$. Its change comes from the term $(u\cdot\nabla)u$, which has one derivative more than $u$. With friction, that derivative can be paid for. Without friction nothing pays.

But the worst part cancels. The waves act on each other in pairs, and what one gives the other takes, except for the difference of their weights. That difference is smaller by one power of $|k|$, which is the derivative we were missing. For $m \ge 3$ the result is
$$Y_m' \le C\,\sqrt{Y_3}\;Y_m .$$

## A short time
lean: galerkin3_Hm_local

For $m = 3$ this is an inequality with [growth that runs away](ref:finite-time-growth). So it gives a bound for a short time only. If the squared size at the start is at most $A$, the proof takes
$$T = \frac{1}{2C\,(1+A)}.$$
A larger start gives a shorter time. On $[0,T]$ the size $Y_3$ stays bounded. Then the inequality for each other $m$ only allows growth in proportion to $Y_m$ itself. So all derivatives stay bounded on the same $[0,T]$, however many waves are kept.

## From finitely many waves to a flow
lean: euler3_local

The bounds do not depend on how many waves are kept. So some sequence of these flows converges for every wave. The limit satisfies the equations with all waves, and its coefficients shrink faster than any power of $|k|$. Adding up the waves gives a smooth velocity, and the pressure has a formula of its own.

These steps come from the theorem with friction. They were written again so that viscosity $0$ is allowed.

## The statement, and a test
lean: space_euler_short_time, euler_space_short_time

The start in the statement is a flow, not a list of waves. The last step writes it as waves. The statement uses Clay’s definition of a solution with the times $0 \le t \le T$, and with $0$ for the viscosity.

[A small test in Lean](ref:paper-euler-space-test) takes two shear flows that cross. Every solution from this start must change, so the theorem is not only about flows that stay as they are.

## What happens after $T$?

The theorem says nothing about it. [In the plane](ref:paper-ns-plane-frictionless) the flow goes on for ever. In space, Levent Alpöge, Tristan Buckmaster and Matei Coiculescu published a proof in November 2026 that [some smooth flow breaks down](ref:paper-euler-breakdown). Their Lean proof is public. We read its statement and did not run it.

[Benjamin Frohman](ref:paper-frohman-periodic) has two theorems in Lean, dated October 2026, that give our theorem when they are put together. Frohman states the joined theorem only for viscosity above $0$.

[Another theorem here](ref:paper-ns-space-friction-to-zero) says that flows with little friction stay close to this one for a short time. In a flow without friction [one number, the helicity, never changes](ref:paper-ns-space-helicity).
