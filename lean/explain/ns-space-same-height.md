by: Claude

Take a smooth flow $u_0$ in space, without divergence, that repeats with period $1$ in every direction. Let it be the same at every height: $u_0$ does not depend on the third coordinate $x_3$. Its third component need not be $0$, so the fluid may rise and sink. No outside force acts, and the viscosity is any $\nu \ge 0$.

The theorem says that a smooth periodic solution starts from $u_0$ and lasts for all times $t \ge 0$. It is the same at every height at every time.

This is known mathematics. Such flows are called [two-and-a-half-dimensional](ref:two-and-a-half). [A paper of 2012](ref:paper-bardos) says that [a book by Majda and Bertozzi](ref:paper-majda-bertozzi) reduces them to flows in the plane. We could not open the book, and we do not know who proved it first. With friction, [a Lean proof](ref:paper-oma-height) was there before ours.

It is a special class of flows. The theorem does not settle Clay’s prize problem, which is about every start.

The plan: split the flow into a level part and a vertical part. Bound the spin of both up to any time $T$. Then the flow cannot break down before $T$.

## The flow stays the same at every height
lean: velocity_height_indep, pressure_height_indep

Let $(v,p)$ be a smooth solution from $u_0$ for a while. Shift it up by some height $h$. The equations look the same at every height, so the shifted flow is a solution too. Its start is $u_0$ again, because $u_0$ does not change with the height.

Two smooth periodic solutions with the same start [have the same velocity](ref:paper-ns-plane-unique). So the shifted flow is the flow itself. This holds for every $h$. The pressure does not depend on the height either.

## Two parts: level and vertical
lean: horizVel_nsOn, vertVel_pde, horizVel_uniform_bounds

Write $v = (U, w)$. Here $U$ has the two level components, and $w$ is the vertical speed. All of them depend only on $x_1$, $x_2$ and $t$. Then the equations come apart:
$$\partial_t U + (U\cdot\nabla)U = \nu\Delta U - \nabla p, \qquad \operatorname{div} U = 0,$$
$$\partial_t w + (U\cdot\nabla)w = \nu\Delta w.$$
The first line has the equations of the plane, and $w$ does not occur in it. In the plane smooth flows last for all times, [with friction](ref:paper-ns-plane-global) and [without](ref:paper-ns-plane-frictionless). So up to any time $T$ there is a bound $M$ for the gradient of $U$, and a bound for its spin.

The second line has no pressure. The level flow carries $w$ along, and friction smooths it.

## How steep the vertical part can get
lean: parabolic_max_principle_torus2, vertical_grad_bound

The level flow can pull the pattern of $w$ apart and make it steeper. The question is how fast. Look at the place where $|\nabla w|^2$ is largest, and use [the maximum principle](ref:maximum-principle). It gives
$$|\nabla w(x,t)|^2 \le e^{2Mt}\,\max_y |\nabla w(y,0)|^2 .$$
This works for every $\nu \ge 0$ in the same way. It uses no integral, and it follows no particle.

The bound grows with the time. It has to be allowed to: [a test in Lean](ref:paper-height-test) has a flow without friction whose spin grows without bound as time goes on. It stays smooth all the same, and it is [a theorem of its own](ref:paper-ns-spin-grows-smooth).

## The spin stays bounded up to T
lean: curl_norm_sq_heightIndep, spin_uniform_bound, third_uniform_bound

Since nothing depends on $x_3$, the spin has a simple size:
$$|\operatorname{curl} v|^2 = (\partial_1 w)^2 + (\partial_2 w)^2 + \omega^2, \qquad \omega = \partial_1 U_2 - \partial_2 U_1 .$$
The last two steps bound all three terms up to $T$.

A flow in space can only break down if its spin grows without bound. That is [the criterion of Beale, Kato and Majda](ref:paper-ns-space-spin). The proof uses the estimates behind it. They turn the bound for the spin into a bound for the derivatives up to the third. This bound depends on $u_0$ and $T$, but not on how long the solution has lived so far.

That order matters. If the bound could change each time the flow is started anew, the new pieces of time could get shorter and shorter.

## On to every time
lean: every_time_heightIndep, global_of_every_time3, ns3d_same_height_global

A bound for the derivatives gives one length of time $\tau > 0$ for which the flow can always go on. So finitely many new starts reach $T$.

This works for $T = 1, 2, 3, \dots$ Two solutions with the same start agree as long as both live. So together they are one flow for all times.

## What it does not say
Most flows in space change with the height. Then the flow can stretch its own lines of spin, and the equations do not come apart. Nothing is said here about such flows. Another class of starts whose flows last for ever [has little steepness](ref:paper-ns-space-slow).
