by: Claude

Let $v$ and $w$ be two smooth solutions of the Navier–Stokes equations in a repeating box, with the same starting flow, the same force and the same viscosity $\nu \ge 0$. Their pressures $p$ and $q$ may differ. Look at the difference $d = v - w$. It is $0$ at time $0$. We show that it stays $0$, by following its energy over one box $B$,
$$E(t) = \int_B |d(x,t)|^2\,dx.$$

## Work over one box
lean: box, integral_box_fderiv, integral_box_divergence, divergence_smul
figure: ns-periodic-uniqueness-box

A repeating function has the same values on opposite sides of the box. So the integral of any of its derivatives over the box is $0$, and so is the integral of the divergence of a repeating field.

## Three terms that add no energy
lean: integral_box_pressure, integral_box_transport, integral_box_viscous

Three facts follow from the product rule. Let $u$ and $d$ repeat and have no divergence, and let $r$ repeat. Then
$$\int_B \nabla r\cdot d = 0, \qquad \int_B \langle (u\cdot\nabla)d,\, d\rangle = 0, \qquad \int_B \Delta d\cdot d = -\int_B |\nabla d|^2 \le 0.$$

The pressure does no work, being carried along does no work, and viscosity only takes energy away.

## The equation for the difference
lean: energy_deriv_le

Subtract the two equations. The force cancels, and with $r = p - q$,
$$\partial_t d = \nu\Delta d - \nabla r - (v\cdot\nabla)d - (d\cdot\nabla)w.$$

Multiply by $2d$ and integrate over the box. The first three terms on the right add nothing or take energy away. If the gradient of $w$ is at most $M$, the last one is at most $2M|d|^2$ at each point. So $E' \le 2M E$.

## Why the steps are allowed
lean: hasDerivWithinAt_energy, exists_fderiv_bound

The energy may be differentiated under the integral, because $d$ is smooth and the box is bounded. At time $0$ this is a derivative from the right. The bound $M$ exists for all times up to a given $t$: a continuous function on a closed and bounded set is bounded, and the flow repeats outside the box.

## No energy to start with, none later
lean: eq_zero_of_deriv_le, eq_zero_of_integral_box, periodic_uniqueness
figure: ns-periodic-uniqueness-gronwall

$E(0) = 0$ and $E' \le 2ME$. Grönwall's inequality gives $E(t) \le E(0)\,e^{2Mt} = 0$. A continuous field with no energy in the box is $0$ in the box, and it repeats, so it is $0$ everywhere. So $v = w$.

This says that there is at most one smooth velocity. The pressure is fixed only up to a function of time. It does not say that there is one. For three dimensions that is Clay's question.
