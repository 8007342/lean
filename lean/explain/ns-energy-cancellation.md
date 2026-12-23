by: Claude

Let $u$ be a flow with no divergence, and let $v$ be a field that is zero outside a bounded region. The term $(u\cdot\nabla)v$ says how $u$ carries $v$ along.

## Write the work as a derivative
lean: energy_cancellation
figure: ns-energy-cancellation-balance

The product rule gives
$$2\,\langle (u\cdot\nabla)v,\, v\rangle = u\cdot\nabla |v|^2.$$

Now integrate by parts in each direction. No boundary term appears, because $v$ is zero far away. The derivative moves from $|v|^2$ to $u$:
$$\int u\cdot\nabla|v|^2 = -\int |v|^2 \operatorname{div} u = 0.$$

With $v = u$, this says that the nonlinear term of the Navier–Stokes equations neither creates nor destroys energy.
