by: Claude

Let $v$ be a smooth flow in the plane that repeats in a box, with no outside force and viscosity $\nu \ge 0$. Its vorticity
$$\omega = \partial_1 v_2 - \partial_2 v_1$$
says how fast the fluid spins at each point. We show that the enstrophy $\int_B \omega^2$ over one box $B$ never grows.

## The curl of each term
lean: vorticity_gradient, vorticity_laplacian, vorticity_transport
figure: ns-enstrophy-plane-stretching

Take the curl of the equation $\partial_t v + (v\cdot\nabla)v = \nu\Delta v - \nabla p$. The curl of a gradient is $0$, so the pressure drops out. The curl of $\Delta v$ is $\Delta\omega$. The curl of $(v\cdot\nabla)v$ is $(v\cdot\nabla)\omega$ plus a term that is the divergence of $v$ times $\omega$, and the divergence is $0$. In space there is one more term, $(\omega\cdot\nabla)v$, which stretches the vorticity. In the plane it does not exist.

## The vorticity equation
lean: contDiffOn_vorticity, IsOnePeriodic.vorticity, vorticity_derivWithin, vorticity_equation

Space and time derivatives may be exchanged, because $v$ is smooth. So
$$\partial_t\omega + (v\cdot\nabla)\omega = \nu\Delta\omega.$$
The vorticity is carried along by the flow and spread out by friction. It is smooth and repeats like $v$.

## The enstrophy goes down
lean: enstrophy_deriv_nonpos, enstrophy_antitone
figure: ns-enstrophy-plane-decay

Multiply by $2\omega$ and integrate over the box. Being carried along by a flow without divergence adds nothing, and friction only takes away, as in the proof of uniqueness. So the derivative of $\int_B\omega^2$ is at most $0$, and the enstrophy does not increase.

This bounds the gradient of $v$ in the mean at all times. Together with other estimates it is the first step of the proof that flows in the plane stay smooth. Those steps are on [another page](ref:paper-ns-plane-global), for viscosity above $0$.
