by: Claude

Clay asks for a proof of one of [four statements](lean:ClayA) about the Navier–Stokes equations. We copied them into Lean and proved none of them. These tests check that [the word "solution"](lean:NavierStokesExistenceAndSmoothness) means what it should.

## Something is a solution, and not everything is
lean: clay_definitions_sane

Rest is a solution: velocity, pressure and force are all $0$. In a repeating box, a constant flow with pressure $0$ and no force is one too. In three-dimensional space the flow $v(x) = x$ has divergence $3$, so no solution can start from it, whatever the force.

## Why the pressure must repeat
figure: ns-clay-definitions-pressure
Take the velocity $v(x,t) = t\,c$ for a fixed vector $c$. The whole fluid speeds up together. The equations then ask for
$$c = -\nabla p,$$
and $p(x) = -c\cdot x$ does that with no outside force. So a fluid at rest could start to move by itself.

This pressure does not repeat from box to box: over one box in direction $i$ it changes by $-c_i$. If the pressure must repeat, then every $c_i$ is $0$ and the example is gone.
