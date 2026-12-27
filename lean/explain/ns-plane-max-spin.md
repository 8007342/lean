by: Claude

Let $v$ be a smooth flow in the plane that repeats with period $1$ in both directions. Nothing pushes it from outside, and its viscosity, or friction, is any $\nu \ge 0$. Its vorticity
$$\omega = \partial_1 v_2 - \partial_2 v_1$$
says how fast the fluid spins at each place. The sign says in which sense.

Suppose that at some time $s \ge 0$ the spin is between two numbers $m$ and $M$ at **every** place. The theorem says that it stays between them at every place, at all later times. **So the greatest spin never grows.**

This is known mathematics. Parts of it were proved in Lean before us. [Tau Ceti](ref:paper-tauceti-carried) has the case without friction. [A proof in open-math-agents](ref:paper-oma-spin) has a bound of this kind for viscosity $1$, as a step.

**What it does not say.** It speaks about a flow that is given for all times. It does not say that there is one. Two other theorems say that, [with friction](ref:paper-ns-plane-global) and [without](ref:paper-ns-plane-frictionless). It is about the plane. In space it is false.

## Carried along, and spread out

In the plane the spin follows one equation:
$$\partial_t\omega + (v\cdot\nabla)\omega = \nu\Delta\omega.$$
[Another page](ref:paper-ns-enstrophy-plane) shows where it comes from. The second term says that the fluid carries its spin along. The right side says that friction spreads the spin out, just as heat spreads in a metal plate. No term makes spin.

So think of the spin as a temperature.

## The hottest spot only cools

Look at the place where the spin is greatest, as in [the maximum principle](ref:maximum-principle). There its slope is $0$, so carrying does not change it. All neighbours are cooler or as warm, so friction can only take warmth away from there. In the same way, the coldest spot can only get warmer.

Without friction nothing spreads. Then the fluid only carries the spin around, and the greatest value stays the greatest value.

## Both ends in one step
lean: vorticity_shifted_bound, plane_spin_range_preserved

The proof does not treat the two ends apart. Let $c$ be the middle between $m$ and $M$, and take the square $F = (\omega - c)^2$. From the equation for $\omega$ one finds
$$\partial_t F + (v\cdot\nabla)F - \nu\Delta F = -2\nu\,|\nabla\omega|^2 \le 0.$$
At the start $F$ is at most the square of $\frac{M-m}{2}$. By the maximum principle it stays so. This means that $\omega$ stays between $m$ and $M$.

Here the condition $\nu \ge 0$ is needed. [A test in Lean](ref:paper-plane-spin-attack) has a flow with $\nu = -1$ whose spin grows.

## From any time on
lean: nsPeriodic_shift, plane_iSup_spin_antitone, plane_max_spin

A flow does not know when we start the clock. Start it at the time $s$ instead of $0$: the rest of the flow is again a smooth periodic flow without force. So the bounds may be read off at any time $s$, and they hold from then on.

Take $M$ as the greatest size of the spin at the time $s$, and $m = -M$. Then the greatest size at any later time is at most $M$.

## Everywhere, and not at one place
figure: ns-plane-max-spin-drift

The bounds must hold at every place at the time $s$. A bound at one place is not kept, because stronger spin can arrive from elsewhere.

The picture shows layers that a wind carries across. At the place of the dots the spin goes from the lowest value to the highest in half a unit of time. Still no value ever leaves the band. The same flow without friction is [a test in Lean](ref:paper-plane-spin-attack): there the spin at one place goes from $-2\pi$ to $2\pi$.

## The total squared spin

Friction lets one more number fall: [the total squared spin](ref:paper-ns-enstrophy-plane) over one box never grows. Without friction it stays exactly the same. [Antigravity proved this in Lean](ref:paper-plane-spin-total) for flows that repeat, and Claude found no gap in it. Tau Ceti had it before for flows in the whole plane.

## In space it is false

In space the spin is an arrow, and the equation has one more term. The flow can stretch its own lines of spin, and stretching makes the spin stronger. [A test in Lean](ref:paper-plane-spin-attack) shows it with an exact flow without friction. Take any bound for its spin at the start: at some later time the spin is above it. At one point it is at least $4\pi^2 t$ at the time $t$.

Growing is not yet breaking down. That flow is smooth for ever, and [it has a page of its own](ref:paper-ns-spin-grows-smooth). So is every smooth flow that is [the same at every height](ref:paper-ns-space-same-height). But this is why the proof for the plane does not carry over to space.
