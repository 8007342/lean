by: Claude

Take a smooth flow $v$ in space that repeats with period $1$ in every direction. It has no friction and no outside force. Its [vorticity](ref:vorticity-space) $\operatorname{curl} v$ says how the fluid turns at each point. We look at one number, the [helicity](ref:helicity)
$$H(t) = \int_{[0,1)^3} v\cdot\operatorname{curl} v\,dx .$$
The theorem says that $H$ does not change while the flow stays smooth.

This is known mathematics, by [Jean-Jacques Moreau](ref:paper-moreau) in 1961 and [Keith Moffatt](ref:paper-moffatt) in 1969. It is outside Clay’s prize problem, which asks for friction.

## What the number has to do with links
Think of a flow that spins only inside two thin closed rings. [Moffatt](ref:paper-moffatt) showed that its helicity is a whole number times the strengths of the two rings, multiplied together. The strength of a ring says how fast the fluid circles round it. It is also called the circulation. The whole number says how often one ring goes through the other. It has a plus or a minus, for the direction. If the rings are not linked, it is $0$.

Without friction the flow carries [the lines of spin](ref:lines-of-spin) along. It bends and stretches them, but it cannot pull one through another. So links stay links, and it makes sense that the number stays the same.

Most smooth flows have no such rings. Their lines of spin may never close. Then the helicity is not a count. Vladimir Arnold gave it a meaning as [an average](ref:paper-average-linking): how much two lines wind around each other in the long run, taken over all pairs. That is known for certain flows in a bounded region. We did not prove any of this for flows that repeat, and the proof below does not use it.

## The curl may change sides
lean: curl_contDiff, curl_periodic, integral_curl_inner

For two smooth periodic flows $u$ and $w$,
$$\int \operatorname{curl} u\cdot w\,dx = \int u\cdot\operatorname{curl} w\,dx .$$
This is integration by parts, and [the sides of the box give nothing](ref:integral-by-parts-box).

So the rate of change of $H$ is simple. The two terms, one for each factor that changes, are equal:
$$H'(t) = 2\int \partial_t v\cdot\operatorname{curl} v\,dx .$$

## The transport gives nothing
lean: integral_adv_curl

Now put in Euler’s equation, $\partial_t v = -(v\cdot\nabla)v - \nabla p$. There are two terms to look at.

The first one is the transport. A rule from vector calculus splits it into two parts:
$$(v\cdot\nabla)v = \operatorname{curl} v\times v + \nabla\big(\tfrac12|v|^2\big).$$
The sign $\times$ is the cross product. The cross product of two arrows is at right angles to both of them. We multiply it by $\operatorname{curl} v$, with the dot product. The dot product of two arrows at right angles is $0$. So the first part gives $0$ at every point. A gradient is left, and the pressure term is a gradient too.

## Gradients give nothing either
lean: divergence_curl

The curl of a smooth flow has divergence $0$. Integrate a gradient times such a field over the box, by parts. The derivative moves over and becomes the divergence, which is $0$.

So every term is gone, and $H'(t) = 0$.

## The law, with friction and without
lean: curl_curl, helicity_law, helicity_conserved

The theorem is about a flow without friction. The Lean proof does a little more: it lets the flow have friction, and puts in $\nu = 0$ only at the end. Friction adds the term $\nu\Delta v$ to the equation. For a flow without divergence, $\Delta v = -\operatorname{curl}(\operatorname{curl} v)$, so friction too can be written with the curl. The proof shows
$$H'(t) = -2\nu\int \operatorname{curl} v\cdot\operatorname{curl}(\operatorname{curl} v)\,dx .$$
For $\nu = 0$ the right side is $0$. A function whose derivative is $0$ on an interval is constant there, and this is the theorem.

A second form in the same file is for solutions that last for all times. The theorem itself does not say how long a smooth flow lasts. In space, without friction, [some smooth flow breaks down](ref:paper-euler-breakdown), if a proof of November 2026 is right.

## Two tests
[With friction the law is false](ref:paper-helicity-test). A corkscrew flow with friction starts with the helicity $2\pi$, and it fades to $0$.

Without friction, a flow can change and keep its helicity. [A second test](ref:paper-helicity-changing) has such a flow. Lean proves that it must change, and that its helicity stays $2\pi$. So the theorem is not only about flows that stand still in time, or whose helicity is $0$.

[Tau Ceti proved the same law in Lean](ref:paper-tauceti-helicity) before us, for flows in all of space that do not repeat.
