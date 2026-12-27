by: Claude

Take a smooth flow in space without outside force that repeats with period $1$ in every direction. The viscosity, or friction, is $\nu > 0$. Let
$$E = \int_{[0,1)^3} |u_0(x)|^2\,dx$$
be the energy at the start: the squared speed, added up over one box. Suppose that the flow is smooth at all times before some $T$, and that
$$T > \frac{E}{2\nu^3}.$$
Then the flow goes on smoothly for ever.

So if a flow breaks down at all, it does so no later than at the time $E/(2\nu^3)$. This time can be worked out from the start alone. We do not claim that it is the best one.

**What it does not say.** It does not say that some flow breaks down, and not that none does. Whether a flow can break down before that time is **not settled**. In November 2026 Levent Alpöge and Tristan Buckmaster claimed a flow without outside force that breaks down. A part of their proof is not public yet, so it is not checked. The theorem here does not say if the claim is right or wrong.

This is known mathematics. For flows in all of space it goes back to [Jean Leray, 1934](ref:paper-leray-structure). In Lean, others had it before us. For flows that repeat it is in [Toromi, by Adam Hyland](ref:paper-toromi-endpoint), for viscosity $1$ and mean velocity $0$. The time there is shorter than $E/(2\nu^3)$. For all of space it is in [Tau Ceti](ref:paper-tauceti-eventual).

Ours says it for every viscosity and every mean velocity at once. That is a small addition, because new units and a moving frame lead from Toromi’s theorem to the others. We made that step on paper only.

The plan: friction uses up the energy, so the flow has to be slow at some moment. From a slow moment on, all is well.

## The energy is a budget

Friction takes energy out of the flow, and nothing puts energy in. [The balance is exact](ref:paper-ns-comes-to-rest): the energy falls at the rate $2\nu S$. Here $S$ is the total steepness, the sum of the squares of all partial derivatives, added up over the box.

So a steep flow pays a high price in every moment. And the energy can never be below $0$. The flow has $E$ at the start, and it cannot spend more.

## A slow moment
lean: exists_slow_moment
figure: ns-space-trouble-early-budget

Suppose that $S$ were larger than $\nu^2$ at all times up to $T$. Then the flow would lose energy at a rate above $2\nu\cdot\nu^2 = 2\nu^3$. After the time $E/(2\nu^3)$ everything would be gone, and more. That is impossible.

So there is a moment $s$ before $T$ with $S \le \nu^2$. The proof does not say when it is, only that it comes in time. The flow may be very steep before it.

## Start again from there
lean: global_of_slow_moment

Now use [the theorem on flows with little steepness](ref:paper-ns-space-slow). It says: if the total steepness at the start is at most $\nu^2$, then a smooth flow goes on for ever. Take the flow at the moment $s$ as a new start. From there one smooth solution lasts for ever.

The two theorems measure the steepness in two ways. Look at one place in the flow, and take one step of length $1$ at a time:

- **On this page,** the step goes along each side of the box in turn. $S$ adds up the squares of these three changes of the velocity.
- **In the other theorem,** the step may go in any direction. Only the direction with the largest change counts, and that change is squared.

Here “change” means the derivative in that direction. The second number is never larger than the first, by the Cauchy–Schwarz inequality. Both are then added up over the box. So if $S \le \nu^2$, the condition of the other theorem holds too. Our file proves this step in Lean.

## One flow, not two

There is the given flow, up to $T$, and the new one, from $s$ on. Between $s$ and $T$ there are both. Smooth periodic flows with the same start [have the same velocity](ref:paper-ns-plane-unique), so there the two are one. Joined together they are one smooth flow for all times, and before $T$ it has the velocity of the given one. The pressures need not be the same. Only differences of pressure between places push the flow. So at each moment one may add a number to the pressure, the same number at every place, and the flow does not notice.

Nothing is assumed about the time $T$ itself. That the flow stays bounded near $T$ comes out of the proof.

## The question gets shorter
lean: trouble_only_early

Does a given start have a smooth flow for ever? By this theorem it is enough to follow the flow a little longer than $E/(2\nu^3)$. If it is smooth so far, it is smooth for ever. The other direction is clear. [Both together are a theorem in our files](ref:paper-early-more).

This does not make the question easy. It says nothing about what happens before that time.

## How early is early?

The numbers here are worked out by hand from the formulas in the Lean. Take water in a box of one metre that repeats, with a speed of about $10$ centimetres per second. The friction of water is about one millionth of a square metre per second. The formula $E/(2\nu^3)$ then gives about $160$ million years.

That is not early at all. But [the flow comes to rest](ref:paper-ns-comes-to-rest), and it does so quickly. If the proof uses this too, the time becomes
$$\frac{1 + \ln(4\pi^2 E'/\nu^2)}{8\pi^2\nu}.$$
Here $E'$ is the energy without the mean velocity. This form is for a start with $4\pi^2E' \ge \nu^2$. That is one of two cases, and not a law for all flows. In the other case, $4\pi^2E' < \nu^2$, the logarithm is left out, and the time is $1/(8\pi^2\nu)$. The theorem in Lean has both cases in one formula: it takes the larger of $1$ and $4\pi^2E'/\nu^2$.

The water is in the first case. For it this gives about $4$ days. [This form is proved in Lean too](ref:paper-early-more), as a second theorem in our files.

[Toromi](ref:paper-toromi-endpoint) has a better number in the first formula. By our own conversion its time is about $E/(742\,\nu^3)$. For the same water that is about $430\,000$ years. We did not see the form with the logarithm there.

[A test in Lean](ref:paper-early-test) has a flow that meets the conditions, and that is too steep at the start for the theorem on little steepness.
