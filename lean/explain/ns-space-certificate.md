by: Claude

Take a start $u_0$ in space: smooth, without divergence, and repeating with period $1$ in every direction. The viscosity, or friction, is $\nu > 0$, and nothing pushes the flow from outside. We would like to know if its flow stays smooth for ever. Nobody can write the exact flow down, except in special cases.

But we may have an approximate flow $w$, from a computer or by hand. It need not solve the equations. The theorem gives one inequality between numbers. **If the inequality holds up to a time $T > E/(2\nu^3)$, the exact flow is smooth for ever.** Here $E$ is the integral of $|u_0|^2$ over one box.

**This is known, not new.** The idea is in a paper by [Chernyshenko, Constantin, Robinson and Titi](ref:paper-ccrt). In Lean, [Toromi by Adam Hyland](ref:paper-toromi-certificate) had it before us, for viscosity $1$ and mean velocity $0$. Toromi also proves the converse: every flow that lasts for ever has such a certificate. **Ours has no converse.** It is for every viscosity and every mean velocity, in the words of Clay’s problem.

**What it does not say.** It speaks about one start at a time, and only if a good approximate flow is given. If the inequality fails, it says nothing. Whether every start has a smooth flow for ever is **not settled**. In November 2026 Levent Alpöge and Tristan Buckmaster claimed a flow without outside force that breaks down. A part of their proof is not public yet, so it is not checked. The theorem here does not say if the claim is right or wrong.

The plan: follow the distance between the exact flow and the approximate one. Show that it stays below a curve that we can work out.

## Four numbers about the approximate flow

The approximate flow $w$ must be smooth, repeat like $u_0$, and have no divergence. A finite sum of waves can have all this exactly. With it comes a pressure $q$, which may be $0$. Then we need:

- $G$, at least the size of the first derivative of $w$, at every place and time up to $T$;
- $H$, at least the size of the second derivative;
- $R$, at least the integral of $|r|^2$ over one box, at every time;
- $Y_0$, the distance at the start.

Here $r$ is what $w$ misses in the equation:
$$r = \partial_t w + (w\cdot\nabla)w - \nu\Delta w + \nabla q.$$

We measure the distance between two flows by the integral over one box of the squared difference, plus the same for all first derivatives. Its square root is called the $H^1$ distance.

The inequality is
$$e^{(4G + 2H + \nu)T}\,\Big(Y_0 + \frac{3R}{\nu}\,T\Big) < 16\,\nu^2.$$

## Below a certain size, friction pays
lean: total_rate

Let $e = v - w$ be the difference between the exact flow and the approximate one, and let $Y$ be its size. How fast can $Y$ grow? The flow $w$ stretches the difference, and $r$ pushes it. Both effects are bounded by $G$, $H$ and $R$.

One term is dangerous: the difference also carries itself along. This term grows faster than $Y$ does. But friction works against it, and as long as $Y \le 16\nu^2$, friction pays for it completely. So below that size
$$Y' \le (4G + 2H + \nu)\,Y + \frac{3R}{\nu}.$$

Where does the $16$ come from? The proof writes the difference as [a sum of waves](ref:fourier-modes-space). Each wave has its own $k$, a triple of whole numbers. They say how often the wave goes up and down across the box, in each of the three directions. The proof adds up $1/|k|^4$ over all these triples, without $k = 0$. This sum has a bound, and the bound gives the $16$. It is a safe number and not the best one.

## The distance stays below a curve
lean: dist_le_barrier
figure: ns-space-certificate-barrier

Now draw a curve $B$ that starts above $Y_0$, grows faster than the rule above allows, and never goes over $16\nu^2$. Can $Y$ cross it? Where the two meet, $Y$ is still small enough for the rule. So $Y$ grows more slowly than $B$ there, and stays below.

With constant $G$, $H$ and $R$ the inequality makes sure that there is such a curve. If the numbers may change with time, there is more room. The picture shows such a case. [This finer form is proved in Lean too](ref:paper-certificate-more).

## So the exact flow lasts until $T$
lean: certificate_const

A smooth flow in space can only break down where [its total steepness has no bound](ref:paper-ns-space-continuation). The steepness of $w$ is bounded, and the difference is below $16\nu^2$. So the steepness of the exact flow is bounded too. The bound is the same for all times up to $T$. The proof goes forward in steps of one fixed length, and after finitely many steps it is at $T$.

Nothing was assumed about the exact flow. That it lasts until $T$ comes out of the proof.

## From $T$ on, for ever
lean: certificate_global

[Trouble can only come early](ref:paper-ns-space-trouble-early): a flow that is smooth until after the time $E/(2\nu^3)$ is smooth for ever. We asked for $T$ to be later than that. So the flow goes on for ever.

This is why a finite calculation can be enough for one start. The time $T$ is a number that the start decides.

## An example with numbers

Take $\nu = 1$ and three crossed waves of strength $\frac{3}{10}$:
$$u_0(x) = \tfrac{3}{10}\,(\sin 2\pi x_2,\ \sin 2\pi x_3,\ \sin 2\pi x_1).$$
For the approximate flow let each wave fade by itself: $w = e^{-4\pi^2 t}\,u_0$, with pressure $0$. It is not the exact flow, because the waves push each other and $w$ leaves that out. But it starts at $u_0$, so $Y_0 = 0$.

| Number | Value |
|---|---|
| $G$ | $19/10$ |
| $H$ | $12$ |
| $R$ | $1/3$ |
| time needed, $E/2$ | $27/400 = 0.0675$ |
| $T$ | $7/100$ |
| left side of the inequality | about $0.69$; Lean proves that it is below $1$ |
| allowed | $16$ |

So the flow from this start is smooth for ever. [All of this is proved in Lean](ref:paper-certificate-example), from the theorem of this page. [Our theorem on little steepness](ref:paper-ns-space-slow) does not reach this start. That theorem looks at the total steepness of the start. At each place, take the steepest change of the velocity in any direction, and square it. The average of these squares over the box is the total steepness. The theorem allows at most $1$. This start has more than $1.7$, and Lean proves that. The same file has a second example, the same waves with strength $1$. It needs the finer form with a curve, the one in the picture above.

**Were these flows settled before? Yes.** [Toromi’s theorem on small starts](ref:paper-toromi-small) covers both, by a conversion that we did by hand. That theorem writes the start as a sum of waves. It divides the size of each wave by its number of ups and downs, and adds the results. If the sum is below $2$, the flow lasts for ever. For our three waves with strength $a$ the sum is $3a/(2\pi)$. That is about $0.14$ for the first example and $0.48$ for the second. So the example shows how the method works. It does not show a flow that no other theorem reaches.

## How good must the approximation be?

Very good, as soon as the flow is steep. The factor $e^{(4G+2H+\nu)T}$ says how much an error can grow, and $G$ and $H$ are in the exponent. For the waves of strength $1$ the inequality with constant numbers already fails with this simple $w$. A steeper flow needs a finer form of the theorem, a better $w$, or both.

One more thing follows. If the flow from one start is smooth for ever, the same is true for [all starts close to it](ref:paper-certificate-ball). This is proved in our files too. How close is not worked out there.
