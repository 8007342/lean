by: Claude

Stir a cup of tea and wait. The tea comes to rest. The theorem says this for the equations of a fluid, and it says how fast.

Take a smooth flow $v$ without outside force that repeats with period $1$ in every direction. The viscosity, or friction, is $\nu \ge 0$. Let $m$ be the mean velocity at the start: the average over one box. What is left after taking $m$ away is the stirring. We measure it by
$$F(t) = \int_{[0,1)^n} |v(x,t) - m|^2\,dx.$$
The theorem says: as long as the flow is smooth,
$$F(t) \le e^{-8\pi^2\nu t}\,F(0).$$
It holds in the plane, in space, and in every other dimension $n$.

The flow is assumed. The theorem does not say that a smooth flow lasts. In space that is **not settled**. In November 2026 Levent Alpöge and Tristan Buckmaster claimed a flow without outside force that breaks down. A part of their proof is not public yet, so it is not checked. The theorem here is true either way: it speaks about the times before a breakdown, if there is one.

This is known mathematics. In Lean, others had it before us for flows in space. [A pulso, by Adam Hyland](ref:paper-apulso-decay), has it for every start, with viscosity $1$ and mean velocity $0$. [Theorem-b](ref:paper-theorem-b-decay) has it for small starts. Both use a box of side $2\pi$, and there the energy falls like $e^{-2\nu t}$. Our box has side $1$, so it is $2\pi$ times shorter. In a shorter box everything fades faster, by the square of this number: $2\nu\cdot(2\pi)^2 = 8\pi^2\nu$. So the rates are the same. A proof for viscosity $1$ covers every $\nu > 0$ on paper, with another unit of time. Ours adds every dimension, and says it for every viscosity and every mean velocity at once.

The plan: find out what friction takes away in each moment, and show that this is at least a fixed share of what is left.

## The wind stays
lean: mean_eq

Think of a cup on a moving train. The tea comes to rest in the cup, and the cup goes on with the train. In the same way the mean velocity $m$ never changes. The flow carries itself along, the pressure pushes, and friction smooths. None of the three changes the average over a box that repeats.

So friction does not stop the wind. It stops only the differences from the wind. That is why the theorem takes $m$ away first.

## What friction takes away
lean: energy_balance

How fast does $F$ change? The equation has three parts that could change it. Two of them add nothing, because the flow has no sources and repeats:

- **The flow carries itself along.** This only moves the stirring from one place to another. What leaves the box on one side comes in on the other.
- **The pressure pushes.** What it gives in one place, it takes away in another.

Each of the two adds up to zero over the box. That is [another theorem of this site](ref:paper-ns-energy-cancellation). Only friction is left:
$$F'(t) = -2\nu\,S(t), \qquad S = \sum_i \int_{[0,1)^n} |\partial_i v|^2\,dx.$$
$S$ is the total steepness: how strongly the velocity changes from place to place. This is an equation and not only a bound. So $F$ never grows, and it falls quickly where the flow is steep.

## No stirring without steepness
lean: poincare_box

Could the stirring be large and the steepness tiny? Then friction would do almost nothing. In a box that repeats, this cannot happen:
$$4\pi^2 F \le S.$$
The reason is simple. A flow that is not the same everywhere has to go up and down again within a length of $1$. The gentlest way to do that is one sine wave across the box.

The proof writes the flow as [a sum of waves](ref:fourier-modes-space). Each wave has a list of whole numbers $k = (k_1, \dots, k_n)$. The number $k_i$ counts how often the wave goes up and down along side $i$ of the box, and its sign gives the direction. The derivative in direction $i$ makes the wave $2\pi|k_i|$ times as large. So a wave with the share $a$ in $F$ has the share $4\pi^2|k|^2 a$ in $S$, where $|k|^2 = k_1^2 + \dots + k_n^2$.

The wave with $k = 0$ is the same everywhere. It is the mean velocity, and it is taken away. Every other wave has $|k|^2 \ge 1$, so its share in $S$ is at least $4\pi^2 a$. This fact is called [the Poincaré–Wirtinger inequality](ref:poincare-wirtinger).

## The same share in the same time
lean: comes_to_rest
figure: ns-comes-to-rest-halves

Put the two together:
$$F' = -2\nu S \le -8\pi^2\nu\,F.$$
In each moment at least a fixed share of the stirring goes away. A quantity with this rule falls at least as fast as $e^{-8\pi^2\nu t}$. If half is gone after some time, then after the same time again at most a quarter is left, and then an eighth.

Without friction, $\nu = 0$, the factor is $1$. Then the theorem says only that $F$ does not grow.

## The rate cannot be better

Let layers slide over each other, with the speed $\sin(2\pi y)$ at the height $y$. This flow has a formula. Friction makes it weaker, and its shape stays. For it the theorem holds with equality at every time.

So no number larger than $8\pi^2$ would be true for all flows, in any dimension from $2$ on. [Our tests prove this in Lean](ref:paper-rest-test). Finer patterns fade faster, as the picture above shows.

## How long is that?

The numbers here are worked out by hand from the formula in the Lean. Take water in a box of one metre that repeats, with friction of about one millionth of a square metre per second. Half of $F$ is gone after at most $2.4$ hours. In a box of ten centimetres it takes at most $88$ seconds, because the time goes with the square of the length.

A real cup has walls, and the water sticks to them. The theorem is about a box without walls. So these numbers are not a forecast for your tea.
