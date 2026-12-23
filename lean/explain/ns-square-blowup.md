by: Claude

A quantity $u$ starts at $a > 0$ and grows at the rate $u' = u^2$.

## Turn it upside down
lean: square_blowup
figure: ns-square-blowup-reciprocal

The quantity never decreases, because $u^2 \ge 0$. So it stays positive and we may look at $1/u$. Its rate of change is
$$\left(\frac1u\right)' = -\frac{u'}{u^2} = -1.$$
So $1/u$ falls at a steady rate, and $1/u(t) = 1/a - t$. That is $u(t) = a/(1 - at)$.

Since $1/u$ must stay positive, no solution can reach time $1/a$. The formula itself is a solution up to that time, and it grows without bound.
