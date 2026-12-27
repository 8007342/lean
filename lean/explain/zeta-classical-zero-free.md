by: Claude

Suppose zeta has a zero $\beta + it$ very close to the line $\operatorname{Re} s = 1$. We look at $-\zeta'/\zeta$ just to the right of the line. The pole of zeta at $1$ pushes it up, and the zero pushes it down. An inequality for cosines says that the zero cannot win, so it cannot be too close. Write $L = \log|t|$.

## A disc without zeros
lean: norm_logDeriv_le_of_ne_zero

Let $f$ be analytic, without zeros and at most $M$ in size on a disc of radius $R$ round $c$. Then $f = f(c)\,e^h$ with $h(c) = 0$, and the real part of $h$ is at most $\log(M/|f(c)|)$. Schwarz's lemma turns this into a bound for the derivative:
$$\left|\frac{f'}{f}(c)\right| = |h'(c)| \le \frac{2}{R}\,\log\frac{M}{|f(c)|}.$$

## Take the zeros out, one at a time
lean: exists_div_blaschke, blaschke_term_nonneg, neg_re_logDeriv_le_aux, neg_re_logDeriv_le
figure: zeta-classical-zero-free-blaschke

If $f$ has a zero $\rho$ in the disc, divide by the factor that vanishes at $\rho$ and has size $1$ on the circle. The quotient is still at most $M$. At the centre, the division takes
$$\frac{1}{c - \rho} - \frac{\overline{c - \rho}}{R^2}$$
out of $f'/f$. Its real part is not negative when $\rho$ lies to the left of $c$. So each zero we know lowers the bound of $-\operatorname{Re}\frac{f'}{f}(c)$, and the others may be left out.

The process stops: each division by a zero in a smaller disc of radius $r$ makes the value at the centre larger by at least the factor $R/r$, but that value never exceeds $M$.

## Three facts about zeta
lean: neg_re_logDeriv_zeta_le_pole, three_four_one, inv_norm_zeta_le, zeta_in_disc
figure: zeta-classical-zero-free-pull

- Near $1$, $-\frac{\zeta'}{\zeta}(\sigma) \le \frac{1}{\sigma - 1} + C$, because the pole is simple.
- For $\sigma > 1$, $-\frac{\zeta'}{\zeta}$ is the sum of $\Lambda(n)\,n^{-s}$. As $3 + 4\cos\theta + \cos 2\theta$ is equal to $2(1+\cos\theta)^2$, it is at least $0$.
- In a disc of radius $\frac12$ round $\sigma + it$, zeta is at most $C|t|$. At the centre it is at least $(\sigma - 1)/C$.

The second fact, written out, is
$$-3\,\frac{\zeta'}{\zeta}(\sigma) - 4 \operatorname{Re}\frac{\zeta'}{\zeta}(\sigma + it) - \operatorname{Re}\frac{\zeta'}{\zeta}(\sigma + 2it) \ge 0.$$

## Together
lean: exists_small, real_contradiction, neg_re_logDeriv_zeta_le, log_bound, classical_zero_free_region
figure: zeta-classical-zero-free-341

Let $\sigma = 1 + a/L$. The disc round $\sigma + it$ contains the zero, and the disc round $\sigma + 2it$ needs none. With the third fact, both bounds are a constant times $L + \log\frac1a$. Put into the inequality, this gives
$$\frac{4}{\sigma - \beta} \le \frac{3}{\sigma - 1} + K + 40L + 20\log\frac1a = \frac{3L}{a} + K + 40L + 20\log\frac1a.$$

For a small $a$, the last three terms are at most $\frac{L}{2a}$. If $\beta$ were at least $1 - \frac{a}{8L}$, then $\sigma - \beta \le \frac{9a}{8L}$, and the left side would be at least $\frac{32}{9}\cdot\frac{L}{a}$. But $\frac{32}{9} > \frac72$, a contradiction. So the region is free of zeros with $c = a/8$. The four beats the three: that is the whole secret.
