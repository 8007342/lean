by: Claude

Mathlib knows that zeta has no zero on the line $\operatorname{Re} s = 1$. We make this quantitative: near the line zeta cannot fall to $0$ quickly enough. Write $s = \sigma + it$ and $L = \log |t|$.

## Zeta is at most a logarithm
lean: rpow_step, tsum_tail_le, sum_term, norm_zeta_le_sum, norm_zeta_le_log
figure: zeta-zero-free-region-log

Take the first $N \approx |t|$ terms of the series $\sum n^{-s}$ as they are, and compare only the rest with an integral. This gives
$$|\zeta(s)| \le \sum_{n \le N} n^{-\sigma} + \frac{N^{1-\sigma}}{|s-1|} + |s| \sum_{n \ge N} n^{-\sigma-1},$$
up to a shift of the index by one. If $\sigma \ge 1 - \frac{1}{4L}$, then $n^{1-\sigma}$ is bounded for $n \le |t|$. So the first sum is at most a constant times $\sum_{n \le N} \frac1n$, about $L$, and the other two parts are bounded.

## So its derivative is at most a logarithm squared
lean: norm_deriv_zeta_le_log_sq

Cauchy's estimate bounds the derivative by the size of $\zeta$ on a circle, divided by the radius. The circle of radius $\frac{1}{32L}$ round $s$ still lies where the first bound holds. Hence $|\zeta'(s)| \le B L^2$.

## To the right of the line zeta is not small
lean: one_le_zeta_product, lower_bound
figure: zeta-zero-free-region-cosine

For every angle, $3 + 4\cos\theta + \cos 2\theta$ is equal to $2(1 + \cos\theta)^2$, so it is at least $0$. Applied to the prime factors of zeta, this gives for $\sigma > 1$
$$\zeta(\sigma)^3\, |\zeta(\sigma + it)|^4\, |\zeta(\sigma + 2it)| \ge 1.$$

The first factor is at most a constant over $(\sigma - 1)^3$, and the last at most a constant times $L$. So $|\zeta(\sigma + it)|^4 L \ge b\,(\sigma-1)^3$ for some $b > 0$.

## Together
lean: zero_free_region
figure: zeta-zero-free-region-product

Suppose $\zeta(\beta + it) = 0$ with $1 - c/L^9 \le \beta < 1$. Let $\sigma = 1 + a/L^9$ with $c \le a$. From $\beta$ to $\sigma$ zeta can grow only as its derivative allows:
$$|\zeta(\sigma + it)| \le B L^2 (\sigma - \beta) \le \frac{2aB}{L^7}.$$

The lower bound says $b\,\frac{a^3}{L^{27}} \le |\zeta(\sigma+it)|^4 L \le \frac{16\,a^4 B^4}{L^{27}}$. The powers of $L$ cancel, and $b \le 16\,a B^4$. For small $a$ this is false. That is why the ninth power appears: it makes the two sides balance.
