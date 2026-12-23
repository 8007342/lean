by: Claude

Let $f$ be smooth on $\mathbb{R}^n$ with $\Delta f = 0$ and $|f| \le M$. Usually one averages $f$ over large balls. Here we only integrate by parts, and count powers of the radius $R$.

## Derivatives stay harmonic
lean: pd, Harm, pd_comm, laplacian_eq_sum, Harm.pd

Partial derivatives may be taken in any order. So if $\Delta g = 0$, then $\Delta(\partial_i g) = \partial_i(\Delta g) = 0$ too.

## The gradient is controlled by the function
lean: integral_pd_eq_zero, caccioppoli

Let $\varphi$ be smooth and zero outside a bounded region. The integral of $\partial_i(\varphi^2 g\,\partial_i g)$ is $0$. Add this up over $i$, use $\Delta g = 0$, and estimate the mixed term by $2|ab| \le \frac12 a^2 + 2b^2$:
$$\int \varphi^2 |\nabla g|^2 \le 4 \int g^2 |\nabla \varphi|^2.$$

## Each derivative loses two powers
lean: exists_cutoff, Growth, Growth.pd
figure: liouville-space-cutoff

Choose $\varphi = 1$ in the ball $B_R$, $\varphi = 0$ outside $B_{2R}$, and $|\nabla\varphi|^2 \le L/R^2$. If $\int_{B_R} g^2 \le C R^a$ for all $R \ge 1$, then
$$\int_{B_R} (\partial_i g)^2 \le \frac{4L}{R^2}\, C\,(2R)^a = C' R^{a-2}.$$

## Growing more slowly than the volume means zero
lean: Growth.eq_zero_of_neg, Growth.const_eq_zero, eq_const_of_pd, Harm.eq_zero_of_growth
figure: liouville-space-exponents

Let $g$ be harmonic with $\int_{B_R} g^2 \le C R^a$ and $a < n$. If $a < 0$, the integrals tend to $0$. But they grow with $R$, so they are $0$, and $g = 0$. Otherwise each $\partial_i g$ has the exponent $a - 2$. After finitely many such steps the exponent is negative. So, step by step backwards, all $\partial_i g$ are $0$ and $g$ is a constant $c$. Then $c^2$ times the volume of $B_R$, which is a constant times $R^n$, is at most $C R^a$. Since $a < n$, this forces $c = 0$.

## Together
lean: liouville_space

A bounded $f$ has $\int_{B_R} f^2 \le C R^n$. So each $\partial_i f$ is harmonic with exponent $n - 2 < n$, and is $0$. Hence $f$ is constant.
