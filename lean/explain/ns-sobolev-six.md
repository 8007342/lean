by: Claude

Let $u$ be a once continuously differentiable flow in space that is zero outside a bounded region. We want one constant $C$, the same for every such flow, with
$$\int |u|^6 \le C \left(\int |Du|^2\right)^3.$$

## Start from the general inequality
lean: sobolev_six
figure: ns-sobolev-six-exponents

Mathlib proves an inequality for many dimensions and exponents. In dimension $3$ it bounds the size of $u$ measured with exponent $q$ by the size of $Du$ measured with exponent $p$, if
$$\frac1q = \frac1p - \frac13.$$

With $p = 2$ this gives $\frac1q = \frac12 - \frac13 = \frac16$, so $q = 6$:
$$\left(\int |u|^6\right)^{1/6} \le K \left(\int |Du|^2\right)^{1/2}.$$

Raise both sides to the sixth power. The left side becomes $\int |u|^6$ and the right side $K^6 \left(\int |Du|^2\right)^3$, so $C = K^6$ works.

## Why the number six
figure: ns-sobolev-six-zoom
Zoom into a flow: replace $u(x)$ by $u(\lambda x)$. Then $\int |u|^6$ is divided by $\lambda^3$, and $\int |Du|^2$ by $\lambda$. Both sides of the inequality change by the same factor $\lambda^{-3}$. With any other exponent than $6$ the factors would differ, and zooming far enough would break the inequality.
