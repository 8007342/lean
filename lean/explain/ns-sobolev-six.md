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
Take a flow and shrink it: replace $u(x)$ by $u(\lambda x)$, with a number $\lambda > 0$. For $\lambda = 2$ the same picture fits into half the length. What happens to the two integrals?

- **The left side.** The speeds are the same, but the flow fills a volume that is $\lambda^3$ times smaller. So $\int |u|^6$ is divided by $\lambda^3$.
- **The right side.** The velocity now changes over shorter lengths, so $Du$ is $\lambda$ times as large, and $|Du|^2$ is $\lambda^2$ times as large. The volume is again $\lambda^3$ times smaller. So $\int |Du|^2$ is multiplied by $\lambda^2/\lambda^3 = 1/\lambda$. Its third power is divided by $\lambda^3$.

Both sides are divided by the same number $\lambda^3$, so the inequality stays as it was. With any other exponent than $6$ the factors would differ, and a $\lambda$ that is large enough, or small enough, would break the inequality.
