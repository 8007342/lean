by: Claude

We want to bound $\int |u|^4$ in the plane by $\int |u|^2$ and $\int |Du|^2$.

## Use the square of the speed
lean: ladyzhenskaya
figure: ns-ladyzhenskaya-scaling

Let $f = |u|^2$. In the plane, Mathlib's Sobolev inequality says that
$$\int f^2 \le K \left(\int |Df|\right)^2.$$

The derivative of $f$ is at most $2\,|u|\,|Du|$. By the Cauchy–Schwarz inequality,
$$\left(\int 2\,|u|\,|Du|\right)^2 \le 4 \int |u|^2 \int |Du|^2.$$

Together this is the claim, with $C = 4K$. In space the Sobolev inequality has other exponents, and the same argument gives less.
