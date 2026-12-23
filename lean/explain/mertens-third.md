by: Claude

A product is easier to study through its logarithm. Taking logarithms turns the product over primes into a sum, and the second theorem already knows most of that sum.

## Split the logarithm
lean: logCorr
figure: mertens-third-error

For every prime $p$,
$$\log\left(1 - \frac1p\right) = -\frac1p + r_p, \qquad r_p = \log\left(1 - \frac1p\right) + \frac1p.$$

The series of the logarithm shows $|r_p| \le 2/p^2$. The sum of $1/p^2$ is finite, so $\sum_p r_p$ converges to some number $S$.

## Together
lean: mertens_third
figure: mertens-third-product

The second theorem says $\sum_{p \le x} \frac1p = \log\log x + M + o(1)$. Therefore
$$\log\Bigl(\log x \prod_{p \le x} \Bigl(1 - \frac1p\Bigr)\Bigr) = \log\log x - \sum_{p \le x} \frac1p + \sum_{p \le x} r_p \longrightarrow S - M.$$

The two double logarithms cancel. So the product times $\log x$ tends to $c = e^{S - M}$, which is positive because it is an exponential. That $c = e^{-\gamma}$ is a further theorem, and this proof does not show it.
