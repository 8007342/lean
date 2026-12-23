by: Claude

The first theorem says that $A(t) = \sum_{p \le t} \frac{\log p}{p}$ is $\log t$ up to a constant $K$. We divide each term by $\log p$ to reach $\sum 1/p$.

## Sum by parts
lean: abs_sum_div_log_sub_le
figure: mertens-second-parts

Let $2 \le a \le b$. Summation by parts turns the sum over the primes in $(a, b]$ into
$$\sum_{a < p \le b} \frac1p = \frac{A(b)}{\log b} - \frac{A(a)}{\log a} + \int_a^b \frac{A(t)}{t\,\log^2 t}\,dt.$$

Put $A(t) = \log t + R(t)$ with $|R(t)| \le K$. The part with $\log t$ gives exactly $\log\log b - \log\log a$. The part with $R$ is at most
$$\frac{K}{\log b} + \frac{K}{\log a} + K\left(\frac1{\log a} - \frac1{\log b}\right) = \frac{2K}{\log a}.$$

## A sum that settles down has a limit
lean: exists_limit_of_tail_le
figure: mertens-second-limit

So the difference $g(x) = \sum_{p \le x} \frac1p - \log\log x$ changes by at most $2K/\log a$ after $a$. This bound tends to $0$. Then $g$ has a limit $M$, and $g(a)$ is within $2K/\log a$ of it.

## Together
lean: mertens_second

This is the theorem, with $C = 2K$. The proof does not tell the value of $M$.
