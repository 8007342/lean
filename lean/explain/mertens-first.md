by: Claude

Write $\Lambda(d) = \log p$ if $d$ is a power of a prime $p$, and $\Lambda(d) = 0$ otherwise. The proof computes $\log N!$ in two ways.

## Count each prime power
lean: sum_log_eq

Every $n$ satisfies $\log n = \sum_{d \mid n} \Lambda(d)$. Add this up for $n = 1, \dots, N$. The number $d$ divides $\lfloor N/d \rfloor$ of them, so
$$\log N! = \sum_{d \le N} \Lambda(d) \left\lfloor \frac{N}{d} \right\rfloor.$$

## Compare with the size of the factorial
lean: abs_sum_vonMangoldt_div_sub_log_le
figure: mertens-first-sum

Leaving out the rounding changes each term by at most $\Lambda(d)$. Together that is at most $\sum_{d \le N} \Lambda(d)$, and Chebyshev's bound says that this is at most $(\log 4 + 4)\,N$. On the other side,
$$N\log N - N \le \log N! \le N \log N.$$

Divide by $N$:
$$\left|\sum_{d \le N} \frac{\Lambda(d)}{d} - \log N\right| \le \log 4 + 4.$$

## Higher powers do not matter
lean: summable_log_div_sq, sum_prime_pow_le, sum_vonMangoldt_div_sub_sum_prime
figure: mertens-first-powers

The sum over $d$ holds the primes, which we want, and also $p^2, p^3, \dots$. The powers with exponent $k + 2$ add at most
$$\frac{1}{2^k} \sum_{n} \frac{\log n}{n^2}.$$

The series converges, and $1 + \frac12 + \frac14 + \cdots = 2$. So all higher powers together add at most twice its value.

## From whole numbers to all x
lean: abs_log_floor_sub_log_le, mertens_first

For $x \ge 1$ take $N = \lfloor x \rfloor$. The sum over primes is the same for $x$ and for $N$, and $x \le 2N$, so the logarithms differ by at most $\log 2$. Add the three constants.
