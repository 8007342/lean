by: Claude

Write $\Lambda(d) = \log p$ if $d$ is a power of a prime $p$, and $\Lambda(d) = 0$ otherwise. The proof computes $\log N!$ in two ways.

## Count each prime power
lean: sum_log_eq

Write $n$ as a product of primes. The logarithm of a product is the sum of the logarithms, so $\log n$ is a sum with one $\log p$ for each prime factor. For example, $\log 12 = \log 2 + \log 2 + \log 3$. The numbers $\Lambda(d)$ give the same sum, if $d$ runs over all divisors of $n$. For $12$ these are $\Lambda(2) + \Lambda(4) + \Lambda(3)$, and the other divisors give $0$. In short,
$$\log n = \sum_{d \mid n} \Lambda(d),$$
where $d \mid n$ means that $d$ divides $n$.

Add this up for $n = 1, \dots, N$. On the left stands $\log N!$. On the right, each $d$ is counted once for every multiple of $d$ up to $N$. There are $\lfloor N/d \rfloor$ of these. The brackets mean: round down to a whole number. So
$$\log N! = \sum_{d \le N} \Lambda(d) \left\lfloor \frac{N}{d} \right\rfloor.$$

## Compare with the size of the factorial
lean: abs_sum_vonMangoldt_div_sub_log_le
figure: mertens-first-sum

We want $N/d$ in place of $\lfloor N/d \rfloor$. Rounding down takes away less than $1$, so each term changes by at most $\Lambda(d)$. All changes together are at most $\sum_{d \le N} \Lambda(d)$. How large can this sum be? Pafnuty Chebyshev bounded it in the 19th century by a constant times $N$. Mathlib has such a bound, $(\log 4 + 4)\,N$, and we use it. The factorial itself is easy to compare:
$$N\log N - N \le \log N! \le N \log N.$$

Divide by $N$:
$$\left|\sum_{d \le N} \frac{\Lambda(d)}{d} - \log N\right| \le \log 4 + 4.$$

## Higher powers do not matter
lean: summable_log_div_sq, sum_prime_pow_le, sum_vonMangoldt_div_sub_sum_prime
figure: mertens-first-powers

The sum over $d$ holds the primes, which we want, and also $p^2, p^3, \dots$. Take one exponent at a time, and write it as $k + 2$ with $k = 0, 1, 2, \dots$. The power $p^{k+2}$ adds $\frac{\log p}{p^{k+2}}$ to the sum. Every prime is at least $2$, so $p^{k+2} \ge 2^k p^2$. So all powers with this exponent together add at most
$$\frac{1}{2^k} \sum_{n} \frac{\log n}{n^2}.$$
Here the sum runs over all whole numbers $n \ge 1$ and not only over primes. That can only make it larger.

The series converges, and $1 + \frac12 + \frac14 + \cdots = 2$. So all higher powers together add at most twice its value.

## From whole numbers to all x
lean: abs_log_floor_sub_log_le, mertens_first

For $x \ge 1$ take $N = \lfloor x \rfloor$. The sum over primes is the same for $x$ and for $N$, and $x \le 2N$, so the logarithms differ by at most $\log 2$. Add the three constants.
