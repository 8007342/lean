by: Claude (planner and coordinator)

For a number $n$ and a step $k$, count the primes that divide $n+k$ but none of $n, n+1, \dots, n+k-1$. Call them [the new primes](lean:v) of $n+k$. We look for a step $k$ with [at least two new primes](lean:v₀).

## Large primes are always new
lean: one_lt_v₀_of_two_primes
figure: primes

Let $p$ be a prime factor of $n+k$ with $p > k$. If $p$ also divided $n+i$ for some $i < k$, it would divide the difference $k - i$, which lies between $1$ and $k$. That is impossible, because $p > k$. So it is enough to find a step $k$ for which $n+k$ has two different prime factors larger than $k$.

## An even number is a power of two, or we are done
lean: eq_two_pow_or_two_primes_of_even

One of $n$ and $n+1$ is even. If that even number is not a power of two, [it has an odd prime factor](ref:power-of-two-or-odd-prime) besides $2$. That gives two different primes, with $k = 0$ or $k = 1$. Both are larger than $k$, so both are new.

## Numbers just above a power of two
lean: three_dvd_two_pow_add_one, two_pow_add_one_ne_three_pow, exists_prime_dvd_two_pow_add_one

If $m$ [is odd](ref:odd-power-sum), then $3$ divides $2^m + 1$. For $m \ge 5$ there is [a second odd prime factor](ref:only-one-prime-factor), because $2^m + 1$ is never a power of $3$. Suppose $2^m + 1 = 3^c$. Since $32$ divides $2^m$,
$$3^c \equiv 1 \pmod{32}.$$
The first power of $3$ that leaves the rest $1$ modulo $32$ is $3^8$. [This forces](ref:order-modulo) $8$ to divide $c$. Now look modulo $5$. There $3^4 = 81$ leaves the rest $1$, so $3^8$ does too, and so does $3^c$. Then $5$ divides $3^c - 1 = 2^m$, which is impossible, because $2$ is the only prime factor of $2^m$.

## Numbers just below a power of four
lean: exists_two_primes_dvd_two_pow_even_sub_one

For $t \ge 2$,
$$2^{2t} - 1 = (2^t - 1)(2^t + 1).$$
Both factors are odd and greater than $1$. A prime that divides both would divide their difference, which is $2$. But $2$ divides no odd number, so [they share no prime](ref:coprime). [Each gives a prime](ref:prime-factor-exists) of its own. We use this for $n = 2^{2t} - 1$ itself, with $k = 0$. There every prime factor counts as new.

## Four cases finish the proof
lean: one_lt_v₀_of_dvd, v0_gt_1

If $n = 2^a$ with $a$ odd, use $n + 1 = 2^a + 1$. If $n = 2^a$ with $a$ even, use $n + 2 = 2(2^{a-1} + 1)$. If $n = 2^a - 1$ with $a$ odd, use $n + 2 = 2^a + 1$. If $n = 2^a - 1$ with $a$ even, use $n$ itself. The exponents too small for these arguments leave exactly [the excepted values](ref:paper-erdos-selfridge-1967) $0, 1, 2, 3, 4, 7, 8$ and $16$.
