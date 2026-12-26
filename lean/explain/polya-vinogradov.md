by: Claude

Let $\chi$ be a primitive Dirichlet character modulo $q > 1$. Write $e(t) = e^{2\pi i t}$. We want a bound for $S = \sum_{M \le n < N} \chi(n)$ that does not depend on the natural numbers $M$ and $N$.

## Trade the character for waves
lean: gaussSum_mul_sum

Let $\tau = \sum_a \bar\chi(a)\,e(a/q)$ be the Gauss sum of the inverse character. Because $\chi$ is primitive, $\chi(n)\,\tau = \sum_a \bar\chi(a)\,e(an/q)$ for every $n$. Add this up over $n$:
$$S\,\tau = \sum_{a} \bar\chi(a) \sum_{M \le n < N} e(an/q).$$

## Each wave cancels itself
lean: norm_geom_sum_Ico_le, two_mul_min_le_sin, two_div_norm_stdAddChar_sub_one_le
figure: polya-vinogradov-waves

The inner sum is geometric. However long it is, its absolute value is at most $2/|e(a/q) - 1|$. The distance from $e(a/q)$ to $1$ is $2\sin(\pi a/q)$, and the sine is at least twice the distance from $a/q$ to the nearer of $0$ and $1$. So for $0 < a < q$ the inner sum is at most
$$\frac q2 \left(\frac1a + \frac1{q-a}\right).$$

For $a = 0$ the wave does not cancel, but there $\bar\chi(0) = 0$.

## Add up the waves
lean: sum_one_div_val_le
figure: polya-vinogradov-bound

$\sum_{a < q} 1/a$ is at most $1 + \log q$, and the terms $1/(q-a)$ are the same numbers in the other order. So
$$|S\,\tau| \le q\,(1 + \log q).$$

## Divide by the Gauss sum
lean: norm_sum_le, polya_vinogradov
figure: polya-vinogradov-walk

Mathlib knows that $|\tau| = \sqrt q$. So $|S| \le \sqrt q\,(1 + \log q)$. Since $q \ge 2$, the $1$ is at most $\log q / \log 2$, and one constant is enough.
