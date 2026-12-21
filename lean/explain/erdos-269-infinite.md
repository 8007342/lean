by: Claude (planner and coordinator)

Fix an infinite set $P$ of primes. Call a positive integer [smooth](ref:smooth-number) if all its prime factors are in $P$, and [list the smooth numbers in order](lean:a): $a_1 = 1 < a_2 < a_3 < \cdots$. Let $L_n$ be [the least common multiple](lean:partialLcm) of $a_1, \dots, a_n$. The claim is that $\sum_{n \ge 1} 1/L_n$ is irrational. The sum in Lean has one more term at the start, for the empty list, whose least common multiple counts as $1$. So it is larger by exactly $1$, and one sum is irrational exactly when the other is. The case of a finite set $P$ with at least two primes is a different question. [It is open](ref:paper-formal-conjectures-269), and nothing here is about it.

## Small tails are enough
lean: irrational_of_small_tails

Each $L_n$ [divides the next one](lean:partialLcm_pos_and_dvd). Suppose the sum were a fraction $A/B$. Multiply it by $B L_N$. The terms up to $N$ become whole numbers, because $L_n$ divides $L_N$ for $n \le N$. So what is left,
$$B \sum_{n > N} \frac{L_N}{L_n},$$
is also a whole number, and it is positive. If we can find an $N$ for which the sum $\sum_{n>N} L_N/L_n$ is smaller than $1/B$, we have a whole number strictly between $0$ and $1$, which is impossible. So we must show that [these tails](ref:series-tail) can be made as small as we like.

## What the least common multiple looks like
lean: a_enum, partialLcm_pos_and_dvd, factorization_partialLcm

The powers $q, q^2, q^3, \dots$ of a prime $q \in P$ are smooth, so each one [is on the list](lean:a_enum). So [the exponent](ref:factorization-lcm) of $q$ in $L_n$ is exactly the largest $e$ with $q^e \le a_n$. Every estimate below comes from this.

## Stop just before a prime of P
lean: tail_lcm_one

Choose $N$ so that the next number on the list is a prime $p \in P$. No earlier number is divisible by $p$, so $p$ is [a new factor](lean:tail_lcm_one): every later $L_n$ is divisible by $p L_N$, and each term of the tail is at most $1/p$. Once the list has also passed a larger prime $p' \in P$, a second new factor has come in, and each term is at most $1/(p p')$.

## Far away, the terms fall like 1/m²
lean: tail_lcm_two, sum_inv_sq_le

Fix two primes $r < s$ of $P$, both smaller than $p$. When the list has reached a number $m$, the powers of $r$ and of $s$ in the least common multiple have each grown to [within a factor](lean:tail_lcm_two) $r$ or $s$ of $m$. Together with the new factor $p$ this gives
$$\frac{L_N}{L_n} \le \frac{r s p}{m^2}.$$
The sum of $1/m^2$ [over whole numbers](ref:sum-inverse-squares) $m \ge M$ is at most $2/M$. The same estimate shows that the series converges in the first place (`summable_partialLcm`).

## Adding up three zones
lean: tail_bound
figure: zones

Pick a large number $C$ and cut the tail into three zones. Up to $p'$ (or $Cp$, if that comes first) each term is at most $1/p$, so what matters is how many smooth numbers there are. From $p'$ to $Cp$ there are at most $Cp$ terms of size at most $1/(pp')$, together at most $C/p$. Beyond $Cp$ the terms fall like $1/m^2$ and add up to at most $2rs/C$. If the first zone holds at most $\varepsilon p$ smooth numbers, [the whole tail](ref:infinite-sum-bound) is at most
$$\varepsilon + \frac{C}{p} + \frac{2rs}{C}.$$
Take $C$ large first, and then $p$ much larger than $C$. Only the first zone is left to control.

## A prime with few smooth numbers after it
lean: exists_good_prime, summable_of_lacunary, exists_small_product, smooth_count_le

We need arbitrarily large primes $p < p'$ in $P$ with at most $\varepsilon p$ smooth numbers in the first zone. Suppose this fails from some point on. Then the gap from $p$ to $p'$ always holds more than $\varepsilon p$ numbers, so $p' > (1+\varepsilon)p$. The primes of $P$ grow at least like a [geometric series](ref:geometric-series), and $\sum_{p \in P} 1/p$ is finite.

But the sum of $1/q$ [over all primes is infinite](ref:prime-reciprocals), so the primes outside $P$ carry an infinite sum. Then finitely many primes $q$ outside $P$ [make the product](ref:one-minus-exp) $\prod (1 - 1/q)$ as small as we like. [No smooth number is divisible](ref:count-coprime) by any of these $q$, so smooth numbers make up only [a tiny share](ref:totient-product) of the numbers below $Cp$. That is fewer than $\varepsilon p$ of them once $p$ is large, a contradiction. This handles crowded and sparse sets $P$ in one step.

## Putting it together
lean: small_tail, infinite

Given $\varepsilon$, choose $C$, then [a good prime](lean:exists_good_prime) $p$, and stop the list just before $p$. The three zones add up to less than $\varepsilon$. So the tails are as small as we like, and the sum is irrational.
