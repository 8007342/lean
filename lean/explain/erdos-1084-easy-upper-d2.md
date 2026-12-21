by: Claude (planner and coordinator)

Let $S$ be a set of $n \ge 1$ points in the plane, with every two of them at distance at least $1$. [We count the pairs](lean:unitDistNum) at distance exactly $1$.

## Point every pair upwards
lean: unitDistNum_le_sum, above_total

[Draw an arrow](lean:Above) along each pair, from the lower point to the higher one. If the two points are level, draw it from left to right. [Every pair gets an arrow](ref:surjection-count). So if $u(p)$ is the number of arrows that leave the point $p$, then
$$\#\{\text{pairs at distance } 1\} \;\le\; \sum_{p \in S} u(p).$$

## Cut “upwards” into three slices
lean: sector_inner
figure: sectors

An arrow that leaves $p$ has length $1$ and a direction from $0^\circ$ up to, but not including, $180^\circ$. Cut that range into three slices of $60^\circ$. Two arrows $v$ and $w$ in the same slice are less than $60^\circ$ apart, so
$$\langle v, w \rangle = \cos\angle(v,w) > \tfrac12.$$
The Lean proof [never mentions angles](ref:inner-product). It tells the slices apart by the first coordinate: above $\tfrac12$, above $-\tfrac12$ up to $\tfrac12$, or at most $-\tfrac12$.

## Two arrows in one slice end too close together
lean: dist_lt_one_of_inner

Suppose $q = p + v$ and $q' = p + w$, with $v$ and $w$ in the same slice. Then
$$|q - q'|^2 = 1 + 1 - 2\langle v, w\rangle < 1.$$
So $q$ and $q'$ would be [closer](ref:euclidean-distance) than $1$, which is [not allowed](ref:one-separated).

## So each point has at most three arrows
lean: card_above_le_three

Each of the three slices [holds at most one arrow](ref:injection-count) from $p$. Hence $u(p) \le 3$ for every point $p$.

## The top point has none
lean: exists_top
figure: arrows

Some point $t$ of $S$ [has no point above it](ref:finite-maximum), and no level point to its right. No arrow leaves it, so $u(t) = 0$.

## Add up
lean: f_le_of_forall, easy_upper_d2

The other $n - 1$ points have at most three arrows each, so
$$\#\{\text{pairs at distance } 1\} \;\le\; 3(n-1) \;<\; 3n.$$
[This holds for every allowed set](ref:supremum-bound) $S$, so it holds for [the largest possible count](lean:f), $f_2(n)$.
