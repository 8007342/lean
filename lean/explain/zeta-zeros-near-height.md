by: Claude

A function that is not too large on the edge of a disc and not too small at its centre cannot have many zeros inside. We use this for zeta in a disc round $2 + iT$.

## A series that reaches further left
lean: term, norm_cpow_sub_le, norm_term_le

The series $\zeta(s) = \sum n^{-s}$ converges only for $\operatorname{Re} s > 1$. Compare each term with the integral of $t^{-s}$ from $n$ to $n+1$. Multiplied by $s - 1$, the difference is
$$a_n(s) = (s-1)\,n^{-s} + (n+1)^{1-s} - n^{1-s}.$$

The power $t^{-s}$ changes slowly, and so $|a_n(s)| \le |s-1|\,|s|\,n^{-\operatorname{Re} s - 1}$. These numbers have a finite sum for every $s$ with $\operatorname{Re} s > 0$. In Lean the numbering starts at $0$, so the term with index $n$ there is $a_{n+1}$ here.

## Zeta grows slowly
lean: one_add_tsum_term_of_one_lt, one_add_tsum_term, norm_zeta_le

For $\operatorname{Re} s > 1$ the differences of powers cancel in a row, and $1 + \sum a_n(s) = (s-1)\,\zeta(s)$. Both sides are analytic for $\operatorname{Re} s > 0$, so they agree there too. Hence, for $\operatorname{Re} s \ge \delta > 0$ and $s \ne 1$,
$$|\zeta(s)| \le \frac{1}{|s-1|} + |s| \sum_n n^{-\delta-1}.$$

## Zeta is not small at the centre
lean: one_third_le_norm_zeta
figure: zeta-zeros-near-height-centre

If $\operatorname{Re} s = 2$, then $\zeta(s)$ differs from $1$ by at most $\sum_{n \ge 2} n^{-2} = \frac{\pi^2}{6} - 1 < \frac23$. So $|\zeta(s)| \ge \frac13$.

## Count with Jensen's bound
lean: ncard_zeros_le

Let $f$ be analytic in a disc of radius $R$, at most $M$ in size on its edge, and not $0$ at the centre $c$. Then a smaller disc of radius $r$ holds at most
$$\frac{\log (M/|f(c)|)}{\log (R/r)}$$
zeros. Mathlib has this for zeros with multiplicity. Counting each zero once can only give less.

## Together
lean: zeta_zeros_near_height
figure: zeta-zeros-near-height-discs

Take $c = 2 + iT$, $R = \frac{15}{8}$ and $r = \frac74$. The big disc stays to the right of $\operatorname{Re} s = \frac18$ and away from $1$, so there $|\zeta| \le M$ with $M$ a constant times $T$. The small disc holds every zero with $\operatorname{Re} s \ge \frac12$ and $|\operatorname{Im} s - T| \le \frac12$, because zeta has no zero with $\operatorname{Re} s \ge 1$. The bound is a constant plus $\log T$, over a constant, and that is at most $C \log T$.
