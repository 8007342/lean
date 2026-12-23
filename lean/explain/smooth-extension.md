by: Claude

Let $f$ be smooth before the point $a$, and let every derivative $f^{(k)}(x)$ tend to a limit $c_k$ as $x$ tends to $a$ from below. We build a smooth function $b$ with $b^{(k)}(a) = c_k$ for all $k$, and let it take over at $a$.

## One term for one derivative
lean: exists_cut_monomial, exists_bound_iteratedDeriv, exists_term
figure: smooth-extension-terms

The first idea is the Taylor series $\sum_n \frac{c_n}{n!}x^n$ (with $a = 0$), but it need not converge. So we cut each term off. Take a smooth function $\varphi_n$ that equals $x^n$ near $0$ and is $0$ far away, and put
$$t_n(x) = \frac{\varphi_n(M x)}{M^n\, n!}\, c_n.$$

Near $0$ this is still $\frac{x^n}{n!}c_n$. So its $n$-th derivative at $0$ is $c_n$, and all others there are $0$. For $k < n$ the $k$-th derivative has the factor $M^k / M^n \le 1/M$. With $M$ large enough it is at most $2^{-n}$ everywhere.

## Borel's lemma
lean: borel

Now $b = \sum_n t_n$ converges, and so does the series of the $k$-th derivatives for each $k$: all but the first few terms are at most $2^{-n}$. So $b$ is smooth and may be differentiated term by term. At $0$ only the term $n = k$ is left, and $b^{(k)}(0) = c_k$.

## Fit the pieces together
lean: contDiff_glue

Use $f$ before $a$ and $b$, moved to $a$, from there on. Each derivative of the pieces matches at $a$ in the limit. A continuous function whose derivative has a limit at a point is differentiable there, with that limit as its derivative. Apply this to each derivative in turn.

## Together
lean: smooth_extension
figure: smooth-extension-glue

The new function is smooth on the whole line and equals $f$ before $a$. Many others do too: after $a$ we may add any smooth function that is flat at $a$.
