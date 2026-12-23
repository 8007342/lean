by: Claude

Suppose $x^4 - y^4 = z^2$ with nonzero integers. We find another solution with a smaller $|x|$. Whole numbers cannot get smaller for ever, so there is no solution. This is Fermat’s infinite descent.

## Make x and y coprime
lean: exists_coprime

Divide $x$ and $y$ by their greatest common divisor $d$. Then $d^4$ divides $z^2$, so $d^2$ divides $z$, and we get a solution with $x$ and $y$ coprime and $|x|$ no larger.

## When y is odd
lean: descent_odd

Read the equation as $(y^2)^2 + z^2 = (x^2)^2$. This is a right triangle with whole sides and no common factor, so by the formula for Pythagorean triples $x^2 = m^2 + n^2$ and $y^2 = m^2 - n^2$. Multiply the two:
$$m^4 - n^4 = (xy)^2,$$
and $|m| < |x|$, because $x^2 = m^2 + n^2$ with $n \ne 0$.

## When y is even
lean: descent_even

Now $z$ is the odd side: $x^2 = m^2 + n^2$ and $y^2 = 2mn$, with $m$ and $n$ coprime. So one of them is twice a square, $2u^2$, and the other a square, $v^2$. Then $x^2 = v^4 + 4u^4$ is another triangle: $v^2 = p^2 - q^2$ and $u^2 = pq$. Since $p$ and $q$ are coprime, both are squares, $p = r^2$ and $q = s^2$, and
$$r^4 - s^4 = v^2,$$
with $|r| \le p < p^2 + q^2 = |x|$.

## The descent
lean: not_fourth_sub_fourth_eq_sq
figure: fermat-right-triangle-areas

Take a solution with the smallest $|x|$. The first step makes $x$ and $y$ coprime without making $|x|$ larger, and one of the two cases gives a solution with $|x|$ smaller still. That is impossible, so there is no solution.

The theorem says that no right triangle with whole sides has an area that is a square. With $y = 0$ excluded, it also gives the exponent 4 of Fermat’s Last Theorem.
