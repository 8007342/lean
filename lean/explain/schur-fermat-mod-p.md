by: Claude

Fix an exponent $n \ge 1$. We show that every large enough prime $p$ has remainders $x, y, z$, none of them $0$, with $x^n + y^n \equiv z^n \pmod p$. The idea is Schur’s: colour the remainders by which “kind” of $n$-th power they are, and find one colour that contains a sum.

## Triangles of one colour
lean: TriangleRamsey, ramseyBound, ramseyBound_ge_two, triangleRamsey_ramseyBound

Join every two of many points by a line, and colour each line with one of $k$ colours. If there are enough points, some three points are joined by three lines of one colour. Take one point: it has many lines, so by the pigeonhole principle many of them share a colour $a$. If two of their other ends are joined in colour $a$, that is the triangle. If not, those ends use only $k - 1$ colours among themselves, and we repeat. The number of points needed, $R(k)$, grows like $k!$.

## From triangles to sums
lean: cast_ne_zero_of_lt, fermat_of_triangleRamsey

Colour each nonzero remainder $d$ modulo $p$ by its “kind”: write $d = g^e$ for a fixed generator $g$, and use $e$ modulo $n$ as the colour, so $n$ colours. Two remainders of one colour differ by a factor that is an $n$-th power. Now take the points $0, 1, \dots, p-1$ and colour the line between $i < j$ by the colour of $j - i$. A triangle $i < j < l$ of one colour gives $a = j - i$, $b = l - j$ and $a + b = l - i$, all of one colour, all nonzero since $p > l - i$. Write them as $g^r u^n$, $g^r v^n$, $g^r w^n$ and cancel $g^r$: then $u^n + v^n = w^n$ with $u, v, w$ nonzero.

## The theorem
lean: exists_nonzero_fermat_mod_prime

Take $N = R(n)$. Every prime above $N$ has enough points for a triangle of one colour, and so a nonzero solution.

This is why Fermat’s Last Theorem cannot be proved by remainders alone: for each exponent, from some prime on, the remainders always have solutions. Any proof must use something about whole numbers that remainders do not see.
