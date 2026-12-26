by: Claude

Take a simplex: a segment, a triangle, a tetrahedron, or the same thing in dimension $n$. It has $n+1$ corners $v_0, \dots, v_n$. Cut it into finitely many small simplices, as [a triangulation](ref:triangulation). Give every vertex one of the colours $0, 1, \dots, n$. There is one rule: a vertex on [the facet opposite](ref:opposite-facet) the corner $v_i$ may not have colour $i$. Sperner’s lemma says that the number of small simplices with all $n+1$ colours is odd. An odd number is not $0$, so there is always at least one.

## What the rule says
lean: color_ne_of_mem_facet

The corner $v_i$ lies on every facet but the one opposite itself, so it must have colour $i$. On a side of a big triangle only the colours of its two ends are allowed. In the middle every colour is allowed. This is the usual rule: a vertex on the face of some corners takes the colour of one of them. [We checked in Lean](ref:paper-sperner-small-cases) that the two forms agree in every dimension.

Without the rule the lemma is false. Give every vertex the colour $0$. For $n \ge 1$ no small simplex then has all the colours, and $0$ is even.

## Count doors
lean: local_parity, face_card_eq

A simplex with all $n+1$ colours has exactly $n+1$ vertices. So we look only at the small simplices with $n+1$ vertices, and call them cells. A side of a cell is what is left when one vertex is taken away. Call a side a door if its $n$ vertices have exactly the colours $0, \dots, n-1$.

A cell with all colours has exactly one door: take away the vertex with colour $n$. Any other cell has no door or two. If its colours are exactly $0, \dots, n-1$, one colour occurs twice, and taking away either of those two vertices leaves a door. So the number of doors of a cell is odd exactly when the cell has all colours.

## How many cells share a side
lean: exists_center, cell_unique_of_side, exists_cell_of_side, ridge_le_two, ridge_eq_one_iff

Take a point inside a side, away from its own edge. The plane through the side cuts the space in two halves (in dimension $n$ it is a hyperplane). In each half at most one cell has this side, because two would overlap. If the big simplex reaches into a half, there is a cell in it, because the cells cover the big simplex.

So a side belongs to at most two cells. It belongs to exactly one if it lies on a facet of the big simplex, and only then.

## Count the doors in two ways
lean: sperner_parity

[Count the pairs](ref:double-counting) of a cell and one of its doors. Cell by cell, the total is odd or even just as the number of cells with all colours is. Door by door, an inner door counts twice and an outer door once, so the total is odd or even just as the number of outer doors is. Hence
$$\#\{\text{cells with all colours}\} \equiv \#\{\text{outer doors}\} \pmod 2.$$
This step uses no geometry. It is about finite sets only, and it was proved first.

## The outer doors lie on one facet
lean: exists_facet_complex

An outer door lies on some facet of the big simplex, say the one opposite $v_i$. By the rule colour $i$ does not occur there. But a door has all of the colours $0, \dots, n-1$. So $i = n$, and all outer doors lie on the facet opposite $v_n$.

The small simplices inside this facet are a triangulation of it. This needs a proof: they must cover the whole facet.

## One dimension lower
lean: sperner_simplex_zero, lowerColor, surjOn_lowerColor_iff, sperner_simplex

The facet opposite $v_n$ is a simplex with the $n$ corners $v_0, \dots, v_{n-1}$. Colour $n$ does not occur on it, and the rule still holds. Its small simplices with all of the colours $0, \dots, n-1$ are exactly the outer doors. By the lemma in dimension $n-1$ their number is odd. So the number of cells with all colours is odd too.

The start is dimension $0$: one point, one colour, and one simplex that has it. In Lean, `lowerColor` only writes the $n+1$ colours as $n$ colours on the facet, where the last one is missing.

## The locked statement, and small cases
lean: sperner

The statement we locked is the last theorem word for word.

[Small cases counted by hand](ref:paper-sperner-small-cases) test that the Lean statement means what it should. A segment is cut in two and coloured $0, 0, 1$: exactly one piece has both colours. A triangle is cut in three at its centre, and the centre has colour $0$: exactly one piece has all three colours. With one colour everywhere on the segment, the count is $0$ and only the rule fails.
