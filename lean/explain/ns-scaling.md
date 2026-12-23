by: Claude

Take a flow $u$ with pressure $p$ that obeys [the equations](lean:IsSolution) in $n$-dimensional space. For $\ell > 0$, look at $u_\ell(t,x) = \ell\,u(\ell^2 t, \ell x)$ and $p_\ell(t,x) = \ell^2 p(\ell^2 t, \ell x)$.

## Every term gets the same factor
lean: laplacian_comp_smul, gradient_comp_smul
figure: ns-scaling-zoom

Each derivative in space brings out one factor $\ell$, and a derivative in time brings out $\ell^2$. Together with the factors in front, all four terms of the equation are multiplied by $\ell^3$:
$$\partial_t u_\ell,\quad (u_\ell\cdot\nabla)u_\ell,\quad \nu\Delta u_\ell,\quad \nabla p_\ell.$$
So the equation still holds. The divergence is multiplied by $\ell^2$, and zero stays zero.

## What happens to the energy
lean: scaling
figure: ns-scaling-energy

Substitute $y = \ell x$. The square of the speed gives $\ell^2$, and the volume gives $\ell^{-n}$. The energy is multiplied by $\ell^{2-n}$. For $n = 2$ that is $1$. For $n = 3$ it is $1/\ell$, which shrinks as we zoom in.

## Is the definition sensible?
lean: isSolution_zero, not_isSolution_id

Two small checks: a fluid at rest is a solution, and the flow $x \mapsto x$, which spreads out everywhere, is not.
