# Without Friction: Why a Flow in the Plane Lasts

This note tells the story of `plane_euler_global` (`lean/LeanBoard/Euler2D/Global.lean`) and of its first half, `space_euler_short_time`.

> **What is proved.** Take a smooth flow in the plane without divergence that repeats on the unit square, with viscosity 0 and no outside force. A smooth periodic solution starts from it and lasts for all times $t \ge 0$. In space the same is proved for some short time.

> **What is not proved.** Nothing about flows with friction in space, and so nothing about Clay's problem, which asks for viscosity above 0. Nothing about later times in space. In November 2026 Levent Alpöge, Tristan Buckmaster and Matei Coiculescu published a proof that some smooth periodic flow in space without friction breaks down. We read its statement and did not run its Lean proof.

The plane theorem is known since Witold Wolibner's paper of 1933. Close theorems were proved in Lean before ours, for flows in the whole plane that do not repeat. `lean/journal/euler-2d/README.md` has the list.

## 1. What Friction Did, and What Must Replace It

In the proof with friction, small waves were calmed at a rate $\nu|k|^2$, and every bound was paid for with that. With $\nu = 0$ the same estimates are empty. It does not help to let $\nu$ go to 0 in the finished theorem either: its bounds get worse and worse on the way.

The replacement is a fact about the plane. The vorticity $\omega$ is a number, and the flow carries it along unchanged:
$$\partial_t\omega + v\cdot\nabla\omega = 0 .$$
So $\max|\omega|$ never grows.

## 2. One Derivative Too Many

First a solution must exist at all, for a short time. The term $(u\cdot\nabla)u$ has one derivative more than $u$. In the sum $\sum|k|^{2m}\langle(u\cdot\nabla)u,u\rangle$ the pairs $(k,n)$ and $(n,k)$ cancel up to the difference of their weights, and that difference gives the derivative back. `galerkin3_nonlin_Hm` proves this for $m \ge 3$, and $Y_m' \le C\sqrt{Y_3}\,Y_m$ follows.

The estimate is done in space. A plane flow is a space flow that does not depend on the third direction. By uniqueness it stays so.

## 3. A Logarithm Saves the Plane

A bound on $\omega$ does not bound $\nabla v$. It fails by a logarithm only:
$$|\nabla v| \le C\bigl(\delta\,\max|\nabla\omega| + W(1+\log(1/\delta))\bigr).$$
Textbooks prove this with singular integrals. `LogBound.lean` uses Gaussian means instead. The mean of $f$ at the scale $r$ goes from $f(x)$ at $r = 0$ to almost nothing at a large scale. Its change with $r$ is an integral against the Laplacian of $f$. One integration by parts is good for small $r$, two are good for large $r$, and $\delta$ is where the proof changes from one to the other.

With $\delta = 1/\max|\nabla\omega|$ the growth is $y' \le C\,y(1+\log y)$, so $y$ is at most about $e^{e^{Ct}}$: absurdly large, and finite. With $y^2$ in the place of $y\log y$ the bound would be infinite at a finite time.

## 4. A Maximum Has No Derivative

The place where $|\nabla\omega|$ is largest can jump. `carried_lt_barrier` avoids the question. It takes a smooth curve $b(t)$ that starts above the maximum. If the maximum ever touched $b$, look at the first time and place. There the quantity grows along the flow more slowly than $b$, so it cannot have come up to it.

## 5. From Every $[0,T]$ to All Times

Up to $T$ there is one bound, so one length of the short time serves for every restart, and finitely many reach $T$. The solutions up to $1, 2, 3, \dots$ agree by uniqueness. With each pressure set to 0 at the origin the pressures agree too.

## 6. A Test That Must Move

A single shear flow is allowed, but without friction it stays as it is for ever, and then the theorem says little. The test takes two that cross, $(\sin 2\pi y, \sin 4\pi x)$. `cross_moves` proves that no solution from it can stay equal to it. `SpaceTest.lean` does the same in space.

## 7. Where to Find Each Step

| Step | File in `lean/LeanBoard/Euler2D/` | Main theorem |
|---|---|---|
| No derivative is lost | `Local.lean` | `galerkin3_nonlin_Hm` |
| A short time in space, for waves and for a flow | `Local.lean`, `SpaceShort.lean` | `euler3_local`, `space_euler_short_time` |
| A short time in the plane | `Plane.lean` | `euler2_local` |
| The flow carries its vorticity | `Carried.lean` | `vorticity_carried` |
| The barrier | `Carried.lean` | `carried_lt_barrier` |
| The logarithmic bound | `LogBound.lean` | `gradient_log_bound` |
| A bound on every $[0,T]$ | `Apriori.lean` | `euler2_apriori` |
| All times | `Global.lean` | `plane_euler_global` |
| Flows that must change | `Test.lean`, `SpaceTest.lean` | `cross_global`, `cross3_short` |
