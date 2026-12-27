import LeanBoard.Defs.ClayNavierStokes

/-!
# Definition: a mirror

Trusted: this file's hash is in `lean/statements.lock`. Written for this project. Tests in
`LeanBoard/Mirror/Attack.lean`: `trusted_mirror` (in space it is `(a, b, c) ↦ (-a, b, c)`, twice the mirror is nothing,
and it leaves exactly the points with `x_k = 0` in place).
-/

namespace ClayNavierStokes

/-- The mirror picture of a point `x`: its coordinate `k` changes its sign, and the others stay as they are. In space,
with `k = 0`, it turns `(a, b, c)` into `(-a, b, c)`. The mirror itself is the plane `x_k = 0`. For a velocity it is the
same rule: an arrow that points at the mirror is turned round, and an arrow along the mirror stays as it is. -/
noncomputable def mirror {n : ℕ} (k : Fin n) (x : Space n) : Space n :=
  WithLp.toLp 2 fun i => if i = k then -x i else x i

end ClayNavierStokes
