import LeanBoard.Defs.Erdos1084

/-!
If `q` and `q'` are both at distance 1 from `p`, and the inner product of `q - p` and `q' - p`,
written in coordinates, exceeds `1/2`, then `q` and `q'` are less than 1 apart.

Paper proof. `dist q q' ^ 2 = |q - p|² + |q' - p|² - 2 ⟪q - p, q' - p⟫ < 1 + 1 - 1 = 1`.
In Lean: rewrite the three distances with `EuclideanSpace.dist_eq`, `Fin.sum_univ_two`,
`Real.dist_eq`, `sq_abs`; for the goal use `Real.sqrt_lt' one_pos`, for the hypotheses
`Real.sqrt_eq_one`; finish with `nlinarith` (it is linear after `ring_nf`).
-/

namespace Erdos1084

open scoped EuclideanGeometry

theorem dist_lt_one_of_inner {p q q' : ℝ^ 2} (hq : dist p q = 1) (hq' : dist p q' = 1)
    (h : 1 / 2 < (q 0 - p 0) * (q' 0 - p 0) + (q 1 - p 1) * (q' 1 - p 1)) :
    dist q q' < 1 := by
  have hq2 : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 1 := by
    simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] at hq
    exact Real.sqrt_eq_one.mp hq
  have hq2' : (p 0 - q' 0) ^ 2 + (p 1 - q' 1) ^ 2 = 1 := by
    simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] at hq'
    exact Real.sqrt_eq_one.mp hq'
  simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  rw [Real.sqrt_lt' one_pos]
  nlinarith [hq2, hq2', h]

end Erdos1084
