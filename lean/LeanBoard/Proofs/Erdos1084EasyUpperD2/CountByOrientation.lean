import LeanBoard.Defs.Erdos1084

/-!
Orient every pair by a relation `r` that relates any two distinct points in at least one
direction. Then the unit-distance pairs number at most the sum of the out-degrees.

Paper proof. Send `(p, q)` with `p, q ∈ s`, `r p q`, `dist p q = 1` to the unordered pair `s(p, q)`.
Every pair counted by `unitDistNum` is hit: with `z.out = (x, y)` we have `x, y ∈ s`,
`dist x y = 1`, so `x ≠ y`, so `r x y` or `r y x`. Hence the count is at most the number of ordered
pairs, which is the sum of the out-degrees.

Mathlib: `Finset.card_sigma` (right to left), `Finset.card_le_card_of_surjOn`,
`Finset.mem_sym2_iff`, `Finset.mk_mem_sym2_iff`, `Sym2.out_fst_mem`, `Sym2.out_snd_mem`,
`Quot.out_eq`, `Sym2.eq_swap`, `dist_comm`, `dist_self`.
-/

namespace Erdos1084

open scoped Finset

theorem unitDistNum_le_sum {X : Type*} [MetricSpace X] (s : Finset X) (r : X → X → Prop)
    [DecidableRel r] (hr : ∀ p q, p ≠ q → r p q ∨ r q p) :
    unitDistNum s ≤ ∑ p ∈ s, #{q ∈ s | r p q ∧ dist p q = 1} := by
  sorry

end Erdos1084
