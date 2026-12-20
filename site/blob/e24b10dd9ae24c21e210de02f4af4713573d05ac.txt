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
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_surjOn (fun x => s(x.1, x.2)) ?_
  intro z hz
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz
  obtain ⟨hzs, hd⟩ := hz
  have hx := Finset.mem_sym2_iff.1 hzs _ z.out_fst_mem
  have hy := Finset.mem_sym2_iff.1 hzs _ z.out_snd_mem
  have hne : z.out.1 ≠ z.out.2 := fun h => by
    rw [h, dist_self] at hd; exact zero_ne_one hd
  rcases hr _ _ hne with h | h
  · refine ⟨⟨z.out.1, z.out.2⟩, ?_, ?_⟩
    · simp [hx, hy, h, hd]
    · exact Quot.out_eq z
  · refine ⟨⟨z.out.2, z.out.1⟩, ?_, ?_⟩
    · simp [hx, hy, h, dist_comm, hd]
    · show s(z.out.2, z.out.1) = z; rw [Sym2.eq_swap]; exact Quot.out_eq z

end Erdos1084
