import Mathlib
import LeanBoard.Sperner.Parity

open Finset

namespace LeanBoard.Sperner

private theorem segment_triangulation :
    let T : Finset (Finset (Fin 3)) := {({0, 1} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3))};
    let c : Fin 3 → Fin 2 := ![0, 0, 1];
    #{t ∈ T | t.image c = univ} ≡
      #{r ∈ T.biUnion (powersetCard 1) |
        #{t ∈ T | r ⊆ t} = 1 ∧ r.image c = univ.erase (Fin.last 1)} [MOD 2] := by
  let T : Finset (Finset (Fin 3)) := {({0, 1} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3))}
  let c : Fin 3 → Fin 2 := ![0, 0, 1]
  have hcard : ∀ t ∈ T, #t = 1 + 1 := by
    intro t ht
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> decide
  have hridge : ∀ r : Finset (Fin 3), #r = 1 → #{t ∈ T | r ⊆ t} ≤ 2 := by
    intro r hr
    revert r hr
    decide
  exact sperner_parity T hcard hridge c

private theorem broken_ridge_rule :
    let T : Finset (Finset (Fin 4)) := {({0, 1} : Finset (Fin 4)), ({0, 2} : Finset (Fin 4)), ({0, 3} : Finset (Fin 4))};
    let c : Fin 4 → Fin 2 := ![0, 1, 1, 1];
    ¬ (∀ r : Finset (Fin 4), #r = 1 → #{t ∈ T | r ⊆ t} ≤ 2) ∧
      ¬ (#{t ∈ T | t.image c = univ} ≡
          #{r ∈ T.biUnion (powersetCard 1) |
            #{t ∈ T | r ⊆ t} = 1 ∧ r.image c = univ.erase (Fin.last 1)} [MOD 2]) := by
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := h ({0} : Finset (Fin 4)) (by decide)
    revert h0
    decide
  · decide

end LeanBoard.Sperner
