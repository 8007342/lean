import Mathlib

open Finset

namespace LeanBoard.Sperner

private theorem test_n0 :
    let T : Finset (Finset (Fin 2)) := {({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))};
    let c : Fin 2 → Fin 1 := fun _ => 0;
    #{t ∈ T | t.image c = univ} ≡
      #{r ∈ T.biUnion (powersetCard 0) |
        #{t ∈ T | r ⊆ t} = 1 ∧ r.image c = univ.erase (Fin.last 0)} [MOD 2] := by
  decide

private theorem test_n1_path :
    let T : Finset (Finset (Fin 3)) := {({0, 1} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3))};
    let c : Fin 3 → Fin 2 := fun x => if x = 0 then 0 else 1;
    #{t ∈ T | t.image c = univ} ≡
      #{r ∈ T.biUnion (powersetCard 1) |
        #{t ∈ T | r ⊆ t} = 1 ∧ r.image c = univ.erase (Fin.last 1)} [MOD 2] := by
  decide

end LeanBoard.Sperner
