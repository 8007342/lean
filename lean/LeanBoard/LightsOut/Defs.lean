import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Lights Out: Sutner's All-Ones Theorem and Quiet-Pattern Characterization

Known mathematics: Klaus Sutner, "Linear cellular automata and the garden-of-eden",
Mathematical Intelligencer 11 (1989), 49–53. Earlier Lean 4 proofs of Sutner's all-ones theorem
for all finite graphs exist in `yamagishi-lab/yamagishi-math` (21 November 2026) and
`AshishBora/lights-out-lean` (27 December 2026). This file gives our own proof together with
the general quiet-pattern orthogonality characterization, supporting the exact `3 × 3`, `4 × 4`,
and `5 × 5` grid theorems and counts in `LeanBoard.LightsOut.Grids`.
-/

namespace LeanBoard.LightsOut

open SimpleGraph Matrix Finset

section ZMod2Helpers

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

lemma zmod2_eq_neg (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_natCast_eq_zero_iff_even (k : ℕ) : (k : ZMod 2) = 0 ↔ Even k := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

end ZMod2Helpers

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The closed neighborhood of `v` in `G`: `v` itself together with all adjacent vertices. -/
def closedNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter fun w => w = v ∨ G.Adj v w

@[simp]
lemma mem_closedNbhd {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} :
    w ∈ closedNbhd G v ↔ w = v ∨ G.Adj v w := by
  simp [closedNbhd]

/-- The light configuration after pressing the buttons in `P` on starting board `b`. -/
def applyPresses (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ZMod 2) (P : Finset V) (v : V) : ZMod 2 :=
  b v + ((closedNbhd G v ∩ P).card : ZMod 2)

/-- A position `b` can be switched off if some set of button presses turns every light to `0`. -/
def CanSwitchOff (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2) : Prop :=
  ∃ P : Finset V, applyPresses G b P = 0

/-- A quiet pattern is a set of button presses that leaves every light unchanged. -/
def IsQuiet (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) : Prop :=
  ∀ v : V, ((closedNbhd G v ∩ Q).card : ZMod 2) = 0

/-- The all-lit board (every light on). -/
def allOnes (V : Type*) : V → ZMod 2 := fun _ => 1

/-- The closed neighborhood matrix `M = 1 + A` of `G` over `ZMod 2`. -/
def closedAdj (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V (ZMod 2) :=
  1 + G.adjMatrix (ZMod 2)

lemma closedAdj_isSymm (G : SimpleGraph V) [DecidableRel G.Adj] : (closedAdj G).IsSymm := by
  ext i j
  simp only [closedAdj, transpose_apply, Matrix.add_apply, Matrix.one_apply]
  have hA : G.adjMatrix (ZMod 2) j i = G.adjMatrix (ZMod 2) i j := by
    have := congrFun (congrFun (G.isSymm_adjMatrix (α := ZMod 2)) i) j
    simpa [transpose_apply] using this
  rw [hA]
  by_cases h : i = j <;> simp [h, eq_comm]

lemma closedAdj_diag (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    closedAdj G v v = 1 := by
  simp [closedAdj, adjMatrix_apply]

/-- Indicator vector of a finite set of vertices over `ZMod 2`. -/
def indicator (P : Finset V) : V → ZMod 2 := fun v => if v ∈ P then 1 else 0

/-- Support of a `ZMod 2` vector. -/
def support (x : V → ZMod 2) : Finset V :=
  Finset.univ.filter fun v => x v = 1

@[simp]
lemma mem_support {x : V → ZMod 2} {v : V} : v ∈ support x ↔ x v = 1 := by
  simp [support]

@[simp]
lemma indicator_support (x : V → ZMod 2) : indicator (support x) = x := by
  ext v
  simp only [indicator, mem_support]
  rcases zmod2_eq_zero_or_one (x v) with h | h <;> simp [h]

@[simp]
lemma support_indicator (P : Finset V) : support (indicator P) = P := by
  ext v
  simp only [mem_support, indicator]
  by_cases h : v ∈ P <;> simp [h]

lemma indicator_injective : Function.Injective (indicator (V := V)) := by
  intro P Q h
  rw [← support_indicator P, ← support_indicator Q, h]

lemma closedAdj_apply (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) :
    closedAdj G v w = if w = v ∨ G.Adj v w then 1 else 0 := by
  simp only [closedAdj, Matrix.add_apply, Matrix.one_apply, adjMatrix_apply]
  by_cases hv : v = w
  · subst hv; simp
  · have hw : w ≠ v := Ne.symm hv
    by_cases ha : G.Adj v w <;> simp [hv, hw, ha]

lemma closedAdj_mulVec_indicator (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (v : V) :
    (closedAdj G *ᵥ indicator P) v = ((closedNbhd G v ∩ P).card : ZMod 2) := by
  simp only [mulVec, dotProduct, closedAdj_apply, indicator]
  have h : (∑ w : V, (if w = v ∨ G.Adj v w then (1 : ZMod 2) else 0) *
      (if w ∈ P then 1 else 0)) =
      ∑ w : V, if w ∈ closedNbhd G v ∩ P then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Finset.mem_inter, mem_closedNbhd]
    by_cases h1 : w = v ∨ G.Adj v w <;> by_cases h2 : w ∈ P <;> simp [h1, h2]
  rw [h, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  congr 2
  ext w
  simp

lemma canSwitchOff_iff_exists_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ZMod 2) :
    CanSwitchOff G b ↔ ∃ x : V → ZMod 2, closedAdj G *ᵥ x = b := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨indicator P, ?_⟩
    ext v
    have hv := congrFun hP v
    simp only [applyPresses, Pi.zero_apply, ← closedAdj_mulVec_indicator] at hv
    have := congrArg (· + b v) hv
    rw [zero_add, add_comm (b v), add_assoc, zmod2_add_self, add_zero] at this
    exact this
  · rintro ⟨x, hx⟩
    refine ⟨support x, ?_⟩
    ext v
    simp only [applyPresses, Pi.zero_apply, ← closedAdj_mulVec_indicator, indicator_support, hx]
    exact zmod2_add_self (b v)

lemma isQuiet_iff_mulVec_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) :
    IsQuiet G Q ↔ closedAdj G *ᵥ indicator Q = 0 := by
  constructor
  · intro hQ
    ext v
    rw [closedAdj_mulVec_indicator]
    exact hQ v
  · intro hQ v
    rw [← closedAdj_mulVec_indicator]
    exact congrFun hQ v

lemma even_meet_iff_dotProduct_zero (Q : Finset V) (b : V → ZMod 2) :
    Even (Q.filter fun v => b v = 1).card ↔ dotProduct (indicator Q) b = 0 := by
  rw [← zmod2_natCast_eq_zero_iff_even]
  suffices h : dotProduct (indicator Q) b = ((Q.filter fun v => b v = 1).card : ZMod 2) by
    rw [h]
  simp only [dotProduct, indicator]
  have heq : (∑ v : V, (if v ∈ Q then (1 : ZMod 2) else 0) * b v) =
      ∑ v : V, if v ∈ Q.filter fun v => b v = 1 then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Finset.mem_filter]
    rcases zmod2_eq_zero_or_one (b v) with hb | hb <;> by_cases hv : v ∈ Q <;> simp [hv, hb]
  rw [heq, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  congr 2
  ext v
  simp

end Definitions

section GridGraph

/-- The `m × n` rectangular grid graph on `Fin m × Fin n` with 4-neighbor adjacency. -/
def gridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj p q := ((p.1 : ℤ) - q.1).natAbs + ((p.2 : ℤ) - q.2).natAbs = 1
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun p h => by omega⟩

instance instDecidableRelGridGraph (m n : ℕ) : DecidableRel (gridGraph m n).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = 1))

end GridGraph

section LinearAlgebra

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a symmetric matrix `M` over `ZMod 2`, `b` lies in `range M` if and only if `b` is
orthogonal to every vector in `ker M`. -/
theorem exists_mulVec_iff_orthogonal_ker_of_isSymm (M : Matrix V V (ZMod 2))
    (hSym : M.IsSymm) (b : V → ZMod 2) :
    (∃ x : V → ZMod 2, M *ᵥ x = b) ↔ ∀ v : V → ZMod 2, M *ᵥ v = 0 → dotProduct v b = 0 := by
  let T : (V → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) := Matrix.mulVecLin M
  let W : Submodule (ZMod 2) (V → ZMod 2) := LinearMap.range T
  let K : Submodule (ZMod 2) (V → ZMod 2) := LinearMap.ker T
  let resK : (V → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) K :=
    { toFun := fun y =>
        { toFun := fun v => dotProduct v.1 y
          map_add' := fun u v => by simp [add_dotProduct]
          map_smul' := fun r v => by simp [smul_dotProduct] }
      map_add' := fun y₁ y₂ => by
        ext v; simp [dotProduct_add]
      map_smul' := fun r y => by
        ext v; simp [dotProduct_smul] }
  have hresK_surj : Function.Surjective resK := by
    intro f
    obtain ⟨g, hg⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
    let F : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 := f.comp g
    refine ⟨fun i => F (Pi.single i 1), ?_⟩
    ext v
    change dotProduct v.1 (fun i => F (Pi.single i 1)) = f v
    have hv : v.1 = ∑ i : V, v.1 i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hF : F v.1 = ∑ i : V, v.1 i * F (Pi.single i 1) := by
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, smul_eq_mul]
    have hFv : F v.1 = f v := by
      have hg' : g (K.subtype v) = v := LinearMap.congr_fun hg v
      change f (g (K.subtype v)) = f v
      rw [hg']
    rw [← hFv, hF]
    rfl
  have hle : W ≤ LinearMap.ker resK := by
    rintro y ⟨x, rfl⟩
    ext v
    change dotProduct v.1 (M *ᵥ x) = 0
    have hcomm : dotProduct v.1 (M *ᵥ x) = dotProduct (M *ᵥ v.1) x := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hSym.eq, dotProduct_comm]
    rw [hcomm, show M *ᵥ v.1 = 0 from v.2, zero_dotProduct]
  have hfrW : Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) K =
      Module.finrank (ZMod 2) (V → ZMod 2) :=
    LinearMap.finrank_range_add_finrank_ker T
  have hfrRes : Module.finrank (ZMod 2) (LinearMap.range resK) +
      Module.finrank (ZMod 2) (LinearMap.ker resK) =
      Module.finrank (ZMod 2) (V → ZMod 2) :=
    LinearMap.finrank_range_add_finrank_ker resK
  have hfrRange : Module.finrank (ZMod 2) (LinearMap.range resK) = Module.finrank (ZMod 2) K := by
    rw [LinearMap.range_eq_top.2 hresK_surj, finrank_top, Subspace.dual_finrank_eq]
  have hfrEq : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) (LinearMap.ker resK) := by
    omega
  have hEq : W = LinearMap.ker resK := Submodule.eq_of_le_of_finrank_eq hle hfrEq
  constructor
  · intro hb v hv
    have hmem : b ∈ LinearMap.ker resK := hEq ▸ hb
    exact LinearMap.congr_fun hmem ⟨v, hv⟩
  · intro horth
    have hmem : b ∈ LinearMap.ker resK := by
      ext v
      exact horth v.1 v.2
    rw [← hEq] at hmem
    exact hmem

/-- **Quiet-pattern orthogonality characterization.** On any finite graph, a position `b` can be
switched off if and only if it meets every quiet pattern in an even number of lit squares. -/
theorem canSwitchOff_iff_orthogonal_quiet (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ZMod 2) :
    CanSwitchOff G b ↔ ∀ Q : Finset V, IsQuiet G Q → Even (Q.filter fun v => b v = 1).card := by
  rw [canSwitchOff_iff_exists_mulVec,
    exists_mulVec_iff_orthogonal_ker_of_isSymm (closedAdj G) (closedAdj_isSymm G)]
  constructor
  · intro h Q hQ
    rw [even_meet_iff_dotProduct_zero]
    exact h (indicator Q) ((isQuiet_iff_mulVec_eq_zero G Q).1 hQ)
  · intro h v hv
    have hQ : IsQuiet G (support v) := by
      rw [isQuiet_iff_mulVec_eq_zero, indicator_support]
      exact hv
    have := (even_meet_iff_dotProduct_zero (support v) b).1 (h (support v) hQ)
    rwa [indicator_support] at this

private lemma dotProduct_symm_diag_one_fin :
    ∀ {N : ℕ} (M : Matrix (Fin N) (Fin N) (ZMod 2)),
      M.IsSymm → (∀ i, M i i = 1) →
      ∀ v : Fin N → ZMod 2, dotProduct v (M *ᵥ v) = dotProduct v (fun _ => 1)
  | 0, _, _, _, _ => by simp [dotProduct]
  | N + 1, M, hSym, hdiag, v => by
    let M' : Matrix (Fin N) (Fin N) (ZMod 2) := fun i j => M i.succ j.succ
    let v' : Fin N → ZMod 2 := fun i => v i.succ
    have hSym' : M'.IsSymm := by
      ext i j
      exact congrFun (congrFun hSym i.succ) j.succ
    have hdiag' : ∀ i, M' i i = 1 := fun i => hdiag i.succ
    have ih := dotProduct_symm_diag_one_fin M' hSym' hdiag' v'
    have hcross : ∀ j : Fin N, M j.succ 0 = M 0 j.succ := fun j => by
      have := congrFun (congrFun hSym 0) j.succ
      simpa [transpose_apply] using this
    simp only [dotProduct, mulVec, Fin.sum_univ_succ, hdiag 0, one_mul, mul_one] at ih ⊢
    calc
      v 0 * (v 0 + ∑ j : Fin N, M 0 j.succ * v j.succ) +
          ∑ i : Fin N, v i.succ * (M i.succ 0 * v 0 + ∑ j : Fin N, M i.succ j.succ * v j.succ)
        = (v 0 * v 0 + ∑ j : Fin N, v 0 * (M 0 j.succ * v j.succ)) +
            ((∑ i : Fin N, v i.succ * (M i.succ 0 * v 0)) +
              ∑ i : Fin N, v i.succ * ∑ j : Fin N, M i.succ j.succ * v j.succ) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => mul_add _ _ _
      _ = v 0 + ((∑ j : Fin N, v 0 * (M 0 j.succ * v j.succ)) +
            (∑ j : Fin N, v 0 * (M 0 j.succ * v j.succ))) +
            ∑ i : Fin N, v' i * ∑ j : Fin N, M' i j * v' j := by
          rw [zmod2_mul_self]
          have hpair : (∑ i : Fin N, v i.succ * (M i.succ 0 * v 0)) =
              ∑ j : Fin N, v 0 * (M 0 j.succ * v j.succ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hcross j]
            ring
          rw [hpair]
          change _ = _
          ring
      _ = v 0 + ∑ i : Fin N, v' i := by
          rw [zmod2_add_self, add_zero, ih]

/-- For every finite graph `G` and vector `v : V → ZMod 2`,
`v ⬝ᵥ (closedAdj G *ᵥ v) = v ⬝ᵥ 1` in `ZMod 2`. -/
lemma dotProduct_closedAdj_self (G : SimpleGraph V) [DecidableRel G.Adj] (v : V → ZMod 2) :
    dotProduct v (closedAdj G *ᵥ v) = dotProduct v (allOnes V) := by
  let e := Fintype.equivFin V
  let M : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) (ZMod 2) :=
    fun i j => closedAdj G (e.symm i) (e.symm j)
  have hSym : M.IsSymm := by
    ext i j
    have := congrFun (congrFun (closedAdj_isSymm G) (e.symm i)) (e.symm j)
    exact this
  have hdiag : ∀ i, M i i = 1 := fun i => closedAdj_diag G (e.symm i)
  have h := dotProduct_symm_diag_one_fin M hSym hdiag (v ∘ e.symm)
  simpa [M, dotProduct, mulVec, allOnes, ← Equiv.sum_comp e.symm] using h

/-- **Sutner's All-Ones Theorem (1989).** On every finite simple graph, the all-lit Lights Out
board can be switched off. -/
theorem sutner_all_ones (G : SimpleGraph V) [DecidableRel G.Adj] :
    CanSwitchOff G (allOnes V) := by
  rw [canSwitchOff_iff_exists_mulVec,
    exists_mulVec_iff_orthogonal_ker_of_isSymm (closedAdj G) (closedAdj_isSymm G)]
  intro v hv
  rw [← dotProduct_closedAdj_self G v, hv, dotProduct_zero]

/-- Corollary: every `m × n` Lights Out grid can be switched off from all-lit. -/
theorem sutner_grid (m n : ℕ) : CanSwitchOff (gridGraph m n) (allOnes (Fin m × Fin n)) :=
  sutner_all_ones (gridGraph m n)

end LinearAlgebra

end LeanBoard.LightsOut
