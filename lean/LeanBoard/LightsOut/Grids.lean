import LeanBoard.LightsOut.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Exact Lights Out Characterizations for `3 × 3`, `4 × 4`, and `5 × 5` Grids

Using kernel-checked `Nat`-bitmask algebraic certificates over `ZMod 2` (kernel reduction only, no
enumeration of `2 ^ 25` boards), this file proves:

* `3 × 3`: every position is solvable (`512 = 2 ^ 9` of `512`), and the all-ones solution is
  unique (press the four corners and the center).
* `4 × 4`: a position can be switched off if and only if it meets each of `4` basis quiet
  patterns in an even number of lit squares — exactly `4096 = 2 ^ 12` of the `65536 = 2 ^ 16`
  positions. Single light `(0, 1)` cannot be switched off.
* `5 × 5`: a position can be switched off if and only if it meets each of `2` basis quiet
  patterns in an even number of lit squares — exactly `8388608 = 2 ^ 23` of the
  `33554432 = 2 ^ 25` positions. Single light `(0, 1)` cannot be switched off.
-/

namespace LeanBoard.LightsOut

open SimpleGraph Matrix Finset
open scoped Classical

section BitmaskCert

/-- Convert a boolean to `ZMod 2`. -/
def boolToZMod : Bool → ZMod 2
  | false => 0
  | true => 1

lemma boolToZMod_xor (a b : Bool) : boolToZMod (xor a b) = boolToZMod a + boolToZMod b := by
  cases a <;> cases b <;> decide

/-- Bit `i` of a natural number as an element of `ZMod 2`. -/
def bitToZMod (mask i : ℕ) : ZMod 2 := boolToZMod (mask.testBit i)

/-- Parity of the lowest `m` bits of `x`. -/
def parityNat : ℕ → ℕ → Bool
  | 0, _ => false
  | m + 1, x => xor (x.testBit m) (parityNat m x)

lemma boolToZMod_parityNat (m x : ℕ) :
    boolToZMod (parityNat m x) = ∑ i ∈ Finset.range m, bitToZMod x i := by
  induction m with
  | zero => simp [parityNat, boolToZMod]
  | succ m ih =>
    rw [parityNat, boolToZMod_xor, ih, Finset.sum_range_succ, add_comm]
    rfl

lemma dot_bitToZMod (N a b : ℕ) :
    (∑ j : Fin N, bitToZMod a j.val * bitToZMod b j.val) = boolToZMod (parityNat N (a &&& b)) := by
  rw [boolToZMod_parityNat, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bitToZMod, Nat.testBit_and]
  cases a.testBit j.val <;> cases b.testBit j.val <;> decide

/-- Flattened row-major index of a grid cell `(r, c)`. -/
def gridIdx {n : ℕ} (p : Fin n × Fin n) : Fin (n * n) :=
  ⟨p.1.val * n + p.2.val, by
    have hr := p.1.isLt
    have hc := p.2.isLt
    nlinarith⟩

/-- Inverse of `gridIdx`: cell `(i / n, i % n)`. -/
def gridOfIdx {n : ℕ} (hn : 0 < n) (i : Fin (n * n)) : Fin n × Fin n :=
  (⟨i.val / n, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩,
   ⟨i.val % n, Nat.mod_lt i.val hn⟩)

/-- Equivalence between `Fin n × Fin n` and `Fin (n * n)`. -/
def gridEquiv (n : ℕ) (hn : 0 < n) : Fin n × Fin n ≃ Fin (n * n) where
  toFun := gridIdx
  invFun := gridOfIdx hn
  left_inv p := by
    ext
    · dsimp [gridIdx, gridOfIdx]
      rw [mul_comm p.1.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp [gridIdx, gridOfIdx]
      rw [mul_comm p.1.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv i := by
    ext
    dsimp [gridIdx, gridOfIdx]
    rw [mul_comm (i.val / n) n]
    exact Nat.div_add_mod i.val n

/-- Convert a `Nat` bitmask into a subset of `Fin n × Fin n`. -/
def maskToFinset (n mask : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => mask.testBit (p.1.val * n + p.2.val) = true

lemma indicator_maskToFinset {n : ℕ} (hn : 0 < n) (mask : ℕ) (p : Fin n × Fin n) :
    indicator (maskToFinset n mask) p = bitToZMod mask (gridEquiv n hn p).val := by
  simp only [indicator, maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    bitToZMod, gridEquiv, gridIdx, Equiv.coe_fn_mk]
  cases mask.testBit (p.1.val * n + p.2.val) <;> simp [boolToZMod]

/-- Whether two flat cell indices `i, j` on an `n × n` grid are equal or orthogonally adjacent. -/
def closedAdjBool (n i j : ℕ) : Bool :=
  let r1 := i / n; let c1 := i % n
  let r2 := j / n; let c2 := j % n
  decide (r1 = r2 ∧ c1 = c2) ||
  decide ((r1 : ℤ) - r2 = 1 ∧ c1 = c2) ||
  decide ((r2 : ℤ) - r1 = 1 ∧ c1 = c2) ||
  decide (r1 = r2 ∧ (c1 : ℤ) - c2 = 1) ||
  decide (r1 = r2 ∧ (c2 : ℤ) - c1 = 1)

/-- Bitmask of row `i` of the closed neighborhood matrix on an `n × n` grid. -/
def rowMaskLoop (n i : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if closedAdjBool n i m then rowMaskLoop n i m ||| (1 <<< m) else rowMaskLoop n i m

def rowMask (n i : ℕ) : ℕ := rowMaskLoop n i (n * n)

lemma testBit_rowMaskLoop (n i m j : ℕ) :
    (rowMaskLoop n i m).testBit j = (decide (j < m) && closedAdjBool n i j) := by
  induction m with
  | zero => simp [rowMaskLoop]
  | succ m ih =>
    simp only [rowMaskLoop]
    by_cases h : closedAdjBool n i m = true
    · simp only [h, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
      by_cases hjm : j = m
      · subst hjm; simp [h]
      · have hlt : (j < m + 1) ↔ (j < m) := by omega
        by_cases hjlt : j < m
        · have : ¬ (j ≥ m) := by omega
          simp [hjlt, hlt, this]
        · have hge : m ≤ j := by omega
          have hsub : j - m ≠ 0 := by omega
          have htb : (1 : ℕ).testBit (j - m) = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have : 1 / 2 ^ (j - m) = 0 := Nat.div_eq_of_lt (by
              have : 2 ^ 1 ≤ 2 ^ (j - m) := Nat.pow_le_pow_right (by norm_num) (by omega)
              omega)
            simp [this]
          simp [hjlt, hlt, hge, htb]
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hjm : j = m
      · subst hjm; simp [h]
      · have hlt : (j < m + 1) ↔ (j < m) := by omega
        by_cases hjlt : j < m <;> simp [hjlt, hlt]

lemma closedAdjBool_eq_decide (n i j : ℕ) :
    closedAdjBool n i j =
      decide ((i / n = j / n ∧ i % n = j % n) ∨
        (((i / n : ℕ) : ℤ) - (j / n : ℕ)).natAbs +
          (((i % n : ℕ) : ℤ) - (j % n : ℕ)).natAbs = 1) := by
  apply Bool.eq_iff_iff.2
  simp only [closedAdjBool, Bool.or_eq_true, decide_eq_true_eq]
  omega

lemma bitToZMod_rowMask {n : ℕ} (hn : 0 < n) (i j : Fin (n * n)) :
    bitToZMod (rowMask n i.val) j.val =
      closedAdj (gridGraph n n) (gridOfIdx hn i) (gridOfIdx hn j) := by
  rw [closedAdj_apply]
  simp only [bitToZMod, rowMask, testBit_rowMaskLoop, j.isLt, decide_true, Bool.true_and,
    closedAdjBool_eq_decide]
  split_ifs with h
  · have hb : (i.val / n = j.val / n ∧ i.val % n = j.val % n) ∨
        (((i.val / n : ℕ) : ℤ) - (j.val / n : ℕ)).natAbs +
          (((i.val % n : ℕ) : ℤ) - (j.val % n : ℕ)).natAbs = 1 := by
      simp only [gridGraph, gridOfIdx, Prod.mk.injEq, Fin.ext_iff] at h
      omega
    rw [decide_eq_true hb]; rfl
  · have hb : ¬ ((i.val / n = j.val / n ∧ i.val % n = j.val % n) ∨
        (((i.val / n : ℕ) : ℤ) - (j.val / n : ℕ)).natAbs +
          (((i.val % n : ℕ) : ℤ) - (j.val % n : ℕ)).natAbs = 1) := by
      simp only [gridGraph, gridOfIdx, Prod.mk.injEq, Fin.ext_iff] at h
      omega
    rw [decide_eq_false hb]; rfl

/-- Check `Q * M = 0` over `ZMod 2` using `Nat` bitmasks. -/
def checkQM (n : ℕ) (quiet : List ℕ) : Bool :=
  quiet.all fun q => (List.range (n * n)).all fun j =>
    !parityNat (n * n) (q &&& rowMask n j)

/-- Check `Q * C = I_k` over `ZMod 2` where `C_u = e_{freeIdx[u]}`. -/
def checkQC (freeIdx quiet : List ℕ) : Bool :=
  (List.range quiet.length).all fun t =>
    (List.range freeIdx.length).all fun u =>
      (quiet.getD t 0).testBit (freeIdx.getD u 0) == decide (t = u)

/-- Compute `(C * Q)_{i, j}` in `ZMod 2` as a `Bool`. -/
def cqEntry (freeIdx quiet : List ℕ) (i j : ℕ) : Bool :=
  (List.range quiet.length).foldl
    (fun acc t => if freeIdx.getD t 0 == i then xor acc ((quiet.getD t 0).testBit j) else acc)
    false

lemma boolToZMod_foldl_xor (l : List ℕ) (f : ℕ → Bool) (init : Bool) :
    boolToZMod (l.foldl (fun acc t => xor acc (f t)) init) =
      boolToZMod init + (l.map fun t => boolToZMod (f t)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, boolToZMod_xor, add_assoc]

lemma boolToZMod_cqEntry (freeIdx quiet : List ℕ) (i j : ℕ) :
    boolToZMod (cqEntry freeIdx quiet i j) =
      ∑ t : Fin quiet.length,
        (if freeIdx.getD t.val 0 = i then (1 : ZMod 2) else 0) *
          bitToZMod (quiet.getD t.val 0) j := by
  unfold cqEntry
  have heq : (List.range quiet.length).foldl
      (fun acc t => if freeIdx.getD t 0 == i then xor acc ((quiet.getD t 0).testBit j) else acc)
      false =
      (List.range quiet.length).foldl
      (fun acc t => xor acc (decide (freeIdx.getD t 0 = i) && (quiet.getD t 0).testBit j))
      false := by
    congr 1; funext acc t
    by_cases h : freeIdx.getD t 0 = i
    · have hb : (freeIdx.getD t 0 == i) = true := beq_iff_eq.2 h
      rw [if_pos hb, decide_eq_true h, Bool.true_and]
    · have hb : (freeIdx.getD t 0 == i) = false := beq_eq_false_iff_ne.2 h
      rw [if_neg (by rw [hb]; exact Bool.false_ne_true), decide_eq_false h, Bool.false_and,
        Bool.xor_false]
  rw [heq, boolToZMod_foldl_xor, boolToZMod, zero_add]
  have hlist : ∀ (f : ℕ → ZMod 2) (m : ℕ), ((List.range m).map f).sum = ∑ t : Fin m, f t.val := by
    intro f m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Fin.sum_univ_castSucc]
      rfl
  rw [hlist]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : freeIdx.getD t.val 0 = i
  · rw [decide_eq_true h, Bool.true_and, if_pos h, one_mul]; rfl
  · rw [decide_eq_false h, Bool.false_and, if_neg h, zero_mul]; rfl

/-- Check `M * R + C * Q = I_{n^2}` over `ZMod 2`, where `rightInv` stores columns of `R`. -/
def checkMRCQ (n : ℕ) (freeIdx quiet rightInv : List ℕ) : Bool :=
  (List.range (n * n)).all fun i =>
    (List.range (n * n)).all fun j =>
      xor (parityNat (n * n) (rowMask n i &&& rightInv.getD j 0)) (cqEntry freeIdx quiet i j) ==
        decide (i = j)

/-- **Master certificate theorem for `n × n` Lights Out.** From three small kernel-checked
bitmask matrix equations (`Q * M = 0`, `Q * C = I_k`, `M * R + C * Q = I`), deduce:
1. Every pattern in `quiet` is a quiet pattern.
2. A position `b` can be switched off iff it meets every pattern in `quiet` in an even number of
   lit squares.
3. The exact number of solvable positions is `2 ^ (n * n - k)`. -/
theorem grid_cert_spec {n k : ℕ} (hn : 0 < n) (freeIdx quiet rightInv : List ℕ)
    (hlenF : freeIdx.length = k) (hlenQ : quiet.length = k)
    (hfree : ∀ t : Fin k, freeIdx.getD t.val 0 < n * n)
    (hQM : checkQM n quiet = true)
    (hQC : checkQC freeIdx quiet = true)
    (hMRCQ : checkMRCQ n freeIdx quiet rightInv = true) :
    (∀ t : Fin k, IsQuiet (gridGraph n n) (maskToFinset n (quiet.getD t.val 0))) ∧
    (∀ b : Fin n × Fin n → ZMod 2,
      CanSwitchOff (gridGraph n n) b ↔
        ∀ t : Fin k, Even ((maskToFinset n (quiet.getD t.val 0)).filter fun p => b p = 1).card) ∧
    Fintype.card { b : Fin n × Fin n → ZMod 2 // CanSwitchOff (gridGraph n n) b } =
      2 ^ (n * n - k) := by
  let e := gridEquiv n hn
  let M : Matrix (Fin (n * n)) (Fin (n * n)) (ZMod 2) :=
    fun i j => closedAdj (gridGraph n n) (e.symm i) (e.symm j)
  let Qmat : Matrix (Fin k) (Fin (n * n)) (ZMod 2) :=
    fun t j => bitToZMod (quiet.getD t.val 0) j.val
  let Rmat : Matrix (Fin (n * n)) (Fin (n * n)) (ZMod 2) :=
    fun i j => bitToZMod (rightInv.getD j.val 0) i.val
  let Cmat : Matrix (Fin (n * n)) (Fin k) (ZMod 2) :=
    fun i t => if freeIdx.getD t.val 0 = i.val then 1 else 0
  have hM_eq : ∀ i j : Fin (n * n), M i j = bitToZMod (rowMask n i.val) j.val := fun i j =>
    (bitToZMod_rowMask hn i j).symm
  have hM_symm : M.IsSymm := by
    ext i j
    exact congrFun (congrFun (closedAdj_isSymm (gridGraph n n)) (e.symm i)) (e.symm j)
  have hQM_mat : Qmat * M = 0 := by
    ext t j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    change ∑ x : Fin (n * n), bitToZMod (quiet.getD t.val 0) x.val * M x j = 0
    have hswap : ∀ x : Fin (n * n), M x j = bitToZMod (rowMask n j.val) x.val := fun x => by
      have : M x j = M j x := congrFun (congrFun hM_symm j) x
      rw [this, hM_eq]
    simp_rw [hswap]
    rw [dot_bitToZMod]
    have hlt_q : t.val < quiet.length := by omega
    have hmem : quiet.getD t.val 0 ∈ quiet := by
      have : quiet.getD t.val 0 = quiet[t.val] := by simp [List.getD_eq_getElem?_getD, hlt_q]
      rw [this]; exact List.getElem_mem hlt_q
    have h1 := List.all_eq_true.1 hQM (quiet.getD t.val 0) hmem
    have h2 := List.all_eq_true.1 h1 j.val (List.mem_range.2 j.isLt)
    simp only [Bool.not_eq_true'] at h2
    rw [h2]
    rfl
  have hQC_mat : Qmat * Cmat = 1 := by
    ext t u
    rw [Matrix.mul_apply, Matrix.one_apply]
    change ∑ j : Fin (n * n), bitToZMod (quiet.getD t.val 0) j.val *
      (if freeIdx.getD u.val 0 = j.val then (1 : ZMod 2) else 0) = if t = u then 1 else 0
    let fu : Fin (n * n) := ⟨freeIdx.getD u.val 0, hfree u⟩
    rw [Finset.sum_eq_single fu]
    · simp only [fu, ↓reduceIte, mul_one]
      have h1 := List.all_eq_true.1 hQC t.val (List.mem_range.2 (by omega))
      have h2 := List.all_eq_true.1 h1 u.val (List.mem_range.2 (by omega))
      simp only [beq_iff_eq] at h2
      rw [show bitToZMod (quiet.getD t.val 0) (freeIdx.getD u.val 0) =
          boolToZMod (decide (t.val = u.val)) from congrArg boolToZMod h2]
      by_cases htu : t = u
      · subst htu; simp [boolToZMod]
      · have : t.val ≠ u.val := fun h => htu (Fin.ext h)
        simp [htu, this, boolToZMod]
    · intro j _ hj
      have : freeIdx.getD u.val 0 ≠ j.val := fun h => hj (Fin.ext h.symm)
      rw [if_neg this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ fu) h
  have hMRCQ_mat : M * Rmat + Cmat * Qmat = 1 := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
    change (∑ x : Fin (n * n), M i x * bitToZMod (rightInv.getD j.val 0) x.val) +
      (∑ t : Fin k, (if freeIdx.getD t.val 0 = i.val then (1 : ZMod 2) else 0) *
        bitToZMod (quiet.getD t.val 0) j.val) = if i = j then 1 else 0
    simp_rw [hM_eq]
    rw [dot_bitToZMod]
    have hcq : (∑ t : Fin k, (if freeIdx.getD t.val 0 = i.val then (1 : ZMod 2) else 0) *
        bitToZMod (quiet.getD t.val 0) j.val) = boolToZMod (cqEntry freeIdx quiet i.val j.val) := by
      rw [boolToZMod_cqEntry]
      let eqk : Fin k ≃ Fin quiet.length := finCongr hlenQ.symm
      rw [← Equiv.sum_comp eqk]
      rfl
    rw [hcq, ← boolToZMod_xor]
    have h1 := List.all_eq_true.1 hMRCQ i.val (List.mem_range.2 i.isLt)
    have h2 := List.all_eq_true.1 h1 j.val (List.mem_range.2 j.isLt)
    simp only [beq_iff_eq] at h2
    rw [h2]
    by_cases hij : i = j
    · subst hij; simp [boolToZMod]
    · have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, this, boolToZMod]
  -- 1. Each pattern in `quiet` is quiet
  have hquiet : ∀ t : Fin k, IsQuiet (gridGraph n n) (maskToFinset n (quiet.getD t.val 0)) := by
    intro t
    rw [isQuiet_iff_mulVec_eq_zero]
    ext p
    have hq := congrFun (congrFun hQM_mat t) (e p)
    simp only [Matrix.mul_apply, Matrix.zero_apply] at hq
    simp only [mulVec, dotProduct, Pi.zero_apply, ← Equiv.sum_comp e.symm,
      indicator_maskToFinset hn]
    have heq : (∑ j : Fin (n * n),
        closedAdj (gridGraph n n) p (e.symm j) * bitToZMod (quiet.getD t.val 0) (e (e.symm j)).val) =
        ∑ j : Fin (n * n), Qmat t j * M j (e p) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Equiv.apply_symm_apply]
      have hsym_pj : M j (e p) = closedAdj (gridGraph n n) p (e.symm j) := by
        have h1 : M j (e p) = M (e p) j := congrFun (congrFun hM_symm (e p)) j
        rw [h1]
        change closedAdj (gridGraph n n) (e.symm (e p)) (e.symm j) =
          closedAdj (gridGraph n n) p (e.symm j)
        rw [Equiv.symm_apply_apply]
      rw [hsym_pj, mul_comm]
    rw [heq, hq]
  -- 2. Exact solvability iff orthogonal to `quiet`
  have hiff : ∀ b : Fin n × Fin n → ZMod 2,
      CanSwitchOff (gridGraph n n) b ↔
        ∀ t : Fin k, Even ((maskToFinset n (quiet.getD t.val 0)).filter fun p => b p = 1).card := by
    intro b
    let b' : Fin (n * n) → ZMod 2 := b ∘ e.symm
    have htrans : CanSwitchOff (gridGraph n n) b ↔ ∃ x : Fin (n * n) → ZMod 2, M *ᵥ x = b' := by
      rw [canSwitchOff_iff_exists_mulVec]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x ∘ e.symm, ?_⟩
        ext i
        have := congrFun hx (e.symm i)
        simpa [M, b', mulVec, dotProduct, ← Equiv.sum_comp e.symm] using this
      · rintro ⟨x, hx⟩
        refine ⟨x ∘ e, ?_⟩
        ext p
        have := congrFun hx (e p)
        simpa [M, b', mulVec, dotProduct, ← Equiv.sum_comp e.symm, Equiv.symm_apply_apply] using this
    have hdot_eq : ∀ t : Fin k,
        dotProduct (indicator (maskToFinset n (quiet.getD t.val 0))) b = (Qmat *ᵥ b') t := by
      intro t
      unfold dotProduct mulVec
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [indicator_maskToFinset hn, Equiv.apply_symm_apply]
      rfl
    have horth : (∀ t : Fin k, Even ((maskToFinset n (quiet.getD t.val 0)).filter fun p => b p = 1).card) ↔
        Qmat *ᵥ b' = 0 := by
      constructor
      · intro h
        ext t
        change (Qmat *ᵥ b') t = 0
        rw [← hdot_eq t, ← even_meet_iff_dotProduct_zero]
        exact h t
      · intro h t
        rw [even_meet_iff_dotProduct_zero, hdot_eq t]
        exact congrFun h t
    rw [htrans, horth]
    constructor
    · rintro ⟨x, hx⟩
      rw [← hx, mulVec_mulVec, hQM_mat, zero_mulVec]
    · intro hb'
      refine ⟨Rmat *ᵥ b', ?_⟩
      rw [mulVec_mulVec]
      have hMR : M * Rmat = 1 + Cmat * Qmat := by
        have := congrArg (· + Cmat * Qmat) hMRCQ_mat
        have hzero : Cmat * Qmat + Cmat * Qmat = 0 := by
          ext i j; exact zmod2_add_self _
        rw [add_assoc, hzero, add_zero] at this
        exact this
      rw [hMR, add_mulVec, one_mulVec, ← mulVec_mulVec, hb', mulVec_zero, add_zero]
  -- 3. Exact cardinality = 2 ^ (n * n - k)
  let L : (Fin (n * n) → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) := Matrix.mulVecLin Qmat
  have hL_surj : Function.Surjective L := fun y =>
    ⟨Cmat *ᵥ y, by
      change Qmat *ᵥ (Cmat *ᵥ y) = y
      rw [mulVec_mulVec, hQC_mat, one_mulVec]⟩
  have hcard_ker : Fintype.card (LinearMap.ker L) = 2 ^ (n * n - k) := by
    have hfr := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.2 hL_surj, finrank_top,
      Module.finrank_fin_fun (ZMod 2), Module.finrank_fin_fun (ZMod 2)] at hfr
    have hkr : Module.finrank (ZMod 2) (LinearMap.ker L) = n * n - k := by omega
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L), hkr, ZMod.card]
  have hcard_eq : Fintype.card { b : Fin n × Fin n → ZMod 2 // CanSwitchOff (gridGraph n n) b } =
      Fintype.card (LinearMap.ker L) := by
    refine Fintype.card_congr ?_
    have hdot_gen : ∀ (b : Fin n × Fin n → ZMod 2) (t : Fin k),
        dotProduct (indicator (maskToFinset n (quiet.getD t.val 0))) b = (Qmat *ᵥ (b ∘ e.symm)) t := by
      intro b t
      unfold dotProduct mulVec
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [indicator_maskToFinset hn, Equiv.apply_symm_apply]
      rfl
    refine
      { toFun := fun ⟨b, hb⟩ => ⟨b ∘ e.symm, by
          change Qmat *ᵥ (b ∘ e.symm) = 0
          ext t
          change (Qmat *ᵥ (b ∘ e.symm)) t = 0
          rw [← hdot_gen b t, ← even_meet_iff_dotProduct_zero]
          exact (hiff b).1 hb t⟩
        invFun := fun ⟨b', hb'⟩ => ⟨b' ∘ e, (hiff (b' ∘ e)).2 fun t => by
          rw [even_meet_iff_dotProduct_zero, hdot_gen (b' ∘ e) t]
          have hcomp : (b' ∘ e) ∘ e.symm = b' := by ext j; simp
          rw [hcomp]
          exact congrFun hb' t⟩
        left_inv := fun ⟨b, _⟩ => by ext p; simp
        right_inv := fun ⟨b', _⟩ => by ext i; simp }
  exact ⟨hquiet, hiff, hcard_eq.trans hcard_ker⟩

end BitmaskCert

/-! ## Concrete `3 × 3`, `4 × 4`, and `5 × 5` certificates (generated and kernel-checked) -/

def freeIdx3 : List ℕ := []
def quiet3 : List ℕ := []
def rightInv3 : List ℕ := [229, 464, 397, 308, 186, 89, 355, 23, 334]

private theorem cert3 :
    (∀ t : Fin 0, IsQuiet (gridGraph 3 3) (maskToFinset 3 (quiet3.getD t.val 0))) ∧
    (∀ b : Fin 3 × Fin 3 → ZMod 2,
      CanSwitchOff (gridGraph 3 3) b ↔
        ∀ t : Fin 0, Even ((maskToFinset 3 (quiet3.getD t.val 0)).filter fun p => b p = 1).card) ∧
    Fintype.card { b : Fin 3 × Fin 3 → ZMod 2 // CanSwitchOff (gridGraph 3 3) b } =
      2 ^ (3 * 3 - 0) :=
  grid_cert_spec (by norm_num) freeIdx3 quiet3 rightInv3 rfl rfl
    (fun t => Fin.elim0 t) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every `3 × 3` Lights Out position can be switched off. -/
theorem solvable_3x3_all (b : Fin 3 × Fin 3 → ZMod 2) : CanSwitchOff (gridGraph 3 3) b :=
  (cert3.2.1 b).2 fun t => Fin.elim0 t

/-- All `512 = 2 ^ 9` positions on the `3 × 3` grid can be switched off. -/
theorem card_solvable_3x3 :
    Fintype.card { b : Fin 3 × Fin 3 → ZMod 2 // CanSwitchOff (gridGraph 3 3) b } = 512 := by
  simpa using cert3.2.2

/-- The unique all-ones solution on `3 × 3`: press the four corners and the center (`mask 341`). -/
theorem unique_all_ones_3x3 (P : Finset (Fin 3 × Fin 3)) :
    applyPresses (gridGraph 3 3) (allOnes _) P = 0 ↔ P = maskToFinset 3 341 := by
  constructor
  · intro hP
    have hsol : applyPresses (gridGraph 3 3) (allOnes _) (maskToFinset 3 341) = 0 := by
      ext ⟨r, c⟩
      fin_cases r <;> fin_cases c <;> decide +kernel
    have hbij : Function.Surjective (Matrix.mulVecLin (closedAdj (gridGraph 3 3))) := by
      intro b
      exact (canSwitchOff_iff_exists_mulVec _ _).1 (solvable_3x3_all b)
    have hinj : Function.Injective (Matrix.mulVecLin (closedAdj (gridGraph 3 3))) :=
      LinearMap.injective_iff_surjective.2 hbij
    apply indicator_injective
    apply hinj
    have h1 : closedAdj (gridGraph 3 3) *ᵥ indicator P = allOnes _ := by
      ext v
      have hv := congrFun hP v
      simp only [applyPresses, Pi.zero_apply, ← closedAdj_mulVec_indicator] at hv
      have := congrArg (· + allOnes _ v) hv
      rw [zero_add, add_comm (allOnes _ v), add_assoc, zmod2_add_self, add_zero] at this
      exact this
    have h2 : closedAdj (gridGraph 3 3) *ᵥ indicator (maskToFinset 3 341) = allOnes _ := by
      ext v
      have hv := congrFun hsol v
      simp only [applyPresses, Pi.zero_apply, ← closedAdj_mulVec_indicator] at hv
      have := congrArg (· + allOnes _ v) hv
      rw [zero_add, add_comm (allOnes _ v), add_assoc, zmod2_add_self, add_zero] at this
      exact this
    change closedAdj (gridGraph 3 3) *ᵥ indicator P =
      closedAdj (gridGraph 3 3) *ᵥ indicator (maskToFinset 3 341)
    rw [h1, h2]
  · rintro rfl
    ext ⟨r, c⟩
    fin_cases r <;> fin_cases c <;> decide +kernel

def freeIdx4 : List ℕ := [12, 13, 14, 15]
def quiet4 : List ℕ := [4958, 10123, 19997, 36007]
def rightInv4 : List ℕ :=
  [3667, 2951, 3358, 1964, 1493, 2248, 305, 2746, 862, 1931, 3613, 3239, 0, 0, 0, 0]

/-- The four basis quiet patterns on the `4 × 4` Lights Out grid. -/
def quiet4Patterns (t : Fin 4) : Finset (Fin 4 × Fin 4) :=
  maskToFinset 4 (quiet4.getD t.val 0)

private theorem cert4 :
    (∀ t : Fin 4, IsQuiet (gridGraph 4 4) (quiet4Patterns t)) ∧
    (∀ b : Fin 4 × Fin 4 → ZMod 2,
      CanSwitchOff (gridGraph 4 4) b ↔
        ∀ t : Fin 4, Even ((quiet4Patterns t).filter fun p => b p = 1).card) ∧
    Fintype.card { b : Fin 4 × Fin 4 → ZMod 2 // CanSwitchOff (gridGraph 4 4) b } =
      2 ^ (4 * 4 - 4) :=
  grid_cert_spec (by norm_num) freeIdx4 quiet4 rightInv4 rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem quiet4_isQuiet (t : Fin 4) : IsQuiet (gridGraph 4 4) (quiet4Patterns t) :=
  cert4.1 t

/-- A `4 × 4` position can be switched off iff it meets all 4 basis quiet patterns evenly. -/
theorem solvable_4x4_iff (b : Fin 4 × Fin 4 → ZMod 2) :
    CanSwitchOff (gridGraph 4 4) b ↔
      ∀ t : Fin 4, Even ((quiet4Patterns t).filter fun p => b p = 1).card :=
  cert4.2.1 b

/-- Exactly `4096 = 2 ^ 12` of the `65536 = 2 ^ 16` positions on `4 × 4` can be switched off. -/
theorem card_solvable_4x4 :
    Fintype.card { b : Fin 4 × Fin 4 → ZMod 2 // CanSwitchOff (gridGraph 4 4) b } = 4096 := by
  simpa using cert4.2.2

/-- Explicit all-ones solution on `4 × 4` (mask `3999`). -/
theorem all_ones_4x4_sol :
    applyPresses (gridGraph 4 4) (allOnes _) (maskToFinset 4 3999) = 0 := by
  ext ⟨r, c⟩
  fin_cases r <;> fin_cases c <;> decide +kernel

/-- The single lit square `(0, 1)` on `4 × 4` cannot be switched off. -/
theorem unsolvable_single_4x4 :
    ¬ CanSwitchOff (gridGraph 4 4) (Pi.single (0, 1) 1) := by
  intro h
  have h0 := (solvable_4x4_iff _).1 h 0
  revert h0
  decide +kernel

def freeIdx5 : List ℕ := [23, 24]
def quiet5 : List ℕ := [15396526, 22708917]
def rightInv5 : List ℕ :=
  [549518, 290907, 3125693, 7405639, 3822646, 791252, 2335594, 5947813, 6612420, 4936801,
   2609936, 7405568, 3290678, 291143, 1435539, 5948868, 4673100, 1939156, 4678950, 5931701,
   3856536, 7347548, 2984840, 0, 0]

/-- The two basis quiet patterns on the `5 × 5` Lights Out grid. -/
def quiet5Patterns (t : Fin 2) : Finset (Fin 5 × Fin 5) :=
  maskToFinset 5 (quiet5.getD t.val 0)

private theorem cert5 :
    (∀ t : Fin 2, IsQuiet (gridGraph 5 5) (quiet5Patterns t)) ∧
    (∀ b : Fin 5 × Fin 5 → ZMod 2,
      CanSwitchOff (gridGraph 5 5) b ↔
        ∀ t : Fin 2, Even ((quiet5Patterns t).filter fun p => b p = 1).card) ∧
    Fintype.card { b : Fin 5 × Fin 5 → ZMod 2 // CanSwitchOff (gridGraph 5 5) b } =
      2 ^ (5 * 5 - 2) :=
  grid_cert_spec (by norm_num) freeIdx5 quiet5 rightInv5 rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem quiet5_isQuiet (t : Fin 2) : IsQuiet (gridGraph 5 5) (quiet5Patterns t) :=
  cert5.1 t

/-- A `5 × 5` position can be switched off iff it meets both basis quiet patterns evenly. -/
theorem solvable_5x5_iff (b : Fin 5 × Fin 5 → ZMod 2) :
    CanSwitchOff (gridGraph 5 5) b ↔
      ∀ t : Fin 2, Even ((quiet5Patterns t).filter fun p => b p = 1).card :=
  cert5.2.1 b

/-- Exactly `8388608 = 2 ^ 23` of the `33554432 = 2 ^ 25` positions on `5 × 5` can be switched off. -/
theorem card_solvable_5x5 :
    Fintype.card { b : Fin 5 × Fin 5 → ZMod 2 // CanSwitchOff (gridGraph 5 5) b } = 8388608 := by
  simpa using cert5.2.2

/-- Explicit all-ones solution on `5 × 5` (mask `4059606`). -/
theorem all_ones_5x5_sol :
    applyPresses (gridGraph 5 5) (allOnes _) (maskToFinset 5 4059606) = 0 := by
  ext ⟨r, c⟩
  fin_cases r <;> fin_cases c <;> decide +kernel

/-- The single lit square `(0, 1)` on `5 × 5` cannot be switched off. -/
theorem unsolvable_single_5x5 :
    ¬ CanSwitchOff (gridGraph 5 5) (Pi.single (0, 1) 1) := by
  intro h
  have h0 := (solvable_5x5_iff _).1 h 0
  revert h0
  decide +kernel

end LeanBoard.LightsOut
