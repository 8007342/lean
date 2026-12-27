import LeanBoard.Gomory.Tiling

/-!
# Domino Base Tilings: 65 Canonical Irreducible Boards (`2 ≤ m ≤ n ≤ 7`, `|S| ≤ 3`)

* Fast `Nat`-bitmask checker `checkDominoTiling` and soundness proof `dominoTileable_of_check`.
* All 65 canonical irreducible balanced boards with `2 ≤ m ≤ n ≤ 7` and `|S| ≤ 3`, checked by
  Lean's kernel (`bases_checked`).
* Complete dispatch `base_irreducible` reducing every irreducible balanced board to one of the
  65 bases via row/column reflections and swap.
-/

namespace LeanBoard.Gomory

/-! ## Fast `Nat`-bitmask checker -/

def dominoOf (d : ℕ × ℕ × Bool) : Finset Square :=
  if d.2.2 then {(d.1, d.2.1), (d.1, d.2.1 + 1)} else {(d.1, d.2.1), (d.1 + 1, d.2.1)}

lemma isDomino_dominoOf (d : ℕ × ℕ × Bool) : IsDomino (dominoOf d) := by
  unfold dominoOf
  split_ifs
  · exact ⟨d.1, d.2.1, Or.inl rfl⟩
  · exact ⟨d.1, d.2.1, Or.inr rfl⟩

def idx (n r c : ℕ) : ℕ := r * n + c

lemma idx_inj {n r₁ c₁ r₂ c₂ : ℕ} (h₁ : c₁ < n) (h₂ : c₂ < n)
    (he : idx n r₁ c₁ = idx n r₂ c₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  unfold idx at he
  have h1 : (r₁ * n + c₁) / n = r₁ := by
    rw [mul_comm r₁ n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h₁, add_zero]
  have h2 : (r₂ * n + c₂) / n = r₂ := by
    rw [mul_comm r₂ n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h₂, add_zero]
  have hr : r₁ = r₂ := by rw [← h1, he, h2]
  exact ⟨hr, by subst hr; omega⟩

def addCell (m n mask r c : ℕ) : Option ℕ :=
  if r < m && c < n then
    let i := idx n r c
    if mask.testBit i then none else some (mask ||| (1 <<< i))
  else none

def addHoles (m n : ℕ) : List Square → ℕ → Option ℕ
  | [], mask => some mask
  | (r, c) :: hs, mask =>
    match addCell m n mask r c with
    | some mask' => addHoles m n hs mask'
    | none => none

def addDomino (m n mask : ℕ) (d : ℕ × ℕ × Bool) : Option ℕ :=
  match addCell m n mask d.1 d.2.1 with
  | none => none
  | some m1 =>
    if d.2.2 then addCell m n m1 d.1 (d.2.1 + 1)
    else addCell m n m1 (d.1 + 1) d.2.1

def addDominoes (m n : ℕ) : List (ℕ × ℕ × Bool) → ℕ → Option ℕ
  | [], mask => some mask
  | d :: ds, mask =>
    match addDomino m n mask d with
    | none => none
    | some mask' => addDominoes m n ds mask'

def checkDominoTiling (m n : ℕ) (holes : List Square) (doms : List (ℕ × ℕ × Bool)) : Bool :=
  match addHoles m n holes 0 with
  | none => false
  | some hmask =>
    match addDominoes m n doms hmask with
    | none => false
    | some fmask => fmask == (1 <<< (m * n)) - 1

private lemma testBit_one_shiftLeft (i j : ℕ) : (1 <<< i).testBit j = decide (j = i) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hj : j = i
  · subst hj; simp
  · by_cases hge : i ≤ j
    · have hsub : j - i ≠ 0 := by omega
      have htb : (1 : ℕ).testBit (j - i) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : 1 / 2 ^ (j - i) = 0 := Nat.div_eq_of_lt (by
          have : 2 ^ 1 ≤ 2 ^ (j - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega)
        simp [this]
      simp [hge, hj, htb]
    · simp [hge, hj]

private lemma addCell_spec {m n mask r c mask' : ℕ} (h : addCell m n mask r c = some mask') :
    r < m ∧ c < n ∧ mask.testBit (idx n r c) = false ∧
      mask' = mask ||| (1 <<< idx n r c) := by
  unfold addCell at h
  by_cases hb : r < m ∧ c < n
  · have hbt : (decide (r < m) && decide (c < n)) = true := by simp [hb]
    simp only [hbt, ↓reduceIte] at h
    by_cases ht : mask.testBit (idx n r c) = true
    · simp [ht] at h
    · simp only [Bool.not_eq_true] at ht
      simp only [ht, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact ⟨hb.1, hb.2, ht, h.symm⟩
  · have hbf : (decide (r < m) && decide (c < n)) = false := by
      rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; tauto
    simp [hbf] at h

private lemma addCell_cov {m n mask r c mask' : ℕ} {cov : Finset Square}
    (hcov : ∀ p, p ∈ board m n → (mask.testBit (idx n p.1 p.2) = true ↔ p ∈ cov))
    (h : addCell m n mask r c = some mask') :
    (r, c) ∈ board m n ∧ (r, c) ∉ cov ∧
      ∀ p, p ∈ board m n → (mask'.testBit (idx n p.1 p.2) = true ↔ p ∈ insert (r, c) cov) := by
  obtain ⟨hr, hc, htb, rfl⟩ := addCell_spec h
  have hmem : (r, c) ∈ board m n := mem_board.2 ⟨hr, hc⟩
  refine ⟨hmem, fun hin => ?_, fun ⟨x, y⟩ hp => ?_⟩
  · have := (hcov (r, c) hmem).2 hin; simp [htb] at this
  · simp only [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq,
      Finset.mem_insert, Prod.mk.injEq]
    have hxy := mem_board.1 hp
    rw [hcov (x, y) hp]
    constructor
    · rintro (h1 | h2)
      · exact Or.inr h1
      · exact Or.inl (idx_inj hxy.2 hc h2)
    · rintro (⟨rfl, rfl⟩ | h1)
      · exact Or.inr rfl
      · exact Or.inl h1

private lemma addHoles_spec {m n : ℕ} :
    ∀ (hs : List Square) (mask mask' : ℕ) (cov : Finset Square),
      (∀ p, p ∈ board m n → (mask.testBit (idx n p.1 p.2) = true ↔ p ∈ cov)) →
      addHoles m n hs mask = some mask' →
      ∀ p, p ∈ board m n → (mask'.testBit (idx n p.1 p.2) = true ↔ p ∈ cov ∪ hs.toFinset)
  | [], mask, mask', cov, hcov, h => by
      simp only [addHoles, Option.some.injEq] at h
      subst h
      simpa using hcov
  | (r, c) :: hs, mask, mask', cov, hcov, h => by
      unfold addHoles at h
      cases hc : addCell m n mask r c with
      | none => simp [hc] at h
      | some m1 =>
        simp only [hc] at h
        obtain ⟨_, _, hcov1⟩ := addCell_cov hcov hc
        have ih := addHoles_spec hs m1 mask' (insert (r, c) cov) hcov1 h
        intro p hp
        rw [ih p hp]
        simp [List.toFinset_cons, Finset.union_insert, Finset.insert_union]

private lemma addDomino_cov {m n mask mask' : ℕ} {d : ℕ × ℕ × Bool} {cov : Finset Square}
    (hcov : ∀ p, p ∈ board m n → (mask.testBit (idx n p.1 p.2) = true ↔ p ∈ cov))
    (h : addDomino m n mask d = some mask') :
    dominoOf d ⊆ board m n ∧ Disjoint (dominoOf d) cov ∧
      ∀ p, p ∈ board m n → (mask'.testBit (idx n p.1 p.2) = true ↔ p ∈ dominoOf d ∪ cov) := by
  unfold addDomino at h
  cases h1 : addCell m n mask d.1 d.2.1 with
  | none => simp [h1] at h
  | some m1 =>
    simp only [h1] at h
    obtain ⟨hm1, hn1, hcov1⟩ := addCell_cov hcov h1
    cases hb : d.2.2
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hm2, hn2, hcov2⟩ := addCell_cov hcov1 h
      have hD : dominoOf d = {(d.1, d.2.1), (d.1 + 1, d.2.1)} := by simp [dominoOf, hb]
      rw [hD]
      refine ⟨Finset.insert_subset hm1 (Finset.singleton_subset_iff.2 hm2), ?_, fun p hp => ?_⟩
      · rw [Finset.disjoint_left]
        intro p hp hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact hn1 hc
        · exact hn2 (Finset.mem_insert_of_mem hc)
      · rw [hcov2 p hp]; simp [Finset.union_comm, Finset.insert_comm]
    · simp only [hb, ↓reduceIte] at h
      obtain ⟨hm2, hn2, hcov2⟩ := addCell_cov hcov1 h
      have hD : dominoOf d = {(d.1, d.2.1), (d.1, d.2.1 + 1)} := by simp [dominoOf, hb]
      rw [hD]
      refine ⟨Finset.insert_subset hm1 (Finset.singleton_subset_iff.2 hm2), ?_, fun p hp => ?_⟩
      · rw [Finset.disjoint_left]
        intro p hp hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact hn1 hc
        · exact hn2 (Finset.mem_insert_of_mem hc)
      · rw [hcov2 p hp]; simp [Finset.union_comm, Finset.insert_comm]

private lemma addDominoes_spec {m n : ℕ} :
    ∀ (ds : List (ℕ × ℕ × Bool)) (mask mask' : ℕ) (cov : Finset Square),
      (∀ p, p ∈ board m n → (mask.testBit (idx n p.1 p.2) = true ↔ p ∈ cov)) →
      addDominoes m n ds mask = some mask' →
      ∃ T : Finset (Finset Square),
        (∀ D ∈ T, IsDomino D) ∧
        (∀ D ∈ T, D ⊆ board m n) ∧
        (T : Set (Finset Square)).PairwiseDisjoint id ∧
        Disjoint (T.biUnion id) cov ∧
        (∀ p, p ∈ board m n → (mask'.testBit (idx n p.1 p.2) = true ↔ p ∈ T.biUnion id ∪ cov))
  | [], mask, mask', cov, hcov, h => by
      simp only [addDominoes, Option.some.injEq] at h
      subst h
      exact ⟨∅, by simp, by simp, by simp, by simp, by simpa using hcov⟩
  | d :: ds, mask, mask', cov, hcov, h => by
      unfold addDominoes at h
      cases h1 : addDomino m n mask d with
      | none => simp [h1] at h
      | some m1 =>
        simp only [h1] at h
        obtain ⟨hsubD, hdisjD, hcov1⟩ := addDomino_cov hcov h1
        obtain ⟨T, hdomT, hsubT, hpairT, hdisjT, hcovF⟩ :=
          addDominoes_spec ds m1 mask' (dominoOf d ∪ cov) hcov1 h
        have hD_not_T : dominoOf d ∉ T := by
          intro hmem
          have hne : (dominoOf d).Nonempty := Finset.card_pos.1 (by rw [isDomino_card (isDomino_dominoOf d)]; omega)
          exact Finset.disjoint_left.1 hdisjT
            (Finset.mem_biUnion.2 ⟨dominoOf d, hmem, hne.choose_spec⟩)
            (Finset.mem_union_left _ hne.choose_spec)
        have hDT_disj : ∀ E ∈ T, Disjoint (dominoOf d) E := fun E hE => by
          rw [Finset.disjoint_left]
          intro p hpD hpE
          exact Finset.disjoint_left.1 hdisjT
            (Finset.mem_biUnion.2 ⟨E, hE, hpE⟩) (Finset.mem_union_left _ hpD)
        refine ⟨insert (dominoOf d) T, ?_, ?_, ?_, ?_, fun p hp => ?_⟩
        · intro E hE
          rcases Finset.mem_insert.1 hE with rfl | hET
          · exact isDomino_dominoOf d
          · exact hdomT E hET
        · intro E hE
          rcases Finset.mem_insert.1 hE with rfl | hET
          · exact hsubD
          · exact hsubT E hET
        · rw [Finset.coe_insert]
          refine Set.pairwiseDisjoint_insert.2 ⟨hpairT, fun E hE _ => hDT_disj E hE⟩
        · rw [Finset.biUnion_insert, id_eq, Finset.disjoint_union_left]
          exact ⟨hdisjD, hdisjT.mono_right Finset.subset_union_right⟩
        · rw [hcovF p hp, Finset.biUnion_insert, id_eq]
          simp [Finset.union_comm, Finset.union_left_comm]

theorem dominoTileable_of_check {m n : ℕ} {holes : List Square} {doms : List (ℕ × ℕ × Bool)}
    (h : checkDominoTiling m n holes doms = true) :
    DominoTileable (board m n \ holes.toFinset) := by
  unfold checkDominoTiling at h
  cases hh : addHoles m n holes 0 with
  | none => simp [hh] at h
  | some hmask =>
    simp only [hh] at h
    cases hd : addDominoes m n doms hmask with
    | none => simp [hd] at h
    | some fmask =>
      simp only [hd, beq_iff_eq] at h
      have hcov0 : ∀ p, p ∈ board m n → ((0 : ℕ).testBit (idx n p.1 p.2) = true ↔ p ∈ (∅ : Finset Square)) := by
        intro p _; simp
      have hcovH := addHoles_spec holes 0 hmask ∅ hcov0 hh
      simp only [Finset.empty_union] at hcovH
      obtain ⟨T, hdomT, hsubT, hpairT, hdisjT, hcovF⟩ := addDominoes_spec doms hmask fmask holes.toFinset hcovH hd
      refine ⟨T, hdomT, hpairT, ?_⟩
      ext p
      simp only [Finset.mem_sdiff]
      constructor
      · intro hp
        have hmemB : p ∈ board m n := by
          rcases Finset.mem_biUnion.1 hp with ⟨D, hDT, hpD⟩
          exact hsubT D hDT hpD
        exact ⟨hmemB, fun hpH => Finset.disjoint_left.1 hdisjT hp hpH⟩
      · rintro ⟨hpB, hpH⟩
        have hidx : idx n p.1 p.2 < m * n := by
          rcases mem_board.1 hpB with ⟨hr, hc⟩
          unfold idx; nlinarith
        have hbit : fmask.testBit (idx n p.1 p.2) = true := by
          rw [h, show (1 <<< (m * n)) = 2 ^ (m * n) by simp [Nat.shiftLeft_eq],
            Nat.testBit_two_pow_sub_one, decide_eq_true hidx]
        have := (hcovF p hpB).1 hbit
        rcases Finset.mem_union.1 this with h1 | h2
        · exact h1
        · exact absurd h2 hpH

/-! ## All 65 canonical irreducible base tilings (`2 ≤ m ≤ n ≤ 7`, `|S| ≤ 3`) -/

def baseTilings : List (ℕ × ℕ × List Square × List (ℕ × ℕ × Bool)) :=
  [(2, 2, [], [(0, 0, true), (1, 0, true)]),
   (2, 2, [(0, 0), (0, 1)], [(1, 0, true)]),
   (2, 3, [], [(0, 0, true), (0, 2, false), (1, 0, true)]),
   (2, 3, [(0, 0), (0, 1)], [(0, 2, false), (1, 0, true)]),
   (2, 3, [(0, 0), (1, 0)], [(0, 1, true), (1, 1, true)]),
   (2, 3, [(0, 0), (1, 2)], [(0, 1, true), (1, 0, true)]),
   (2, 3, [(0, 1), (1, 1)], [(0, 0, false), (0, 2, false)]),
   (2, 4, [(0, 0), (1, 2)], [(0, 1, true), (0, 3, false), (1, 0, true)]),
   (2, 4, [(0, 1), (0, 2)], [(0, 0, false), (0, 3, false), (1, 1, true)]),
   (2, 5, [(0, 1), (1, 3)], [(0, 0, false), (0, 2, true), (0, 4, false), (1, 1, true)]),
   (3, 3, [(0, 0)], [(0, 1, true), (1, 0, true), (1, 2, false), (2, 0, true)]),
   (3, 3, [(0, 0), (0, 1), (0, 2)], [(1, 0, true), (1, 2, false), (2, 0, true)]),
   (3, 3, [(0, 0), (0, 1), (1, 1)], [(0, 2, false), (1, 0, false), (2, 1, true)]),
   (3, 3, [(0, 0), (0, 1), (2, 0)], [(0, 2, false), (1, 0, true), (2, 1, true)]),
   (3, 3, [(0, 0), (0, 1), (2, 2)], [(0, 2, false), (1, 0, true), (2, 0, true)]),
   (3, 3, [(0, 0), (0, 2), (2, 1)], [(0, 1, false), (1, 0, false), (1, 2, false)]),
   (3, 3, [(0, 0), (1, 1), (1, 2)], [(0, 1, true), (1, 0, false), (2, 1, true)]),
   (3, 3, [(1, 1)], [(0, 0, true), (0, 2, false), (1, 0, false), (2, 1, true)]),
   (3, 4, [(0, 0), (1, 2)], [(0, 1, true), (0, 3, false), (1, 0, true), (2, 0, true), (2, 2, true)]),
   (3, 4, [(0, 1), (0, 2)], [(0, 0, false), (0, 3, false), (1, 1, true), (2, 0, true), (2, 2, true)]),
   (3, 4, [(0, 1), (1, 3)], [(0, 0, false), (0, 2, true), (1, 1, true), (2, 0, true), (2, 2, true)]),
   (3, 4, [(0, 1), (2, 2)], [(0, 0, false), (0, 2, true), (1, 1, true), (1, 3, false), (2, 0, true)]),
   (3, 4, [(1, 1), (1, 2)], [(0, 0, true), (0, 2, true), (1, 0, false), (1, 3, false), (2, 1, true)]),
   (3, 5, [(0, 0), (0, 1), (1, 3)], [(0, 2, true), (0, 4, false), (1, 0, true), (1, 2, false), (2, 0, true), (2, 3, true)]),
   (3, 5, [(0, 0), (0, 2), (0, 3)], [(0, 1, false), (0, 4, false), (1, 0, false), (1, 2, true), (2, 1, true), (2, 3, true)]),
   (3, 5, [(0, 0), (0, 2), (1, 4)], [(0, 1, false), (0, 3, true), (1, 0, false), (1, 2, true), (2, 1, true), (2, 3, true)]),
   (3, 5, [(0, 0), (0, 2), (2, 3)], [(0, 1, false), (0, 3, true), (1, 0, false), (1, 2, true), (1, 4, false), (2, 1, true)]),
   (3, 5, [(0, 0), (0, 3), (1, 1)], [(0, 1, true), (0, 4, false), (1, 0, false), (1, 2, true), (2, 1, true), (2, 3, true)]),
   (3, 5, [(0, 0), (0, 3), (2, 2)], [(0, 1, true), (0, 4, false), (1, 0, true), (1, 2, true), (2, 0, true), (2, 3, true)]),
   (3, 5, [(0, 0), (0, 4), (1, 2)], [(0, 1, true), (0, 3, false), (1, 0, true), (1, 4, false), (2, 0, true), (2, 2, true)]),
   (3, 5, [(0, 0), (1, 1), (2, 3)], [(0, 1, true), (0, 3, true), (1, 0, false), (1, 2, true), (1, 4, false), (2, 1, true)]),
   (3, 5, [(0, 0), (1, 2), (1, 3)], [(0, 1, true), (0, 3, true), (1, 0, true), (1, 4, false), (2, 0, true), (2, 2, true)]),
   (3, 5, [(0, 0), (1, 2), (2, 4)], [(0, 1, true), (0, 3, true), (1, 0, true), (1, 3, true), (2, 0, true), (2, 2, true)]),
   (3, 5, [(0, 0), (1, 3), (2, 1)], [(0, 1, true), (0, 3, true), (1, 0, false), (1, 1, true), (1, 4, false), (2, 2, true)]),
   (3, 5, [(0, 0), (1, 4), (2, 2)], [(0, 1, true), (0, 3, true), (1, 0, true), (1, 2, true), (2, 0, true), (2, 3, true)]),
   (3, 5, [(0, 0), (2, 2), (2, 3)], [(0, 1, true), (0, 3, true), (1, 0, true), (1, 2, true), (1, 4, false), (2, 0, true)]),
   (3, 5, [(0, 1), (0, 2), (1, 3)], [(0, 0, false), (0, 3, true), (1, 1, true), (1, 4, false), (2, 0, true), (2, 2, true)]),
   (3, 5, [(0, 1), (1, 1), (1, 3)], [(0, 0, false), (0, 2, true), (0, 4, false), (1, 2, false), (2, 0, true), (2, 3, true)]),
   (3, 5, [(0, 1), (1, 3), (2, 2)], [(0, 0, false), (0, 2, true), (0, 4, false), (1, 1, true), (2, 0, true), (2, 3, true)]),
   (3, 5, [(0, 2), (1, 0), (1, 3)], [(0, 0, true), (0, 3, true), (1, 1, true), (1, 4, false), (2, 0, true), (2, 2, true)]),
   (3, 5, [(1, 0), (1, 1), (1, 3)], [(0, 0, true), (0, 2, true), (0, 4, false), (1, 2, false), (2, 0, true), (2, 3, true)]),
   (3, 5, [(1, 1), (1, 2), (1, 3)], [(0, 0, true), (0, 2, true), (0, 4, false), (1, 0, false), (2, 1, true), (2, 3, true)]),
   (3, 7, [(0, 1), (1, 3), (1, 5)], [(0, 0, false), (0, 2, true), (0, 4, true), (0, 6, false), (1, 1, true), (1, 4, false), (2, 0, true), (2, 2, true), (2, 5, true)]),
   (3, 7, [(0, 3), (1, 1), (1, 5)], [(0, 0, true), (0, 2, false), (0, 4, true), (0, 6, false), (1, 0, false), (1, 3, true), (2, 1, true), (2, 3, true), (2, 5, true)]),
   (4, 4, [(0, 1), (2, 2)], [(0, 0, false), (0, 2, true), (1, 1, true), (1, 3, false), (2, 0, true), (3, 0, true), (3, 2, true)]),
   (4, 5, [(1, 1), (2, 3)], [(0, 0, true), (0, 2, true), (0, 4, false), (1, 0, false), (1, 2, true), (2, 1, true), (2, 4, false), (3, 0, true), (3, 2, true)]),
   (5, 5, [(0, 0), (1, 2), (3, 3)], [(0, 1, true), (0, 3, true), (1, 0, true), (1, 3, true), (2, 0, true), (2, 2, true), (2, 4, false), (3, 0, true), (3, 2, false), (4, 0, true), (4, 3, true)]),
   (5, 5, [(0, 0), (1, 3), (3, 2)], [(0, 1, true), (0, 3, true), (1, 0, true), (1, 2, false), (1, 4, false), (2, 0, true), (2, 3, false), (3, 0, true), (3, 4, false), (4, 0, true), (4, 2, true)]),
   (5, 5, [(0, 0), (2, 2), (3, 4)], [(0, 1, true), (0, 3, true), (1, 0, true), (1, 2, true), (1, 4, false), (2, 0, true), (2, 3, false), (3, 0, true), (3, 2, false), (4, 0, true), (4, 3, true)]),
   (5, 5, [(0, 0), (2, 3), (4, 2)], [(0, 1, true), (0, 3, true), (1, 0, true), (1, 2, true), (1, 4, false), (2, 0, true), (2, 2, false), (3, 0, true), (3, 3, true), (4, 0, true), (4, 3, true)]),
   (5, 5, [(0, 1), (1, 1), (3, 3)], [(0, 0, false), (0, 2, true), (0, 4, false), (1, 2, true), (2, 0, true), (2, 2, true), (2, 4, false), (3, 0, true), (3, 2, false), (4, 0, true), (4, 3, true)]),
   (5, 5, [(0, 1), (1, 3), (3, 1)], [(0, 0, false), (0, 2, true), (0, 4, false), (1, 1, true), (2, 0, true), (2, 2, true), (2, 4, false), (3, 0, false), (3, 2, true), (4, 1, true), (4, 3, true)]),
   (5, 5, [(0, 1), (1, 3), (3, 3)], [(0, 0, false), (0, 2, true), (0, 4, false), (1, 1, true), (2, 0, true), (2, 2, true), (2, 4, false), (3, 0, true), (3, 2, false), (4, 0, true), (4, 3, true)]),
   (5, 5, [(0, 1), (2, 0), (3, 3)], [(0, 0, false), (0, 2, true), (0, 4, false), (1, 1, true), (1, 3, false), (2, 1, true), (2, 4, false), (3, 0, true), (3, 2, false), (4, 0, true), (4, 3, true)]),
   (5, 5, [(0, 1), (2, 2), (3, 3)], [(0, 0, false), (0, 2, true), (0, 4, false), (1, 1, true), (1, 3, false), (2, 0, true), (2, 4, false), (3, 0, true), (3, 2, false), (4, 0, true), (4, 3, true)]),
   (5, 5, [(0, 1), (2, 4), (3, 3)], [(0, 0, false), (0, 2, true), (0, 4, false), (1, 1, true), (1, 3, false), (2, 0, true), (2, 2, false), (3, 0, true), (3, 4, false), (4, 0, true), (4, 2, true)]),
   (5, 5, [(0, 1), (2, 4), (4, 2)], [(0, 0, false), (0, 2, true), (0, 4, false), (1, 1, true), (1, 3, false), (2, 0, true), (2, 2, false), (3, 0, true), (3, 3, true), (4, 0, true), (4, 3, true)]),
   (5, 5, [(0, 2), (2, 1), (3, 3)], [(0, 0, true), (0, 3, true), (1, 0, true), (1, 2, true), (1, 4, false), (2, 0, false), (2, 2, true), (3, 1, true), (3, 4, false), (4, 0, true), (4, 2, true)]),
   (5, 5, [(1, 1), (1, 2), (3, 3)], [(0, 0, true), (0, 2, true), (0, 4, false), (1, 0, false), (1, 3, false), (2, 1, true), (2, 4, false), (3, 0, true), (3, 2, false), (4, 0, true), (4, 3, true)]),
   (5, 5, [(1, 1), (1, 3), (3, 2)], [(0, 0, true), (0, 2, true), (0, 4, false), (1, 0, false), (1, 2, false), (2, 1, false), (2, 3, true), (3, 0, false), (3, 3, true), (4, 1, true), (4, 3, true)]),
   (5, 7, [(0, 1), (1, 3), (3, 5)], [(0, 0, false), (0, 2, true), (0, 4, true), (0, 6, false), (1, 1, true), (1, 4, true), (2, 0, true), (2, 2, true), (2, 4, true), (2, 6, false), (3, 0, true), (3, 2, true), (3, 4, false), (4, 0, true), (4, 2, true), (4, 5, true)]),
   (5, 7, [(0, 1), (1, 5), (3, 3)], [(0, 0, false), (0, 2, true), (0, 4, true), (0, 6, false), (1, 1, true), (1, 3, true), (2, 0, true), (2, 2, true), (2, 4, true), (2, 6, false), (3, 0, true), (3, 2, false), (3, 4, true), (4, 0, true), (4, 3, true), (4, 5, true)]),
   (5, 7, [(0, 3), (1, 1), (3, 5)], [(0, 0, true), (0, 2, false), (0, 4, true), (0, 6, false), (1, 0, false), (1, 3, true), (1, 5, false), (2, 1, true), (2, 3, true), (2, 6, false), (3, 0, true), (3, 2, true), (3, 4, false), (4, 0, true), (4, 2, true), (4, 5, true)]),
   (5, 7, [(1, 1), (2, 3), (3, 5)], [(0, 0, true), (0, 2, true), (0, 4, true), (0, 6, false), (1, 0, false), (1, 2, true), (1, 4, true), (2, 1, true), (2, 4, true), (2, 6, false), (3, 0, true), (3, 2, true), (3, 4, false), (4, 0, true), (4, 2, true), (4, 5, true)]),
   (5, 7, [(1, 1), (2, 5), (3, 3)], [(0, 0, true), (0, 2, true), (0, 4, true), (0, 6, false), (1, 0, false), (1, 2, true), (1, 4, true), (2, 1, true), (2, 3, true), (2, 6, false), (3, 0, true), (3, 2, false), (3, 4, true), (4, 0, true), (4, 3, true), (4, 5, true)])]

theorem bases_checked : ∀ b ∈ baseTilings, checkDominoTiling b.1 b.2.1 b.2.2.1 b.2.2.2 = true := by
  decide +kernel

/-! ## Symmetry-based dispatch to the 65 base tilings -/

/-- Apply one of the 4 reflections (or 8 `D₄` transforms when `m = n`) to a hole. -/
def symSq (m n : ℕ) (k : Fin 8) (p : Square) : Square :=
  match k.val with
  | 0 => p
  | 1 => (m - 1 - p.1, p.2)
  | 2 => (p.1, n - 1 - p.2)
  | 3 => (m - 1 - p.1, n - 1 - p.2)
  | 4 => (p.2, p.1)
  | 5 => (n - 1 - p.2, p.1)
  | 6 => (p.2, m - 1 - p.1)
  | _ => (n - 1 - p.2, m - 1 - p.1)

private lemma dominoTileable_of_symSq {m n : ℕ} {S : Finset Square} (hS : S ⊆ board m n)
    (k : Fin 8) (hk : k.val < 4 ∨ m = n)
    (ht : DominoTileable (board m n \ S.image (symSq m n k))) :
    DominoTileable (board m n \ S) := by
  have hS_flipR : S.image (fun p => (m - 1 - p.1, p.2)) ⊆ board m n := by
    intro q hq
    rcases Finset.mem_image.1 hq with ⟨⟨r, c⟩, hm, rfl⟩
    have := mem_board.1 (hS hm)
    exact mem_board.2 ⟨by omega, this.2⟩
  have hS_swap : m = n → S.image Prod.swap ⊆ board m m := by
    rintro rfl q hq
    rcases Finset.mem_image.1 hq with ⟨⟨r, c⟩, hm, rfl⟩
    have := mem_board.1 (hS hm)
    exact mem_board.2 ⟨this.2, this.1⟩
  fin_cases k
  · change DominoTileable (board m n \ S.image (symSq m n 0)) at ht
    have : S.image (symSq m n 0) = S := by ext p; simp [symSq]
    rwa [this] at ht
  · change DominoTileable (board m n \ S.image (symSq m n 1)) at ht
    have : S.image (symSq m n 1) = S.image (fun p => (m - 1 - p.1, p.2)) := rfl
    rw [this] at ht
    exact dominoTileable_flipR hS ht
  · change DominoTileable (board m n \ S.image (symSq m n 2)) at ht
    have : S.image (symSq m n 2) = S.image (fun p => (p.1, n - 1 - p.2)) := rfl
    rw [this] at ht
    exact dominoTileable_flipC hS ht
  · dsimp only at ht
    refine dominoTileable_flipR hS (dominoTileable_flipC hS_flipR ?_)
    convert ht using 2
    ext ⟨x, y⟩
    simp only [Finset.mem_image, symSq, Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨⟨a, b⟩, hmem, rfl⟩, h1, h2⟩
      exact ⟨(a, b), hmem, h1, h2⟩
    · rintro ⟨⟨a, b⟩, hmem, h1, h2⟩
      exact ⟨(m - 1 - a, b), ⟨(a, b), hmem, rfl⟩, h1, h2⟩
  · change DominoTileable (board m n \ S.image (symSq m n 4)) at ht
    have hmn : m = n := hk.resolve_left (by decide)
    subst hmn
    have : S.image (symSq m m 4) = S.image Prod.swap := rfl
    rw [this] at ht
    exact dominoTileable_swap ht
  · have hmn : m = n := hk.resolve_left (by decide)
    subst hmn
    refine dominoTileable_swap (dominoTileable_flipR (hS_swap rfl) ?_)
    convert ht using 2
    ext ⟨x, y⟩; simp [symSq, Prod.swap]
  · have hmn : m = n := hk.resolve_left (by decide)
    subst hmn
    refine dominoTileable_swap (dominoTileable_flipC (hS_swap rfl) ?_)
    convert ht using 2
    ext ⟨x, y⟩; simp [symSq, Prod.swap]
  · have hmn : m = n := hk.resolve_left (by decide)
    subst hmn
    have hS_sr : (S.image Prod.swap).image (fun p => (m - 1 - p.1, p.2)) ⊆ board m m := by
      intro q hq
      rcases Finset.mem_image.1 hq with ⟨p, hm, rfl⟩
      have := mem_board.1 (hS_swap rfl hm)
      exact mem_board.2 ⟨by omega, this.2⟩
    refine dominoTileable_swap (dominoTileable_flipR (hS_swap rfl) (dominoTileable_flipC hS_sr ?_))
    convert ht using 2
    ext ⟨x, y⟩; simp [symSq, Prod.swap]

/-- Check whether `hs` equals the base hole list `bs` as finite sets. -/
def sameSet (hs bs : List Square) : Bool :=
  hs.all (fun p => bs.contains p) && bs.all (fun p => hs.contains p)

lemma toFinset_eq_of_sameSet {hs bs : List Square} (h : sameSet hs bs = true) :
    hs.toFinset = bs.toFinset := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  ext p
  simp only [List.mem_toFinset]
  exact ⟨h.1 p, h.2 p⟩

/-- Kernel-decidable check that `(m, n, hs)` matches one of the 65 base tilings up to symmetry. -/
def coveredByBase (m n : ℕ) (hs : List Square) : Bool :=
  baseTilings.any fun b =>
    b.1 == m && b.2.1 == n &&
      (List.finRange 8).any fun k =>
        (decide (k.val < 4) || decide (m = n)) &&
        sameSet (hs.map (symSq m n k)) b.2.2.1

private lemma dominoTileable_of_covered {m n : ℕ} {hs : List Square}
    (hS : hs.toFinset ⊆ board m n) (hcov : coveredByBase m n hs = true) :
    DominoTileable (board m n \ hs.toFinset) := by
  simp only [coveredByBase, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, decide_eq_true_eq] at hcov
  obtain ⟨b, hb, ⟨hm, hn⟩, k, _, hk, hsame⟩ := hcov
  subst hm; subst hn
  have ht : DominoTileable (board b.1 b.2.1 \ b.2.2.1.toFinset) :=
    dominoTileable_of_check (bases_checked b hb)
  have hset : (hs.map (symSq b.1 b.2.1 k)).toFinset = b.2.2.1.toFinset :=
    toFinset_eq_of_sameSet hsame
  rw [← hset, List.toFinset_map] at ht
  exact dominoTileable_of_symSq hS k hk ht

/-- Exact parity check for `board m n \ hs.toFinset` (fast boolean version for `decide +kernel`). -/
def balBool (m n : ℕ) (hs : List Square) : Bool :=
  let darkTot := (m * n + 1) / 2
  let lightTot := (m * n) / 2
  let s := hs.toFinset
  let darkH := (s.filter fun p => (p.1 + p.2) % 2 == 0).card
  let lightH := (s.filter fun p => (p.1 + p.2) % 2 != 0).card
  decide (darkTot - darkH = lightTot - lightH)

lemma board_parity_counts (m n : ℕ) :
    ((board m n).filter fun p => Even (p.1 + p.2)).card = (m * n + 1) / 2 ∧
    ((board m n).filter fun p => ¬ Even (p.1 + p.2)).card = (m * n) / 2 := by
  induction m with
  | zero => simp [board]
  | succ m ih =>
    have hpart : board (m + 1) n = board m n ∪ ({m} ×ˢ Finset.range n) := by
      ext ⟨x, y⟩; simp only [mem_board, Finset.mem_union, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_range]; omega
    have hdisj : Disjoint (board m n) ({m} ×ˢ Finset.range n) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      have := (mem_board.1 h1).1
      have : x = m := Finset.mem_singleton.1 (Finset.mem_product.1 h2).1
      omega
    have hrow : ∀ r : ℕ,
        ((({r} ×ˢ Finset.range n).filter fun p => Even (p.1 + p.2)).card =
          if Even r then (n + 1) / 2 else n / 2) ∧
        ((({r} ×ˢ Finset.range n).filter fun p => ¬ Even (p.1 + p.2)).card =
          if Even r then n / 2 else (n + 1) / 2) := by
      intro r
      have hcnt : ∀ k : ℕ,
          ((Finset.range k).filter fun c => Even (r + c)).card = (if Even r then (k + 1) / 2 else k / 2) ∧
          ((Finset.range k).filter fun c => ¬ Even (r + c)).card = (if Even r then k / 2 else (k + 1) / 2) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
          have hni : ∀ (P : ℕ → Prop) [DecidablePred P], k ∉ (Finset.range k).filter P :=
            fun P _ h => lt_irrefl k (Finset.mem_range.1 (Finset.mem_filter.1 h).1)
          by_cases he : Even r <;> by_cases hk : Even k
          · have hsum : Even (r + k) := he.add hk
            simp only [hsum, not_true_eq_false, he, ↓reduceIte,
              Finset.card_insert_of_notMem (hni _), ihk.1, ihk.2]
            rcases hk with ⟨t, rfl⟩; omega
          · have hsum : ¬ Even (r + k) := by rw [Nat.even_add]; simp [he, hk]
            simp only [hsum, not_false_eq_true, he, ↓reduceIte,
              Finset.card_insert_of_notMem (hni _), ihk.1, ihk.2]
            rcases Nat.not_even_iff_odd.1 hk with ⟨t, rfl⟩; omega
          · have hsum : ¬ Even (r + k) := by rw [Nat.even_add]; simp [he, hk]
            simp only [hsum, not_false_eq_true, he, ↓reduceIte,
              Finset.card_insert_of_notMem (hni _), ihk.1, ihk.2]
            rcases hk with ⟨t, rfl⟩; omega
          · have hsum : Even (r + k) := by rw [Nat.even_add]; simp [he, hk]
            simp only [hsum, not_true_eq_false, he, ↓reduceIte,
              Finset.card_insert_of_notMem (hni _), ihk.1, ihk.2]
            rcases Nat.not_even_iff_odd.1 hk with ⟨t, rfl⟩; omega
      have hbij : ∀ (P : Square → Prop) [DecidablePred P],
          (({r} ×ˢ Finset.range n).filter P).card = ((Finset.range n).filter fun c => P (r, c)).card := by
        intro P _
        refine Finset.card_bij (fun p _ => p.2) (fun p hp => ?_) (fun p₁ h₁ p₂ h₂ he => ?_) (fun c hc => ?_)
        · rcases Finset.mem_filter.1 hp with ⟨hm, hP⟩
          rcases Finset.mem_product.1 hm with ⟨hr, hc⟩
          have : p.1 = r := Finset.mem_singleton.1 hr
          exact Finset.mem_filter.2 ⟨hc, by convert hP using 1; exact Prod.ext this.symm rfl⟩
        · have e1 : p₁.1 = r := Finset.mem_singleton.1 (Finset.mem_product.1 (Finset.mem_filter.1 h₁).1).1
          have e2 : p₂.1 = r := Finset.mem_singleton.1 (Finset.mem_product.1 (Finset.mem_filter.1 h₂).1).1
          exact Prod.ext (e1.trans e2.symm) he
        · rcases Finset.mem_filter.1 hc with ⟨hcr, hPc⟩
          exact ⟨(r, c), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_singleton_self r, hcr⟩, hPc⟩, rfl⟩
      rw [hbij, hbij]
      exact hcnt n
    rw [hpart, Finset.filter_union, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih.1, ih.2, (hrow m).1, (hrow m).2]
    by_cases hm : Even m
    · simp only [hm, ↓reduceIte]
      rcases hm with ⟨u, rfl⟩
      have h1 : (u + u) * n = 2 * (u * n) := by ring
      have h2 : (u + u + 1) * n = 2 * (u * n) + n := by ring
      rw [h1, h2]
      omega
    · simp only [hm, ↓reduceIte]
      by_cases hn : Even n
      · rcases Nat.not_even_iff_odd.1 hm with ⟨a, rfl⟩
        rcases hn with ⟨b, rfl⟩
        have h1 : (2 * a + 1) * (b + b) = 2 * (2 * a * b + b) := by ring
        have h2 : (2 * a + 1 + 1) * (b + b) = 2 * (2 * a * b + 2 * b) := by ring
        rw [h1, h2]
        omega
      · rcases Nat.not_even_iff_odd.1 hm with ⟨a, rfl⟩
        rcases Nat.not_even_iff_odd.1 hn with ⟨b, rfl⟩
        have h1 : (2 * a + 1) * (2 * b + 1) = 2 * (2 * a * b + a + b) + 1 := by ring
        have h2 : (2 * a + 1 + 1) * (2 * b + 1) = 2 * (2 * a * b + a + 2 * b + 1) := by ring
        rw [h1, h2]
        omega

private lemma balBool_of_balanced {m n : ℕ} {S : Finset Square} (hS : S ⊆ board m n)
    (hbal : Balanced (board m n \ S)) :
    (m * n + 1) / 2 - (S.filter fun p => Even (p.1 + p.2)).card =
    (m * n) / 2 - (S.filter fun p => ¬ Even (p.1 + p.2)).card := by
  have hfs : ∀ (P : Square → Prop) [DecidablePred P],
      ((board m n \ S).filter P).card = ((board m n).filter P).card - (S.filter P).card :=
    fun P _ => by
      rw [show (board m n \ S).filter P = (board m n).filter P \ S.filter P by
            ext p; simp; tauto,
        Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.filter_subset_filter _ hS)]
  unfold Balanced at hbal
  rw [hfs, hfs, (board_parity_counts m n).1, (board_parity_counts m n).2] at hbal
  exact hbal

private def noEmptyPairBool (len : ℕ) (used : List ℕ) : Bool :=
  len < 4 || (List.range (len - 1)).all fun k => used.contains k || used.contains (k + 1)

private lemma noEmptyPairBool_of_irred {len : ℕ} {used : List ℕ}
    (h : 4 ≤ len → ∀ k, k + 1 < len → k ∈ used ∨ k + 1 ∈ used) :
    noEmptyPairBool len used = true := by
  unfold noEmptyPairBool
  by_cases h4 : len < 4
  · simp [h4]
  · simp only [h4, decide_false, Bool.false_or, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, List.contains_iff_mem]
    intro k hk
    exact h (by omega) k (by omega)

-- Helper: when `len = 7` and `|used| ≤ 3` with no two adjacent unused entries, `used` contains `1, 3, 5`.
private lemma seven_coords {a b c : ℕ} (ha : a < 7) (hb : b < 7) (hc : c < 7)
    (h : ∀ k, k + 1 < 7 → k = a ∨ k = b ∨ k = c ∨ k + 1 = a ∨ k + 1 = b ∨ k + 1 = c) :
    (a = 1 ∨ b = 1 ∨ c = 1) ∧ (a = 3 ∨ b = 3 ∨ c = 3) ∧ (a = 5 ∨ b = 5 ∨ c = 5) := by
  have h01 := h 0 (by omega)
  have h12 := h 1 (by omega)
  have h23 := h 2 (by omega)
  have h34 := h 3 (by omega)
  have h45 := h 4 (by omega)
  have h56 := h 5 (by omega)
  omega

private theorem distinct_of_five_odd_bool :
    ∀ x ∈ List.range 5, ∀ y ∈ List.range 5, ∀ z ∈ List.range 5,
      noEmptyPairBool 5 [x, y, z] = true →
      (decide (x % 2 = 0) || decide (y % 2 = 0) || decide (z % 2 = 0)) = true →
      decide (x ≠ y ∧ x ≠ z ∧ y ≠ z) = true := by
  decide +kernel

private theorem distinct_of_seven_bool :
    ∀ x ∈ [1, 3, 5], ∀ y ∈ [1, 3, 5], ∀ z ∈ [1, 3, 5],
      (decide (x = 1) || decide (y = 1) || decide (z = 1)) = true →
      (decide (x = 3) || decide (y = 3) || decide (z = 3)) = true →
      (decide (x = 5) || decide (y = 5) || decide (z = 5)) = true →
      decide (x ≠ y ∧ x ≠ z ∧ y ≠ z) = true := by
  decide +kernel

-- Helper: when `len = 5` and 3 coords leave no two adjacent empty entries,
-- they lie in one of the 7 sets `[1,3], [0,1,3], [0,2,3], [0,2,4], [1,2,3], [1,2,4], [1,3,4]`.
private def fiveSets : List (List ℕ) :=
  [[1, 3], [0, 1, 3], [0, 2, 3], [0, 2, 4], [1, 2, 3], [1, 2, 4], [1, 3, 4]]

private theorem five_coords_bool :
    ∀ a ∈ List.range 5, ∀ b ∈ List.range 5, ∀ c ∈ List.range 5,
      noEmptyPairBool 5 [a, b, c] = true →
      fiveSets.any (fun t => t.contains a && t.contains b && t.contains c) = true := by
  decide +kernel

private lemma five_coords {a b c : ℕ} (ha : a < 5) (hb : b < 5) (hc : c < 5)
    (h : ∀ k, k + 1 < 5 → k = a ∨ k = b ∨ k = c ∨ k + 1 = a ∨ k + 1 = b ∨ k + 1 = c) :
    ∃ t ∈ fiveSets, a ∈ t ∧ b ∈ t ∧ c ∈ t := by
  have hne : noEmptyPairBool 5 [a, b, c] = true :=
    noEmptyPairBool_of_irred fun _ k hk => by
      have := h k hk; simp; omega
  have hb := five_coords_bool a (List.mem_range.2 ha) b (List.mem_range.2 hb) c (List.mem_range.2 hc) hne
  simp only [List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hb
  obtain ⟨t, ht, ⟨hat, hbt⟩, hct⟩ := hb
  exact ⟨t, ht, hat, hbt, hct⟩

-- Fast decidable case checks split by board size so every `decide +kernel` runs in < 0.1s.
private theorem check_card0 :
    ∀ m ∈ [2, 3], ∀ n ∈ [2, 3], m ≤ n → m * n % 2 = 0 → coveredByBase m n [] = true := by
  decide +kernel

private theorem check_card1 :
    ∀ r ∈ List.range 3, ∀ c ∈ List.range 3,
      (3 * 3 + 1) / 2 - (if (r + c) % 2 = 0 then 1 else 0) =
      (3 * 3) / 2 - (if (r + c) % 2 = 0 then 0 else 1) →
      coveredByBase 3 3 [(r, c)] = true := by
  decide +kernel

private theorem check_card2_2x2 :
    ∀ r1 ∈ List.range 2, ∀ c1 ∈ List.range 2, ∀ r2 ∈ List.range 2, ∀ c2 ∈ List.range 2,
      (r1, c1) ≠ (r2, c2) → (r1 + c1) % 2 ≠ (r2 + c2) % 2 →
      coveredByBase 2 2 [(r1, c1), (r2, c2)] = true := by
  decide +kernel

private theorem check_card2_2x3 :
    ∀ r1 ∈ List.range 2, ∀ c1 ∈ List.range 3, ∀ r2 ∈ List.range 2, ∀ c2 ∈ List.range 3,
      (r1, c1) ≠ (r2, c2) → (r1 + c1) % 2 ≠ (r2 + c2) % 2 →
      coveredByBase 2 3 [(r1, c1), (r2, c2)] = true := by
  decide +kernel

private theorem check_card2_2x4 :
    ∀ r1 ∈ List.range 2, ∀ c1 ∈ List.range 4, ∀ r2 ∈ List.range 2, ∀ c2 ∈ List.range 4,
      (r1, c1) ≠ (r2, c2) → (r1 + c1) % 2 ≠ (r2 + c2) % 2 →
      noEmptyPairBool 4 [c1, c2] = true →
      coveredByBase 2 4 [(r1, c1), (r2, c2)] = true := by
  decide +kernel

private theorem check_card2_2x5 :
    ∀ r1 ∈ List.range 2, ∀ c1 ∈ List.range 5, ∀ r2 ∈ List.range 2, ∀ c2 ∈ List.range 5,
      (r1, c1) ≠ (r2, c2) → (r1 + c1) % 2 ≠ (r2 + c2) % 2 →
      noEmptyPairBool 5 [c1, c2] = true →
      coveredByBase 2 5 [(r1, c1), (r2, c2)] = true := by
  decide +kernel

private theorem check_card2_3x4 :
    ∀ r1 ∈ List.range 3, ∀ c1 ∈ List.range 4, ∀ r2 ∈ List.range 3, ∀ c2 ∈ List.range 4,
      (r1, c1) ≠ (r2, c2) → (r1 + c1) % 2 ≠ (r2 + c2) % 2 →
      noEmptyPairBool 4 [c1, c2] = true →
      coveredByBase 3 4 [(r1, c1), (r2, c2)] = true := by
  decide +kernel

private theorem check_card2_4x4 :
    ∀ r1 ∈ List.range 4, ∀ c1 ∈ List.range 4, ∀ r2 ∈ List.range 4, ∀ c2 ∈ List.range 4,
      (r1, c1) ≠ (r2, c2) → (r1 + c1) % 2 ≠ (r2 + c2) % 2 →
      noEmptyPairBool 4 [r1, r2] = true → noEmptyPairBool 4 [c1, c2] = true →
      coveredByBase 4 4 [(r1, c1), (r2, c2)] = true := by
  decide +kernel

private theorem check_card2_4x5 :
    ∀ r1 ∈ List.range 4, ∀ c1 ∈ List.range 5, ∀ r2 ∈ List.range 4, ∀ c2 ∈ List.range 5,
      (r1, c1) ≠ (r2, c2) → (r1 + c1) % 2 ≠ (r2 + c2) % 2 →
      noEmptyPairBool 4 [r1, r2] = true → noEmptyPairBool 5 [c1, c2] = true →
      coveredByBase 4 5 [(r1, c1), (r2, c2)] = true := by
  decide +kernel

private theorem check_card3_3x3 :
    ∀ r1 ∈ List.range 3, ∀ c1 ∈ List.range 3,
    ∀ r2 ∈ List.range 3, ∀ c2 ∈ List.range 3,
    ∀ r3 ∈ List.range 3, ∀ c3 ∈ List.range 3,
      (r1, c1) ≠ (r2, c2) → (r1, c1) ≠ (r3, c3) → (r2, c2) ≠ (r3, c3) →
      (r1 + c1) % 2 + (r2 + c2) % 2 + (r3 + c3) % 2 = 1 →
      coveredByBase 3 3 [(r1, c1), (r2, c2), (r3, c3)] = true := by
  decide +kernel

private theorem check_card3_3x5 :
    ∀ tc ∈ fiveSets,
    ∀ r1 ∈ List.range 3, ∀ c1 ∈ tc,
    ∀ r2 ∈ List.range 3, ∀ c2 ∈ tc,
    ∀ r3 ∈ List.range 3, ∀ c3 ∈ tc,
      (r1, c1) ≠ (r2, c2) → (r1, c1) ≠ (r3, c3) → (r2, c2) ≠ (r3, c3) →
      noEmptyPairBool 5 [c1, c2, c3] = true →
      (r1 + c1) % 2 + (r2 + c2) % 2 + (r3 + c3) % 2 = 1 →
      coveredByBase 3 5 [(r1, c1), (r2, c2), (r3, c3)] = true := by
  decide +kernel

private theorem check_card3_3x7 :
    ∀ r1 ∈ List.range 3, ∀ c1 ∈ [1, 3, 5],
    ∀ r2 ∈ List.range 3, ∀ c2 ∈ [1, 3, 5],
    ∀ r3 ∈ List.range 3, ∀ c3 ∈ [1, 3, 5],
      c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
      (r1 + c1) % 2 + (r2 + c2) % 2 + (r3 + c3) % 2 = 1 →
      coveredByBase 3 7 [(r1, c1), (r2, c2), (r3, c3)] = true := by
  decide +kernel

private theorem check_card3_5x5 :
    ∀ tr ∈ fiveSets, ∀ tc ∈ fiveSets,
    ∀ r1 ∈ tr, ∀ c1 ∈ tc,
    ∀ r2 ∈ tr, ∀ c2 ∈ tc,
    ∀ r3 ∈ tr, ∀ c3 ∈ tc,
      (r1, c1) ≠ (r2, c2) → (r1, c1) ≠ (r3, c3) → (r2, c2) ≠ (r3, c3) →
      noEmptyPairBool 5 [r1, r2, r3] = true → noEmptyPairBool 5 [c1, c2, c3] = true →
      (r1 + c1) % 2 + (r2 + c2) % 2 + (r3 + c3) % 2 = 1 →
      coveredByBase 5 5 [(r1, c1), (r2, c2), (r3, c3)] = true := by
  decide +kernel

private theorem check_card3_5x7 :
    ∀ tr ∈ [[0, 1, 3], [0, 2, 3], [0, 2, 4], [1, 2, 3], [1, 2, 4], [1, 3, 4]],
    ∀ r1 ∈ tr, ∀ c1 ∈ [1, 3, 5],
    ∀ r2 ∈ tr, ∀ c2 ∈ [1, 3, 5],
    ∀ r3 ∈ tr, ∀ c3 ∈ [1, 3, 5],
      r1 ≠ r2 → r1 ≠ r3 → r2 ≠ r3 →
      c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
      (r1 + c1) % 2 + (r2 + c2) % 2 + (r3 + c3) % 2 = 1 →
      coveredByBase 5 7 [(r1, c1), (r2, c2), (r3, c3)] = true := by
  decide +kernel

/-- **Complete irreducible base theorem.** Every balanced board with `2 ≤ m ≤ n ≤ 7`, at most
three missing squares, and no two consecutive hole-free rows (if `4 ≤ m`) or columns (if `4 ≤ n`)
is domino-tileable. -/
theorem base_irreducible {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hn : n ≤ 7)
    {S : Finset Square} (hS : S ⊆ board m n) (h3 : S.card ≤ 3) (hbal : Balanced (board m n \ S))
    (hirrR : 4 ≤ m → ∀ k, k + 1 < m → ∃ p ∈ S, p.1 = k ∨ p.1 = k + 1)
    (hirrC : 4 ≤ n → ∀ k, k + 1 < n → ∃ p ∈ S, p.2 = k ∨ p.2 = k + 1) :
    DominoTileable (board m n \ S) := by
  have hb := balBool_of_balanced hS hbal
  have hcard_range : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcard_range with h0 | h1 | h2 | h3eq
  · -- `|S| = 0`
    have hSe : S = ∅ := Finset.card_eq_zero.1 h0
    subst hSe
    have hm3 : m ≤ 3 := by
      by_contra h4
      obtain ⟨p, hp, _⟩ := hirrR (by omega) 0 (by omega)
      simp at hp
    have hn3 : n ≤ 3 := by
      by_contra h4
      obtain ⟨p, hp, _⟩ := hirrC (by omega) 0 (by omega)
      simp at hp
    have hmn_even : m * n % 2 = 0 := by
      simp at hb; omega
    have hn2 : 2 ≤ n := by omega
    have hcov := check_card0 m (by interval_cases m <;> simp) n (by interval_cases n <;> simp) hmn hmn_even
    exact dominoTileable_of_covered (by simp) hcov
  · -- `|S| = 1`
    obtain ⟨⟨r, c⟩, rfl⟩ := Finset.card_eq_one.1 h1
    have hrc := mem_board.1 (hS (Finset.mem_singleton_self _))
    have hm3 : m ≤ 3 := by
      by_contra h4
      obtain ⟨p, hp, hpr⟩ := hirrR (by omega) 0 (by omega)
      obtain ⟨q, hq, hqr⟩ := hirrR (by omega) 2 (by omega)
      simp only [Finset.mem_singleton] at hp hq; subst hp; subst hq; omega
    have hn3 : n ≤ 3 := by
      by_contra h4
      obtain ⟨p, hp, hpc⟩ := hirrC (by omega) 0 (by omega)
      obtain ⟨q, hq, hqc⟩ := hirrC (by omega) 2 (by omega)
      simp only [Finset.mem_singleton] at hp hq; subst hp; subst hq; omega
    have hpar_eq : (m * n + 1) / 2 - (if (r + c) % 2 = 0 then 1 else 0) =
        (m * n) / 2 - (if (r + c) % 2 = 0 then 0 else 1) := by
      rw [Finset.filter_singleton, Finset.filter_singleton] at hb
      simp only [Nat.even_iff] at hb
      by_cases he : (r + c) % 2 = 0 <;> simp only [he, ↓reduceIte, not_true_eq_false, not_false_eq_true,
        Finset.card_singleton, Finset.card_empty] at hb ⊢ <;> exact hb
    have heq_mn : m = 3 ∧ n = 3 := by
      interval_cases m <;> interval_cases n <;>
        first | exact ⟨rfl, rfl⟩ | (by_cases he : (r + c) % 2 = 0 <;> simp only [he, ↓reduceIte] at hpar_eq <;> omega)
    rcases heq_mn with ⟨rfl, rfl⟩
    have hcov := check_card1 r (List.mem_range.2 hrc.1) c (List.mem_range.2 hrc.2) hpar_eq
    have hsub : ([(r, c)] : List Square).toFinset ⊆ board 3 3 := by
      simpa using hS
    simpa using dominoTileable_of_covered hsub hcov
  · -- `|S| = 2`
    obtain ⟨⟨r1, c1⟩, ⟨r2, c2⟩, hne, rfl⟩ := Finset.card_eq_two.1 h2
    have h1m := mem_board.1 (hS (show (r1, c1) ∈ _ by simp))
    have h2m := mem_board.1 (hS (show (r2, c2) ∈ _ by simp))
    have h4mn : 4 ≤ m * n := by nlinarith
    have hpar : (r1 + c1) % 2 ≠ (r2 + c2) % 2 := by
      have hf : ∀ (P : Square → Prop) [DecidablePred P],
          (({(r1, c1), (r2, c2)} : Finset Square).filter P).card =
            (if P (r1, c1) then 1 else 0) + (if P (r2, c2) then 1 else 0) := by
        intro P _
        rw [Finset.filter_insert, Finset.filter_singleton]
        by_cases p1 : P (r1, c1) <;> by_cases p2 : P (r2, c2) <;> simp [p1, p2, hne]
      rw [hf, hf] at hb
      simp only [Nat.even_iff] at hb
      by_cases e1 : (r1 + c1) % 2 = 0 <;> by_cases e2 : (r2 + c2) % 2 = 0 <;>
        simp only [e1, e2, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hb <;> omega
    have hm5 : m ≤ 5 := by
      by_contra h6
      obtain ⟨p, hp, hpr⟩ := hirrR (by omega) 0 (by omega)
      obtain ⟨q, hq, hqr⟩ := hirrR (by omega) 2 (by omega)
      obtain ⟨s, hs, hsr⟩ := hirrR (by omega) 4 (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hs
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hs with rfl | rfl <;> omega
    have hn5 : n ≤ 5 := by
      by_contra h6
      obtain ⟨p, hp, hpc⟩ := hirrC (by omega) 0 (by omega)
      obtain ⟨q, hq, hqc⟩ := hirrC (by omega) 2 (by omega)
      obtain ⟨s, hs, hsc⟩ := hirrC (by omega) 4 (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hs
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hs with rfl | rfl <;> omega
    have hmn_even : m * n % 2 = 0 := by
      by_cases e1 : (r1 + c1) % 2 = 0
      · have e2 : (r2 + c2) % 2 ≠ 0 := by omega
        have hf1 : (({(r1, c1), (r2, c2)} : Finset Square).filter fun p => Even (p.1 + p.2)).card = 1 := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          simp [Nat.even_iff, e1, e2]
        have hf2 : (({(r1, c1), (r2, c2)} : Finset Square).filter fun p => ¬ Even (p.1 + p.2)).card = 1 := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          simp [Nat.even_iff, e1, e2]
        rw [hf1, hf2] at hb; omega
      · have e2 : (r2 + c2) % 2 = 0 := by omega
        have hf1 : (({(r1, c1), (r2, c2)} : Finset Square).filter fun p => Even (p.1 + p.2)).card = 1 := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          simp [Nat.even_iff, e1, e2]
        have hf2 : (({(r1, c1), (r2, c2)} : Finset Square).filter fun p => ¬ Even (p.1 + p.2)).card = 1 := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          simp [Nat.even_iff, e1, e2]
        rw [hf1, hf2] at hb; omega
    have hnirrR : noEmptyPairBool m [r1, r2] = true :=
      noEmptyPairBool_of_irred fun h4 k hk => by
        obtain ⟨p, hp, hpr⟩ := hirrR h4 k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> simp <;> omega
    have hnirrC : noEmptyPairBool n [c1, c2] = true :=
      noEmptyPairBool_of_irred fun h4 k hk => by
        obtain ⟨p, hp, hpc⟩ := hirrC h4 k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> simp <;> omega
    have hsubL : ([(r1, c1), (r2, c2)] : List Square).toFinset ⊆ board m n := by simpa using hS
    have hcov : coveredByBase m n [(r1, c1), (r2, c2)] = true := by
      interval_cases m <;> interval_cases n
      · exact check_card2_2x2 r1 (List.mem_range.2 h1m.1) c1 (List.mem_range.2 h1m.2)
          r2 (List.mem_range.2 h2m.1) c2 (List.mem_range.2 h2m.2) hne hpar
      · exact check_card2_2x3 r1 (List.mem_range.2 h1m.1) c1 (List.mem_range.2 h1m.2)
          r2 (List.mem_range.2 h2m.1) c2 (List.mem_range.2 h2m.2) hne hpar
      · exact check_card2_2x4 r1 (List.mem_range.2 h1m.1) c1 (List.mem_range.2 h1m.2)
          r2 (List.mem_range.2 h2m.1) c2 (List.mem_range.2 h2m.2) hne hpar hnirrC
      · exact check_card2_2x5 r1 (List.mem_range.2 h1m.1) c1 (List.mem_range.2 h1m.2)
          r2 (List.mem_range.2 h2m.1) c2 (List.mem_range.2 h2m.2) hne hpar hnirrC
      · omega
      · exact check_card2_3x4 r1 (List.mem_range.2 h1m.1) c1 (List.mem_range.2 h1m.2)
          r2 (List.mem_range.2 h2m.1) c2 (List.mem_range.2 h2m.2) hne hpar hnirrC
      · omega
      · exact check_card2_4x4 r1 (List.mem_range.2 h1m.1) c1 (List.mem_range.2 h1m.2)
          r2 (List.mem_range.2 h2m.1) c2 (List.mem_range.2 h2m.2) hne hpar hnirrR hnirrC
      · exact check_card2_4x5 r1 (List.mem_range.2 h1m.1) c1 (List.mem_range.2 h1m.2)
          r2 (List.mem_range.2 h2m.1) c2 (List.mem_range.2 h2m.2) hne hpar hnirrR hnirrC
      · omega
    simpa using dominoTileable_of_covered hsubL hcov
  · -- `|S| = 3`
    obtain ⟨⟨r1, c1⟩, ⟨r2, c2⟩, ⟨r3, c3⟩, h12, h13, h23, rfl⟩ := Finset.card_eq_three.1 h3eq
    have h1m := mem_board.1 (hS (show (r1, c1) ∈ _ by simp))
    have h2m := mem_board.1 (hS (show (r2, c2) ∈ _ by simp))
    have h3m := mem_board.1 (hS (show (r3, c3) ∈ _ by simp))
    have hcnt : ((({(r1, c1), (r2, c2), (r3, c3)} : Finset Square).filter fun p => Even (p.1 + p.2)).card) =
        (if (r1 + c1) % 2 = 0 then 1 else 0) + (if (r2 + c2) % 2 = 0 then 1 else 0) +
          (if (r3 + c3) % 2 = 0 then 1 else 0) := by
      rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
      simp only [Nat.even_iff]
      by_cases e1 : (r1 + c1) % 2 = 0 <;> by_cases e2 : (r2 + c2) % 2 = 0 <;>
        by_cases e3 : (r3 + c3) % 2 = 0 <;> simp [e1, e2, e3, h12, h13, h23]
    have hcntN : ((({(r1, c1), (r2, c2), (r3, c3)} : Finset Square).filter fun p => ¬ Even (p.1 + p.2)).card) =
        (if (r1 + c1) % 2 = 0 then 0 else 1) + (if (r2 + c2) % 2 = 0 then 0 else 1) +
          (if (r3 + c3) % 2 = 0 then 0 else 1) := by
      rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
      simp only [Nat.even_iff]
      by_cases e1 : (r1 + c1) % 2 = 0 <;> by_cases e2 : (r2 + c2) % 2 = 0 <;>
        by_cases e3 : (r3 + c3) % 2 = 0 <;> simp [e1, e2, e3, h12, h13, h23]
    rw [hcnt, hcntN] at hb
    have h4mn : 4 ≤ m * n := by nlinarith
    have hmn_odd : m * n % 2 = 1 := by
      by_cases e1 : (r1 + c1) % 2 = 0 <;> by_cases e2 : (r2 + c2) % 2 = 0 <;>
        by_cases e3 : (r3 + c3) % 2 = 0 <;>
        simp only [e1, e2, e3, ↓reduceIte] at hb <;> omega
    have hpar : (r1 + c1) % 2 + (r2 + c2) % 2 + (r3 + c3) % 2 = 1 := by
      by_cases e1 : (r1 + c1) % 2 = 0 <;> by_cases e2 : (r2 + c2) % 2 = 0 <;>
        by_cases e3 : (r3 + c3) % 2 = 0 <;>
        simp only [e1, e2, e3, ↓reduceIte] at hb <;> omega
    have hrow_ir : 4 ≤ m → ∀ k, k + 1 < m → k = r1 ∨ k = r2 ∨ k = r3 ∨ k + 1 = r1 ∨ k + 1 = r2 ∨ k + 1 = r3 :=
      fun h4 k hk => by
        obtain ⟨p, hp, hpr⟩ := hirrR h4 k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> omega
    have hcol_ir : 4 ≤ n → ∀ k, k + 1 < n → k = c1 ∨ k = c2 ∨ k = c3 ∨ k + 1 = c1 ∨ k + 1 = c2 ∨ k + 1 = c3 :=
      fun h4 k hk => by
        obtain ⟨p, hp, hpc⟩ := hirrC h4 k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> omega
    have hsubL : ([(r1, c1), (r2, c2), (r3, c3)] : List Square).toFinset ⊆ board m n := by simpa using hS
    have hm7 : m ≤ 7 := by omega
    have hcov : coveredByBase m n [(r1, c1), (r2, c2), (r3, c3)] = true := by
      interval_cases m <;> interval_cases n
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact check_card3_3x3 r1 (List.mem_range.2 h1m.1) c1 (List.mem_range.2 h1m.2)
          r2 (List.mem_range.2 h2m.1) c2 (List.mem_range.2 h2m.2)
          r3 (List.mem_range.2 h3m.1) c3 (List.mem_range.2 h3m.2) h12 h13 h23 hpar
      · omega
      · obtain ⟨tc, htc, hc1, hc2, hc3⟩ := five_coords h1m.2 h2m.2 h3m.2 (hcol_ir (by omega))
        have hnirrC : noEmptyPairBool 5 [c1, c2, c3] = true :=
          noEmptyPairBool_of_irred fun _ k hk => by have := hcol_ir (by omega) k hk; simp; omega
        exact check_card3_3x5 tc htc r1 (List.mem_range.2 h1m.1) c1 hc1
          r2 (List.mem_range.2 h2m.1) c2 hc2 r3 (List.mem_range.2 h3m.1) c3 hc3 h12 h13 h23 hnirrC hpar
      · omega
      · obtain ⟨h_1, h_3, h_5⟩ := seven_coords h1m.2 h2m.2 h3m.2 (hcol_ir (by omega))
        have hmem1 : c1 ∈ [1, 3, 5] := by simp; omega
        have hmem2 : c2 ∈ [1, 3, 5] := by simp; omega
        have hmem3 : c3 ∈ [1, 3, 5] := by simp; omega
        exact check_card3_3x7 r1 (List.mem_range.2 h1m.1) c1 hmem1
          r2 (List.mem_range.2 h2m.1) c2 hmem2 r3 (List.mem_range.2 h3m.1) c3 hmem3
          (by omega) (by omega) (by omega) hpar
      · omega
      · omega
      · omega
      · omega
      · obtain ⟨tr, htr, hr1, hr2, hr3⟩ := five_coords h1m.1 h2m.1 h3m.1 (hrow_ir (by omega))
        obtain ⟨tc, htc, hc1, hc2, hc3⟩ := five_coords h1m.2 h2m.2 h3m.2 (hcol_ir (by omega))
        have hnirrR : noEmptyPairBool 5 [r1, r2, r3] = true :=
          noEmptyPairBool_of_irred fun _ k hk => by have := hrow_ir (by omega) k hk; simp; omega
        have hnirrC : noEmptyPairBool 5 [c1, c2, c3] = true :=
          noEmptyPairBool_of_irred fun _ k hk => by have := hcol_ir (by omega) k hk; simp; omega
        exact check_card3_5x5 tr htr tc htc r1 hr1 c1 hc1 r2 hr2 c2 hc2 r3 hr3 c3 hc3
          h12 h13 h23 hnirrR hnirrC hpar
      · omega
      · obtain ⟨tr, htr, hr1, hr2, hr3⟩ := five_coords h1m.1 h2m.1 h3m.1 (hrow_ir (by omega))
        obtain ⟨h_1, h_3, h_5⟩ := seven_coords h1m.2 h2m.2 h3m.2 (hcol_ir (by omega))
        have hmem1 : c1 ∈ [1, 3, 5] := by simp; omega
        have hmem2 : c2 ∈ [1, 3, 5] := by simp; omega
        have hmem3 : c3 ∈ [1, 3, 5] := by simp; omega
        have htr' : tr ∈ [[0, 1, 3], [0, 2, 3], [0, 2, 4], [1, 2, 3], [1, 2, 4], [1, 3, 4]] := by
          simp only [fiveSets, List.mem_cons, List.not_mem_nil, or_false] at htr ⊢
          rcases htr with rfl | hrest
          · exfalso
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1 hr2 hr3
            omega
          · exact hrest
        have hri0 : r1 % 2 = 0 ∨ r2 % 2 = 0 ∨ r3 % 2 = 0 := by omega
        have hnirrR : noEmptyPairBool 5 [r1, r2, r3] = true :=
          noEmptyPairBool_of_irred fun _ k hk => by have := hrow_ir (by omega) k hk; simp; omega
        have hri0b : (decide (r1 % 2 = 0) || decide (r2 % 2 = 0) || decide (r3 % 2 = 0)) = true := by
          rcases hri0 with h | h | h <;> simp [h]
        have hc1b : (decide (c1 = 1) || decide (c2 = 1) || decide (c3 = 1)) = true := by
          rcases h_1 with h | h | h <;> (dsimp at h; simp [h])
        have hc3b : (decide (c1 = 3) || decide (c2 = 3) || decide (c3 = 3)) = true := by
          rcases h_3 with h | h | h <;> (dsimp at h; simp [h])
        have hc5b : (decide (c1 = 5) || decide (c2 = 5) || decide (c3 = 5)) = true := by
          rcases h_5 with h | h | h <;> (dsimp at h; simp [h])
        have hdistR : r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 :=
          of_decide_eq_true (distinct_of_five_odd_bool r1 (List.mem_range.2 h1m.1)
            r2 (List.mem_range.2 h2m.1) r3 (List.mem_range.2 h3m.1) hnirrR hri0b)
        have hdistC : c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 :=
          of_decide_eq_true (distinct_of_seven_bool c1 hmem1 c2 hmem2 c3 hmem3 hc1b hc3b hc5b)
        exact check_card3_5x7 tr htr' r1 hr1 c1 hmem1 r2 hr2 c2 hmem2 r3 hr3 c3 hmem3
          hdistR.1 hdistR.2.1 hdistR.2.2 hdistC.1 hdistC.2.1 hdistC.2.2 hpar
      · omega
      · omega
      · -- `7 × 7`: all 3 holes lie in `{1,3,5} × {1,3,5}`, hence all dark (`sum = 0 ≠ 1`)!
        obtain ⟨hr_1, hr_3, hr_5⟩ := seven_coords h1m.1 h2m.1 h3m.1 (hrow_ir (by omega))
        obtain ⟨hc_1, hc_3, hc_5⟩ := seven_coords h1m.2 h2m.2 h3m.2 (hcol_ir (by omega))
        omega
    simpa using dominoTileable_of_covered hsubL hcov

end LeanBoard.Gomory
