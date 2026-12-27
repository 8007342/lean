import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Tactic

/-!
# Domino Tilings with Missing Squares: Core Definitions, Symmetries, and Two-Row Insertion

Prior art (search of 27 December 2026, `research/lean/domino-prior-art.md`):

* The two-missing-square case on even-area rectangles is Gomory's theorem (published 1973).
  In Lean 4 it is proved in `miolini/xerj-math-formalizations` (`XerjMath/Gomory.lean`,
  11 December 2026), and for `8 × 8` in `TuriMath/gomory-theorem` (4 December 2026).
* The three-missing-square case follows from grid Hamilton paths (`zzyzek/GridHam2D-Lean`,
  21 October 2026, implementing Itai–Papadimitriou–Szwarcfiter 1982).
* The colour-balance impossibility is in Isabelle AFP (`FunWithTilings`, 2008), `math3-lean`
  (`Math3/D11/Ch08ColouringTiling.lean`), and `miolini/xerj-math-formalizations`.
* This directory proves the unified statement `domino_at_most_three` (`2 ≤ m, n`, at most 3
  missing squares, tilable iff balanced) using a direct two-row insertion lemma and 65
  kernel-checked base tilings (no Hamiltonian path required).
-/

namespace LeanBoard.Gomory

/-- A square of the board, `(row, col)` indexed from `0`. -/
abbrev Square := ℕ × ℕ

/-- The `m × n` rectangular board `{ (r, c) | r < m ∧ c < n }`. -/
def board (m n : ℕ) : Finset Square :=
  Finset.range m ×ˢ Finset.range n

@[simp]
lemma mem_board {m n : ℕ} {p : Square} : p ∈ board m n ↔ p.1 < m ∧ p.2 < n := by
  simp [board]

/-- A domino: two orthogonally adjacent squares (horizontal or vertical). -/
def IsDomino (D : Finset Square) : Prop :=
  ∃ r c : ℕ, D = {(r, c), (r, c + 1)} ∨ D = {(r, c), (r + 1, c)}

lemma isDomino_card {D : Finset Square} (hD : IsDomino D) : D.card = 2 := by
  rcases hD with ⟨r, c, h | h⟩ <;> subst h <;>
    simp [Finset.card_insert_of_notMem, Prod.mk.injEq]

/-- A domino tiling of a finite region `R`: dominoes that are pairwise disjoint and cover `R`. -/
def IsDominoTiling (R : Finset Square) (T : Finset (Finset Square)) : Prop :=
  (∀ D ∈ T, IsDomino D) ∧ (T : Set (Finset Square)).PairwiseDisjoint id ∧ T.biUnion id = R

/-- A region `R` can be tiled by dominoes. -/
def DominoTileable (R : Finset Square) : Prop :=
  ∃ T, IsDominoTiling R T

/-- A region `R` is balanced if it contains equally many dark (`r + c` even) and light squares. -/
def Balanced (R : Finset Square) : Prop :=
  (R.filter fun p => Even (p.1 + p.2)).card = (R.filter fun p => ¬ Even (p.1 + p.2)).card

lemma isDominoTiling_iff_existsUnique {R : Finset Square} {T : Finset (Finset Square)} :
    IsDominoTiling R T ↔
      (∀ D ∈ T, IsDomino D) ∧ (∀ D ∈ T, D ⊆ R) ∧ (∀ p ∈ R, ∃! D, D ∈ T ∧ p ∈ D) := by
  constructor
  · rintro ⟨hdom, hdisj, hcover⟩
    refine ⟨hdom, fun D hD p hp => hcover ▸ Finset.mem_biUnion.2 ⟨D, hD, hp⟩, fun p hp => ?_⟩
    rw [← hcover] at hp
    rcases Finset.mem_biUnion.1 hp with ⟨D, hD, hpD⟩
    refine ⟨D, ⟨hD, hpD⟩, ?_⟩
    rintro D' ⟨hD', hpD'⟩
    by_contra hne
    have hd := hdisj hD' hD hne
    dsimp only [Function.onFun, id_eq] at hd
    exact Finset.disjoint_left.1 hd hpD' hpD
  · rintro ⟨hdom, hsub, huniq⟩
    refine ⟨hdom, ?_, ?_⟩
    · intro D₁ hD₁ D₂ hD₂ hne
      dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hne ((huniq p (hsub D₁ hD₁ hp₁)).unique ⟨hD₁, hp₁⟩ ⟨hD₂, hp₂⟩)
    · ext p
      simp only [Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨D, hD, hp⟩; exact hsub D hD hp
      · intro hp; exact (huniq p hp).exists

/-! ## Colour-balance necessity -/

lemma isDomino_balanced {D : Finset Square} (hD : IsDomino D) :
    (D.filter fun p => Even (p.1 + p.2)).card = 1 ∧
    (D.filter fun p => ¬ Even (p.1 + p.2)).card = 1 := by
  rcases hD with ⟨r, c, h | h⟩ <;> subst h
  · have h1 : Even (r + (c + 1)) ↔ ¬ Even (r + c) := by
      rw [show r + (c + 1) = (r + c) + 1 by omega, Nat.even_add_one]
    by_cases he : Even (r + c) <;>
      simp only [Finset.filter_insert, Finset.filter_singleton, h1, he, not_true_eq_false,
        not_false_eq_true, ↓reduceIte, Finset.card_singleton, Finset.card_insert_of_notMem,
        Finset.notMem_empty, Finset.card_empty, and_true]
  · have h1 : Even (r + 1 + c) ↔ ¬ Even (r + c) := by
      rw [show r + 1 + c = (r + c) + 1 by omega, Nat.even_add_one]
    by_cases he : Even (r + c) <;>
      simp only [Finset.filter_insert, Finset.filter_singleton, h1, he, not_true_eq_false,
        not_false_eq_true, ↓reduceIte, Finset.card_singleton, Finset.card_insert_of_notMem,
        Finset.notMem_empty, Finset.card_empty, and_true]

/-- Every domino-tileable region has as many dark as light squares. -/
theorem balanced_of_dominoTileable {R : Finset Square} (h : DominoTileable R) : Balanced R := by
  obtain ⟨T, hdom, hdisj, hcover⟩ := h
  unfold Balanced
  have hsum : ∀ (P : Square → Prop) [DecidablePred P],
      (R.filter P).card = ∑ D ∈ T, (D.filter P).card := fun P _ => by
    rw [← hcover, Finset.filter_biUnion, Finset.card_biUnion]
    · simp only [id_eq]
    · intro D₁ hD₁ D₂ hD₂ hne
      have hd := hdisj hD₁ hD₂ hne
      dsimp only [Function.onFun, id_eq] at hd
      exact hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hsum (fun p => Even (p.1 + p.2)), hsum (fun p => ¬ Even (p.1 + p.2))]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hb := isDomino_balanced (hdom D hD)
  rw [hb.1, hb.2]

/-! ## Symmetries (swap, flipR, flipC) -/

private lemma dominoTileable_map {R : Finset Square} (f : Square → Square)
    (hinj : Set.InjOn f R) (hdom : ∀ D, IsDomino D → D ⊆ R → IsDomino (D.image f))
    (h : DominoTileable R) : DominoTileable (R.image f) := by
  obtain ⟨T, hT⟩ := h
  rw [isDominoTiling_iff_existsUnique] at hT
  refine ⟨T.image (Finset.image f), isDominoTiling_iff_existsUnique.2 ⟨?_, ?_, ?_⟩⟩
  · rintro D' hD'
    rcases Finset.mem_image.1 hD' with ⟨D, hD, rfl⟩
    exact hdom D (hT.1 D hD) (hT.2.1 D hD)
  · rintro D' hD' q hq
    rcases Finset.mem_image.1 hD' with ⟨D, hD, rfl⟩
    rcases Finset.mem_image.1 hq with ⟨p, hp, rfl⟩
    exact Finset.mem_image_of_mem f (hT.2.1 D hD hp)
  · intro q hq
    rcases Finset.mem_image.1 hq with ⟨p, hp, rfl⟩
    obtain ⟨D, ⟨hDT, hpD⟩, huniq⟩ := hT.2.2 p hp
    refine ⟨D.image f, ⟨Finset.mem_image_of_mem _ hDT, Finset.mem_image_of_mem f hpD⟩, ?_⟩
    rintro D' ⟨hD'T, hfpD'⟩
    rcases Finset.mem_image.1 hD'T with ⟨D₁, hD₁T, rfl⟩
    rcases Finset.mem_image.1 hfpD' with ⟨p₁, hp₁D₁, heq⟩
    have hp₁R := hT.2.1 D₁ hD₁T hp₁D₁
    have := hinj hp₁R hp heq
    subst this
    rw [huniq D₁ ⟨hD₁T, hp₁D₁⟩]

lemma isDomino_swap {D : Finset Square} (hD : IsDomino D) : IsDomino (D.image Prod.swap) := by
  rcases hD with ⟨r, c, h | h⟩ <;> subst h
  · exact ⟨c, r, Or.inr (by ext ⟨x, y⟩; simp [Prod.mk.injEq])⟩
  · exact ⟨c, r, Or.inl (by ext ⟨x, y⟩; simp [Prod.mk.injEq])⟩

lemma isDomino_flipR {m : ℕ} {D : Finset Square} (hD : IsDomino D)
    (hb : ∀ p ∈ D, p.1 < m) : IsDomino (D.image fun p => (m - 1 - p.1, p.2)) := by
  rcases hD with ⟨r, c, h | h⟩ <;> subst h
  · have hr : r < m := hb (r, c) (by simp)
    exact ⟨m - 1 - r, c, Or.inl (by ext ⟨x, y⟩; simp [Prod.mk.injEq])⟩
  · have hr : r + 1 < m := hb (r + 1, c) (by simp)
    exact ⟨m - 2 - r, c, Or.inr (by ext ⟨x, y⟩; simp [Prod.mk.injEq]; omega)⟩

lemma isDomino_flipC {n : ℕ} {D : Finset Square} (hD : IsDomino D)
    (hb : ∀ p ∈ D, p.2 < n) : IsDomino (D.image fun p => (p.1, n - 1 - p.2)) := by
  rcases hD with ⟨r, c, h | h⟩ <;> subst h
  · have hc : c + 1 < n := hb (r, c + 1) (by simp)
    exact ⟨r, n - 2 - c, Or.inl (by ext ⟨x, y⟩; simp [Prod.mk.injEq]; omega)⟩
  · have hc : c < n := hb (r, c) (by simp)
    exact ⟨r, n - 1 - c, Or.inr (by ext ⟨x, y⟩; simp [Prod.mk.injEq])⟩

theorem board_sdiff_swap (m n : ℕ) (S : Finset Square) :
    (board m n \ S).image Prod.swap = board n m \ S.image Prod.swap := by
  ext ⟨x, y⟩
  simp only [Finset.mem_image, Finset.mem_sdiff, mem_board, Prod.swap, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨r, c⟩, ⟨⟨hr, hc⟩, hns⟩, h1, h2⟩
    subst h1; subst h2
    refine ⟨⟨hc, hr⟩, ?_⟩
    rintro ⟨⟨r', c'⟩, hmem, e1, e2⟩
    exact hns (by convert hmem using 1; exact Prod.ext e2.symm e1.symm)
  · rintro ⟨⟨hx, hy⟩, hns⟩
    refine ⟨(y, x), ⟨⟨hy, hx⟩, ?_⟩, rfl, rfl⟩
    intro hmem
    exact hns ⟨(y, x), hmem, rfl, rfl⟩

theorem dominoTileable_swap {m n : ℕ} {S : Finset Square}
    (h : DominoTileable (board n m \ S.image Prod.swap)) :
    DominoTileable (board m n \ S) := by
  have hm := dominoTileable_map Prod.swap (fun _ _ _ _ he => Prod.swap_injective he)
    (fun D hD _ => isDomino_swap hD) h
  rw [board_sdiff_swap] at hm
  have himg : (S.image Prod.swap).image Prod.swap = S := by
    ext ⟨x, y⟩; simp [Prod.swap]
  rwa [himg] at hm

/-- Reflection of rows preserves domino-tilability (for `S ⊆ board m n`). -/
theorem dominoTileable_flipR {m n : ℕ} {S : Finset Square} (hS : S ⊆ board m n)
    (h : DominoTileable (board m n \ S.image fun p => (m - 1 - p.1, p.2))) :
    DominoTileable (board m n \ S) := by
  let f : Square → Square := fun p => (m - 1 - p.1, p.2)
  have hf_inv : ∀ p ∈ board m n, f (f p) = p := fun ⟨r, c⟩ hp => by
    have := (mem_board.1 hp).1; dsimp [f]; exact Prod.ext (by omega) rfl
  have himg : (board m n \ S.image f).image f = board m n \ S := by
    ext ⟨x, y⟩
    constructor
    · intro hmem
      rcases Finset.mem_image.1 hmem with ⟨⟨r, c⟩, hrc, heq⟩
      rcases Finset.mem_sdiff.1 hrc with ⟨hrb, hns⟩
      rcases mem_board.1 hrb with ⟨hr, hc⟩
      simp only [f, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      refine Finset.mem_sdiff.2 ⟨mem_board.2 ⟨by omega, hc⟩, fun hm => hns ?_⟩
      exact Finset.mem_image.2 ⟨(m - 1 - r, c), hm, Prod.ext (by dsimp [f]; omega) rfl⟩
    · intro hmem
      rcases Finset.mem_sdiff.1 hmem with ⟨hxb, hns⟩
      rcases mem_board.1 hxb with ⟨hx, hy⟩
      refine Finset.mem_image.2 ⟨(m - 1 - x, y), Finset.mem_sdiff.2 ⟨mem_board.2 ⟨by omega, hy⟩, ?_⟩,
        Prod.ext (by dsimp [f]; omega) rfl⟩
      intro hmemS
      rcases Finset.mem_image.1 hmemS with ⟨⟨r', c'⟩, hm, heq⟩
      have hr' := (mem_board.1 (hS hm)).1
      simp only [f, Prod.mk.injEq] at heq
      have hq : (r', c') = (x, y) := Prod.ext (by omega) heq.2
      exact hns (hq ▸ hm)
  have hinj : Set.InjOn f ((board m n \ S.image f : Finset Square) : Set Square) := by
    intro p₁ h₁ p₂ h₂ heq
    have hr₁ := (mem_board.1 (Finset.mem_sdiff.1 (Finset.mem_coe.1 h₁)).1).1
    have hr₂ := (mem_board.1 (Finset.mem_sdiff.1 (Finset.mem_coe.1 h₂)).1).1
    simp only [f, Prod.mk.injEq] at heq
    exact Prod.ext (by omega) heq.2
  have hm := dominoTileable_map f hinj
    (fun D hD hsub => isDomino_flipR hD fun p hp => (mem_board.1 (Finset.mem_sdiff.1 (hsub hp)).1).1) h
  rwa [himg] at hm

/-- Reflection of columns preserves domino-tilability (for `S ⊆ board m n`). -/
theorem dominoTileable_flipC {m n : ℕ} {S : Finset Square} (hS : S ⊆ board m n)
    (h : DominoTileable (board m n \ S.image fun p => (p.1, n - 1 - p.2))) :
    DominoTileable (board m n \ S) := by
  have hS' : S.image Prod.swap ⊆ board n m := by
    intro q hq
    rcases Finset.mem_image.1 hq with ⟨⟨r, c⟩, hm, rfl⟩
    have := mem_board.1 (hS hm)
    exact mem_board.2 ⟨this.2, this.1⟩
  refine dominoTileable_swap (dominoTileable_flipR hS' ?_)
  have heq : (S.image Prod.swap).image (fun p => (n - 1 - p.1, p.2)) =
      (S.image (fun p => (p.1, n - 1 - p.2))).image Prod.swap := by
    ext ⟨x, y⟩; simp [Prod.swap]
  rw [heq]
  have := dominoTileable_map Prod.swap (fun _ _ _ _ he => Prod.swap_injective he)
    (fun D hD _ => isDomino_swap hD) h
  rwa [board_sdiff_swap] at this

lemma balanced_swap {m n : ℕ} {S : Finset Square} (h : Balanced (board m n \ S)) :
    Balanced (board n m \ S.image Prod.swap) := by
  rw [← board_sdiff_swap]
  unfold Balanced at h ⊢
  have heq : ∀ (P : Square → Prop) [DecidablePred P],
      (∀ p, P p.swap ↔ P p) →
      (((board m n \ S).image Prod.swap).filter P).card = ((board m n \ S).filter P).card := by
    intro P _ hP
    refine Finset.card_bij (fun q _ => q.swap) (fun q hq => ?_) (fun q₁ _ q₂ _ he => Prod.swap_injective he)
      (fun p hp => ⟨p.swap, ?_, by simp⟩)
    · rcases Finset.mem_filter.1 hq with ⟨hmem, hp⟩
      rcases Finset.mem_image.1 hmem with ⟨p, hpm, rfl⟩
      exact Finset.mem_filter.2 ⟨hpm, (hP p).1 hp⟩
    · rcases Finset.mem_filter.1 hp with ⟨hpm, hpp⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hpm, (hP p).2 hpp⟩
  rw [heq _ (fun p => by simp [Prod.swap, add_comm]),
      heq _ (fun p => by simp [Prod.swap, add_comm])]
  exact h

/-! ## Two-row and two-column insertion -/

/-- Lift a row coordinate by `2` for rows `≥ k`, leaving rows `< k` unchanged. -/
def liftRow (k : ℕ) (p : Square) : Square :=
  (if p.1 < k then p.1 else p.1 + 2, p.2)

lemma liftRow_injective (k : ℕ) : Function.Injective (liftRow k) := by
  rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
  simp only [liftRow, Prod.mk.injEq] at h
  exact Prod.ext (by split_ifs at h <;> omega) h.2

lemma liftRow_even (k : ℕ) (p : Square) :
    Even ((liftRow k p).1 + (liftRow k p).2) ↔ Even (p.1 + p.2) := by
  unfold liftRow
  split_ifs
  · rfl
  · rw [show p.1 + 2 + p.2 = (p.1 + p.2) + 2 by omega, Nat.even_add]
    simp

/-- **Two-row insertion lemma.** Inserting two full rows at any index `k ≤ m` preserves
domino-tilability: each vertical domino crossing the cut splits into two vertical dominoes,
and every remaining column gets one new vertical domino `{(k, c), (k + 1, c)}`. -/
theorem insert_two_rows {m n k : ℕ} (hk : k ≤ m) {S : Finset Square} (_hS : S ⊆ board m n)
    (h : DominoTileable (board m n \ S)) :
    DominoTileable (board (m + 2) n \ S.image (liftRow k)) := by
  obtain ⟨T, hT⟩ := h
  rw [isDominoTiling_iff_existsUnique] at hT
  obtain ⟨hdom, hsub, huniq⟩ := hT
  classical
  let isCross : Finset Square → Prop := fun D => 0 < k ∧ ∃ c, D = {(k - 1, c), (k, c)}
  let lifted : Finset (Finset Square) :=
    (T.filter fun D => ¬ isCross D).image (Finset.image (liftRow k))
  let splitTop : Finset (Finset Square) :=
    (Finset.range n).filter (fun c => 0 < k ∧ {(k - 1, c), (k, c)} ∈ T) |>.image
      (fun c => {(k - 1, c), (k, c)})
  let splitBot : Finset (Finset Square) :=
    (Finset.range n).filter (fun c => 0 < k ∧ {(k - 1, c), (k, c)} ∈ T) |>.image
      (fun c => {(k + 1, c), (k + 2, c)})
  let filled : Finset (Finset Square) :=
    (Finset.range n).filter (fun c => ¬ (0 < k ∧ {(k - 1, c), (k, c)} ∈ T)) |>.image
      (fun c => {(k, c), (k + 1, c)})
  let T' : Finset (Finset Square) := lifted ∪ splitTop ∪ splitBot ∪ filled
  have hnot_cross_dom : ∀ D ∈ T, ¬ isCross D → IsDomino (D.image (liftRow k)) := by
    intro D hDT hnc
    rcases hdom D hDT with ⟨r, c, h | h⟩ <;> subst h
    · refine ⟨if r < k then r else r + 2, c, Or.inl ?_⟩
      ext ⟨x, y⟩; simp [liftRow, Prod.mk.injEq]
    · by_cases hr : r + 1 < k
      · refine ⟨r, c, Or.inr ?_⟩
        ext ⟨x, y⟩; simp [liftRow, Prod.mk.injEq, hr, show r < k by omega]
      · by_cases hrk : r < k
        · exfalso
          apply hnc
          refine ⟨by omega, c, ?_⟩
          have he : r = k - 1 := by omega
          rw [he, show k - 1 + 1 = k by omega]
        · refine ⟨r + 2, c, Or.inr ?_⟩
          ext ⟨x, y⟩; simp [liftRow, Prod.mk.injEq, hrk, show ¬ r + 1 < k by omega]
  have hsub_lift : ∀ p ∈ board m n \ S, liftRow k p ∈ board (m + 2) n \ S.image (liftRow k) := by
    intro p hp
    rcases Finset.mem_sdiff.1 hp with ⟨hpb, hps⟩
    have := mem_board.1 hpb
    refine Finset.mem_sdiff.2 ⟨mem_board.2 ⟨by dsimp [liftRow]; split_ifs <;> omega, this.2⟩, ?_⟩
    intro hmem
    rcases Finset.mem_image.1 hmem with ⟨q, hq, heq⟩
    exact hps ((liftRow_injective k heq) ▸ hq)
  have hnot_hole_row : ∀ r c, (r = k ∨ r = k + 1) → (r, c) ∉ S.image (liftRow k) := by
    intro r c hr hmem
    rcases Finset.mem_image.1 hmem with ⟨⟨r', c'⟩, _, heq⟩
    simp only [liftRow, Prod.mk.injEq] at heq
    split_ifs at heq <;> omega
  have hdom_T' : ∀ D ∈ T', IsDomino D := by
    intro D hD
    simp only [T', Finset.mem_union] at hD
    rcases hD with ((hD | hD) | hD) | hD
    · rcases Finset.mem_image.1 hD with ⟨E, hE, rfl⟩
      exact hnot_cross_dom E (Finset.mem_filter.1 hE).1 (Finset.mem_filter.1 hE).2
    · rcases Finset.mem_image.1 hD with ⟨c, hc, rfl⟩
      have hkpos : 0 < k := (Finset.mem_filter.1 hc).2.1
      exact ⟨k - 1, c, Or.inr (by rw [show k - 1 + 1 = k by omega])⟩
    · rcases Finset.mem_image.1 hD with ⟨c, _, rfl⟩
      exact ⟨k + 1, c, Or.inr rfl⟩
    · rcases Finset.mem_image.1 hD with ⟨c, _, rfl⟩
      exact ⟨k, c, Or.inr rfl⟩
  have hsub_T' : ∀ D ∈ T', D ⊆ board (m + 2) n \ S.image (liftRow k) := by
    intro D hD x hx
    simp only [T', Finset.mem_union] at hD
    rcases hD with ((hD | hD) | hD) | hD
    · rcases Finset.mem_image.1 hD with ⟨E, hE, rfl⟩
      rcases Finset.mem_image.1 hx with ⟨p, hpE, rfl⟩
      exact hsub_lift p (hsub E (Finset.mem_filter.1 hE).1 hpE)
    · rcases Finset.mem_image.1 hD with ⟨c, hc, rfl⟩
      rcases Finset.mem_filter.1 hc with ⟨hcr, hkpos, hmemT⟩
      have hc_lt : c < n := Finset.mem_range.1 hcr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have := hsub _ hmemT (show (k - 1, c) ∈ _ by simp)
        simpa [liftRow, show k - 1 < k by omega] using hsub_lift (k - 1, c) this
      · refine Finset.mem_sdiff.2 ⟨mem_board.2 ⟨by omega, hc_lt⟩, hnot_hole_row k c (Or.inl rfl)⟩
    · rcases Finset.mem_image.1 hD with ⟨c, hc, rfl⟩
      rcases Finset.mem_filter.1 hc with ⟨hcr, hkpos, hmemT⟩
      have hc_lt : c < n := Finset.mem_range.1 hcr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · refine Finset.mem_sdiff.2 ⟨mem_board.2 ⟨by omega, hc_lt⟩, hnot_hole_row (k + 1) c (Or.inr rfl)⟩
      · have := hsub _ hmemT (show (k, c) ∈ _ by simp)
        simpa [liftRow] using hsub_lift (k, c) this
    · rcases Finset.mem_image.1 hD with ⟨c, hc, rfl⟩
      have hc_lt : c < n := Finset.mem_range.1 (Finset.mem_filter.1 hc).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · refine Finset.mem_sdiff.2 ⟨mem_board.2 ⟨by omega, hc_lt⟩, hnot_hole_row k c (Or.inl rfl)⟩
      · refine Finset.mem_sdiff.2 ⟨mem_board.2 ⟨by omega, hc_lt⟩, hnot_hole_row (k + 1) c (Or.inr rfl)⟩
  -- Helper: characterise membership of `(x, y)` in each of the 4 tile families
  have mem_lifted : ∀ x y E, E ∈ T → ¬ isCross E → (x, y) ∈ E.image (liftRow k) →
      x ≠ k ∧ x ≠ k + 1 ∧ (if x < k then (x, y) else (x - 2, y)) ∈ E := by
    rintro x y E _ _ hmem
    rcases Finset.mem_image.1 hmem with ⟨⟨r, c⟩, hrE, heq⟩
    simp only [liftRow, Prod.mk.injEq] at heq
    split_ifs at heq with hrk
    · rcases heq with ⟨rfl, rfl⟩
      exact ⟨by omega, by omega, by simp [hrk, hrE]⟩
    · rcases heq with ⟨rfl, rfl⟩
      exact ⟨by omega, by omega, by simp [show ¬ r + 2 < k by omega, hrE]⟩
  have huniq_T' : ∀ p ∈ board (m + 2) n \ S.image (liftRow k), ∃! D, D ∈ T' ∧ p ∈ D := by
    rintro ⟨x, y⟩ hp
    rcases Finset.mem_sdiff.1 hp with ⟨hpb, hps⟩
    rcases mem_board.1 hpb with ⟨hx, hy⟩
    by_cases hmid : x = k ∨ x = k + 1
    · -- Middle rows `k` and `k + 1`: owned by `splitTop`/`splitBot` if column crosses, else `filled`.
      by_cases hcross : 0 < k ∧ {(k - 1, y), (k, y)} ∈ T
      · rcases hmid with hx_eq | hx_eq
        · subst x
          refine ⟨{(k - 1, y), (k, y)}, ⟨?_, by simp⟩, ?_⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_range.2 hy, hcross⟩, rfl⟩)))
          · rintro D ⟨hDT, hmemD⟩
            simp only [T', Finset.mem_union] at hDT
            rcases hDT with ((hD | hD) | hD) | hD
            · rcases Finset.mem_image.1 hD with ⟨E, hE, rfl⟩
              exact absurd rfl (mem_lifted k y E (Finset.mem_filter.1 hE).1 (Finset.mem_filter.1 hE).2 hmemD).1
            · rcases Finset.mem_image.1 hD with ⟨c, _, rfl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemD
              rcases hmemD with ⟨h1, _⟩ | ⟨_, h2⟩
              · have := hcross.1; omega
              · subst h2; rfl
            · rcases Finset.mem_image.1 hD with ⟨c, _, rfl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemD
              omega
            · rcases Finset.mem_image.1 hD with ⟨c, hc, rfl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemD
              rcases hmemD with ⟨_, h2⟩ | ⟨h1, _⟩
              · subst h2; exact absurd hcross (Finset.mem_filter.1 hc).2
              · omega
        · subst x
          refine ⟨{(k + 1, y), (k + 2, y)}, ⟨?_, by simp⟩, ?_⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_range.2 hy, hcross⟩, rfl⟩))
          · rintro D ⟨hDT, hmemD⟩
            simp only [T', Finset.mem_union] at hDT
            rcases hDT with ((hD | hD) | hD) | hD
            · rcases Finset.mem_image.1 hD with ⟨E, hE, rfl⟩
              exact absurd rfl (mem_lifted (k + 1) y E (Finset.mem_filter.1 hE).1 (Finset.mem_filter.1 hE).2 hmemD).2.1
            · rcases Finset.mem_image.1 hD with ⟨c, _, rfl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemD
              omega
            · rcases Finset.mem_image.1 hD with ⟨c, _, rfl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemD
              rcases hmemD with ⟨_, h2⟩ | ⟨h1, _⟩
              · subst h2; rfl
              · omega
            · rcases Finset.mem_image.1 hD with ⟨c, hc, rfl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemD
              rcases hmemD with ⟨h1, _⟩ | ⟨_, h2⟩
              · omega
              · subst h2; exact absurd hcross (Finset.mem_filter.1 hc).2
      · refine ⟨{(k, y), (k + 1, y)}, ⟨?_, by rcases hmid with hx_eq | hx_eq <;> (subst x; simp)⟩, ?_⟩
        · exact Finset.mem_union_right _
            (Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_range.2 hy, hcross⟩, rfl⟩)
        · rintro D ⟨hDT, hmemD⟩
          simp only [T', Finset.mem_union] at hDT
          rcases hDT with ((hD | hD) | hD) | hD
          · rcases Finset.mem_image.1 hD with ⟨E, hE, rfl⟩
            have hm := mem_lifted x y E (Finset.mem_filter.1 hE).1 (Finset.mem_filter.1 hE).2 hmemD
            rcases hmid with hx_eq | hx_eq
            · subst x; exact absurd rfl hm.1
            · subst x; exact absurd rfl hm.2.1
          · rcases Finset.mem_image.1 hD with ⟨c, hc, rfl⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemD
            rcases hmid with hx_eq | hx_eq
            · subst x
              rcases hmemD with ⟨h1, _⟩ | ⟨_, h2⟩
              · have := (Finset.mem_filter.1 hc).2.1; omega
              · subst h2; exact absurd (Finset.mem_filter.1 hc).2 hcross
            · subst x; omega
          · rcases Finset.mem_image.1 hD with ⟨c, hc, rfl⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemD
            rcases hmid with hx_eq | hx_eq
            · subst x; omega
            · subst x
              rcases hmemD with ⟨_, h2⟩ | ⟨h1, _⟩
              · subst h2; exact absurd (Finset.mem_filter.1 hc).2 hcross
              · omega
          · rcases Finset.mem_image.1 hD with ⟨c, _, rfl⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemD
            rcases hmid with hx_eq | hx_eq
            · subst x; rcases hmemD with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [subst h2; omega]; rfl
            · subst x; rcases hmemD with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [omega; subst h2]; rfl
    · -- Outer rows: `x < k` or `x ≥ k + 2`. Preimage `q` lies in `board m n \ S`.
      push Not at hmid
      let q : Square := if x < k then (x, y) else (x - 2, y)
      have hlift_q : liftRow k q = (x, y) := by
        by_cases hxk : x < k
        · simp [liftRow, q, hxk]
        · simp [liftRow, q, hxk, show ¬ x - 2 < k by omega]
          omega
      have hqR : q ∈ board m n \ S := by
        refine Finset.mem_sdiff.2 ⟨mem_board.2 ⟨by dsimp [q]; split_ifs <;> omega, by dsimp [q]; split_ifs <;> exact hy⟩, ?_⟩
        intro hqS
        exact hps (hlift_q ▸ Finset.mem_image_of_mem (liftRow k) hqS)
      obtain ⟨E, ⟨hET, hqE⟩, hEuniq⟩ := huniq q hqR
      by_cases hEc : isCross E
      · rcases hEc with ⟨hkpos, c, rfl⟩
        have hq_mem : q = (k - 1, c) ∨ q = (k, c) := by simpa using hqE
        rcases hq_mem with hq1 | hq2
        · have hx_eq : x = k - 1 := by
            by_cases hxk : x < k <;> simp only [q, hxk, ↓reduceIte, Prod.mk.injEq] at hq1 <;> omega
          have hy_eq : y = c := by dsimp [q] at hq1; split_ifs at hq1 <;> exact congrArg Prod.snd hq1
          subst hy_eq
          refine ⟨{(k - 1, y), (k, y)}, ⟨?_, by simp [hx_eq]⟩, ?_⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_range.2 hy, hkpos, hET⟩, rfl⟩)))
          · rintro D ⟨hDT, hmemD⟩
            simp only [T', Finset.mem_union] at hDT
            rcases hDT with ((hD | hD) | hD) | hD
            · rcases Finset.mem_image.1 hD with ⟨E', hE', rfl⟩
              have hm := mem_lifted x y E' (Finset.mem_filter.1 hE').1 (Finset.mem_filter.1 hE').2 hmemD
              have heqE := hEuniq E' ⟨(Finset.mem_filter.1 hE').1, by simpa [q] using hm.2.2⟩
              exact absurd ⟨hkpos, y, heqE ▸ rfl⟩ (Finset.mem_filter.1 hE').2
            · rcases Finset.mem_image.1 hD with ⟨c', _, rfl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemD
              rcases hmemD with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [subst h2; omega]; rfl
            · rcases Finset.mem_image.1 hD with ⟨c', _, rfl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemD
              omega
            · rcases Finset.mem_image.1 hD with ⟨c', _, rfl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemD
              omega
        · have hx_eq : x = k + 2 := by
            by_cases hxk : x < k <;> simp only [q, hxk, ↓reduceIte, Prod.mk.injEq] at hq2 <;> omega
          have hy_eq : y = c := by dsimp [q] at hq2; split_ifs at hq2 <;> exact congrArg Prod.snd hq2
          subst hy_eq
          refine ⟨{(k + 1, y), (k + 2, y)}, ⟨?_, by simp [hx_eq]⟩, ?_⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_range.2 hy, hkpos, hET⟩, rfl⟩))
          · rintro D ⟨hDT, hmemD⟩
            simp only [T', Finset.mem_union] at hDT
            rcases hDT with ((hD | hD) | hD) | hD
            · rcases Finset.mem_image.1 hD with ⟨E', hE', rfl⟩
              have hm := mem_lifted x y E' (Finset.mem_filter.1 hE').1 (Finset.mem_filter.1 hE').2 hmemD
              have heqE := hEuniq E' ⟨(Finset.mem_filter.1 hE').1, by simpa [q] using hm.2.2⟩
              exact absurd ⟨hkpos, y, heqE ▸ rfl⟩ (Finset.mem_filter.1 hE').2
            · rcases Finset.mem_image.1 hD with ⟨c', _, rfl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemD
              omega
            · rcases Finset.mem_image.1 hD with ⟨c', _, rfl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemD
              rcases hmemD with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [omega; subst h2]; rfl
            · rcases Finset.mem_image.1 hD with ⟨c', _, rfl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemD
              omega
      · refine ⟨E.image (liftRow k), ⟨?_, hlift_q ▸ Finset.mem_image_of_mem (liftRow k) hqE⟩, ?_⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨E, Finset.mem_filter.2 ⟨hET, hEc⟩, rfl⟩)))
        · rintro D ⟨hDT, hmemD⟩
          simp only [T', Finset.mem_union] at hDT
          rcases hDT with ((hD | hD) | hD) | hD
          · rcases Finset.mem_image.1 hD with ⟨E', hE', rfl⟩
            have hm := mem_lifted x y E' (Finset.mem_filter.1 hE').1 (Finset.mem_filter.1 hE').2 hmemD
            have heqE := hEuniq E' ⟨(Finset.mem_filter.1 hE').1, by simpa [q] using hm.2.2⟩
            rw [heqE]
          · rcases Finset.mem_image.1 hD with ⟨c, hc, rfl⟩
            rcases Finset.mem_filter.1 hc with ⟨_, hkpos, hmemT⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemD
            rcases hmemD with ⟨h1, h2⟩ | ⟨h1, _⟩
            · subst x; subst y
              have hq_eq : q = (k - 1, c) := by dsimp [q]; rw [ite_eq_left (by omega)]
              have := hEuniq {(k - 1, c), (k, c)} ⟨hmemT, by simp [hq_eq]⟩
              exact absurd ⟨hkpos, c, this.symm⟩ hEc
            · exact absurd h1 hmid.1
          · rcases Finset.mem_image.1 hD with ⟨c, hc, rfl⟩
            rcases Finset.mem_filter.1 hc with ⟨_, hkpos, hmemT⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemD
            rcases hmemD with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact absurd h1 hmid.2
            · subst x; subst y
              have hq_eq : q = (k, c) := by dsimp [q]; rw [ite_eq_right (by omega)]; exact Prod.ext (by omega) rfl
              have := hEuniq {(k - 1, c), (k, c)} ⟨hmemT, by simp [hq_eq]⟩
              exact absurd ⟨hkpos, c, this.symm⟩ hEc
          · rcases Finset.mem_image.1 hD with ⟨c, _, rfl⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemD
            rcases hmemD with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 hmid.1
            · exact absurd h1 hmid.2
  exact ⟨T', isDominoTiling_iff_existsUnique.2 ⟨hdom_T', hsub_T', huniq_T'⟩⟩

/-- Lift a column coordinate by `2` for columns `≥ k`, leaving columns `< k` unchanged. -/
def liftCol (k : ℕ) (p : Square) : Square :=
  (p.1, if p.2 < k then p.2 else p.2 + 2)

/-- **Two-column insertion lemma** (transpose of `insert_two_rows`). -/
theorem insert_two_cols {m n k : ℕ} (hk : k ≤ n) {S : Finset Square} (hS : S ⊆ board m n)
    (h : DominoTileable (board m n \ S)) :
    DominoTileable (board m (n + 2) \ S.image (liftCol k)) := by
  have hS' : S.image Prod.swap ⊆ board n m := by
    intro q hq
    rcases Finset.mem_image.1 hq with ⟨⟨r, c⟩, hm, rfl⟩
    have := mem_board.1 (hS hm)
    exact mem_board.2 ⟨this.2, this.1⟩
  have ht : DominoTileable (board n m \ S.image Prod.swap) := by
    have := dominoTileable_map Prod.swap (fun _ _ _ _ he => Prod.swap_injective he)
      (fun D hD _ => isDomino_swap hD) h
    rwa [board_sdiff_swap] at this
  have hins := insert_two_rows hk hS' ht
  refine dominoTileable_swap ?_
  have heq : (S.image (liftCol k)).image Prod.swap = (S.image Prod.swap).image (liftRow k) := by
    ext ⟨x, y⟩; simp [liftCol, liftRow, Prod.swap]
  rwa [heq]

/-- Inserting two full rows preserves balance. -/
theorem balanced_insert_two_rows {m n k : ℕ} (hk : k ≤ m) {S : Finset Square} (_hS : S ⊆ board m n) :
    Balanced (board (m + 2) n \ S.image (liftRow k)) ↔ Balanced (board m n \ S) := by
  let strip : Finset Square := (({k, k + 1} : Finset ℕ) ×ˢ Finset.range n)
  have hpart : board (m + 2) n \ S.image (liftRow k) =
      (board m n \ S).image (liftRow k) ∪ strip := by
    ext ⟨x, y⟩
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, mem_board, strip,
      Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range]
    constructor
    · rintro ⟨⟨hx, hy⟩, hns⟩
      by_cases hmid : x = k ∨ x = k + 1
      · exact Or.inr ⟨hmid, hy⟩
      · left
        push Not at hmid
        refine ⟨if x < k then (x, y) else (x - 2, y), ⟨⟨by split_ifs <;> omega, by split_ifs <;> exact hy⟩, ?_⟩, ?_⟩
        · intro hm
          apply hns
          refine ⟨if x < k then (x, y) else (x - 2, y), hm, ?_⟩
          by_cases hxk : x < k
          · simp [liftRow, hxk]
          · simp [liftRow, hxk, show ¬ x - 2 < k by omega]; omega
        · by_cases hxk : x < k
          · simp [liftRow, hxk]
          · simp [liftRow, hxk, show ¬ x - 2 < k by omega]; omega
    · rintro (⟨⟨r, c⟩, ⟨⟨hr, hc⟩, hns⟩, heq⟩ | ⟨hmid, hy⟩)
      · simp only [liftRow, Prod.mk.injEq] at heq
        split_ifs at heq with hrk <;> rcases heq with ⟨rfl, rfl⟩
        · refine ⟨⟨by omega, hc⟩, ?_⟩
          rintro ⟨q, hq, hqe⟩
          have hql : liftRow k (r, c) = (r, c) := by simp [liftRow, hrk]
          exact hns (liftRow_injective k (hqe.trans hql.symm) ▸ hq)
        · refine ⟨⟨by omega, hc⟩, ?_⟩
          rintro ⟨q, hq, hqe⟩
          have hql : liftRow k (r, c) = (r + 2, c) := by simp [liftRow, hrk]
          exact hns (liftRow_injective k (hqe.trans hql.symm) ▸ hq)
      · refine ⟨⟨by omega, hy⟩, ?_⟩
        rintro ⟨⟨r, c⟩, _, heq⟩
        simp only [liftRow, Prod.mk.injEq] at heq
        split_ifs at heq <;> omega
  have hdisj : Disjoint ((board m n \ S).image (liftRow k)) strip := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    rcases Finset.mem_image.1 h1 with ⟨⟨r, c⟩, _, heq⟩
    simp only [liftRow, Prod.mk.injEq] at heq
    have hmid : x = k ∨ x = k + 1 := by
      simpa [strip] using (Finset.mem_product.1 h2).1
    split_ifs at heq <;> omega
  have hstrip_bal : Balanced strip := by
    have : DominoTileable strip := by
      refine ⟨(Finset.range n).image fun c => {(k, c), (k + 1, c)},
        isDominoTiling_iff_existsUnique.2 ⟨?_, ?_, ?_⟩⟩
      · rintro D hD
        rcases Finset.mem_image.1 hD with ⟨c, _, rfl⟩
        exact ⟨k, c, Or.inr rfl⟩
      · rintro D hD ⟨x, y⟩ hx
        rcases Finset.mem_image.1 hD with ⟨c, hc, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx
        have := Finset.mem_range.1 hc
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [strip, this]
      · rintro ⟨x, y⟩ hp
        have h1 : x = k ∨ x = k + 1 := by simpa [strip] using (Finset.mem_product.1 hp).1
        have h2 : y < n := Finset.mem_range.1 (Finset.mem_product.1 hp).2
        refine ⟨{(k, y), (k + 1, y)}, ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 h2), by rcases h1 with rfl | rfl <;> simp⟩, ?_⟩
        rintro D ⟨hDT, hxD⟩
        rcases Finset.mem_image.1 hDT with ⟨c, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxD
        rcases h1 with rfl | rfl
        · rcases hxD with ⟨_, h⟩ | ⟨h, _⟩ <;> [subst h; omega]; rfl
        · rcases hxD with ⟨h, _⟩ | ⟨_, h⟩ <;> [omega; subst h]; rfl
    exact balanced_of_dominoTileable this
  have hcard_p : ∀ (P : Square → Prop) [DecidablePred P],
      (∀ p, P (liftRow k p) ↔ P p) →
      ((board (m + 2) n \ S.image (liftRow k)).filter P).card =
        ((board m n \ S).filter P).card + (strip.filter P).card := by
    intro P _ hP
    rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    congr 1
    rw [Finset.filter_image, Finset.card_image_of_injective _ (liftRow_injective k)]
    congr 1
    ext p; simp [hP p]
  unfold Balanced at hstrip_bal ⊢
  rw [hcard_p _ (liftRow_even k), hcard_p _ (fun p => not_congr (liftRow_even k p)), hstrip_bal]
  omega

/-- Deleting two hole-free consecutive columns preserves balance. -/
theorem balanced_insert_two_cols {m n k : ℕ} (hk : k ≤ n) {S : Finset Square} (hS : S ⊆ board m n) :
    Balanced (board m (n + 2) \ S.image (liftCol k)) ↔ Balanced (board m n \ S) := by
  have hS' : S.image Prod.swap ⊆ board n m := by
    intro q hq
    rcases Finset.mem_image.1 hq with ⟨⟨r, c⟩, hm, rfl⟩
    have := mem_board.1 (hS hm)
    exact mem_board.2 ⟨this.2, this.1⟩
  have heq : (S.image (liftCol k)).image Prod.swap = (S.image Prod.swap).image (liftRow k) := by
    ext ⟨x, y⟩; simp [liftCol, liftRow, Prod.swap]
  have h1 : Balanced (board m (n + 2) \ S.image (liftCol k)) ↔
      Balanced (board (n + 2) m \ (S.image Prod.swap).image (liftRow k)) := by
    rw [← heq]
    exact ⟨balanced_swap, fun h => by
      have := balanced_swap h
      have hi : ((S.image (liftCol k)).image Prod.swap).image Prod.swap = S.image (liftCol k) := by
        ext ⟨x, y⟩; simp [Prod.swap]
      rwa [hi] at this⟩
  have h2 : Balanced (board m n \ S) ↔ Balanced (board n m \ S.image Prod.swap) :=
    ⟨balanced_swap, fun h => by
      have := balanced_swap h
      have hi : (S.image Prod.swap).image Prod.swap = S := by
        ext ⟨x, y⟩; simp [Prod.swap]
      rwa [hi] at this⟩
  rw [h1, h2]
  exact balanced_insert_two_rows hk hS'

end LeanBoard.Gomory
