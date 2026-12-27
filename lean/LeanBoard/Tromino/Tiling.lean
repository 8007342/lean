import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Tactic

/-!
# Golomb's L-Tromino Tiling Theorem

Known mathematics: Solomon W. Golomb (1954). An earlier Lean 4 formalization exists in
`tamnd/math3-lean` (15 December 2026), and an Isabelle formalization exists since 2008.
This file does not claim to be the first formalization.

Every `2 ^ n × 2 ^ n` board (for all `n : ℕ`, including `n = 0` via the empty tiling) with any
single square removed can be tiled by L-shaped 3-square trominoes (all four orientations), with
every tile inside the punctured board, no overlaps, and no gaps. Conversely, if an `a × b` board
minus one square can be tiled by L-trominoes, then `3 ∣ (a * b - 1)`.
-/

namespace LeanBoard.Tromino

/-- A square of the board, `(row, col)` indexed from `0`. -/
abbrev Square := ℕ × ℕ

/-- The `a × b` rectangular board `{ (r, c) | r < a ∧ c < b }`. -/
def rect (a b : ℕ) : Finset Square :=
  Finset.range a ×ˢ Finset.range b

@[simp]
lemma mem_rect {a b : ℕ} {p : Square} : p ∈ rect a b ↔ p.1 < a ∧ p.2 < b := by
  simp [rect]

lemma card_rect (a b : ℕ) : (rect a b).card = a * b := by
  simp [rect]

/-- An L-tromino: a `2 × 2` block `{(r, c), (r, c+1), (r+1, c), (r+1, c+1)}` with one corner
removed (all four orientations). -/
def IsLTromino (B : Finset Square) : Prop :=
  ∃ r c : ℕ,
    B = {(r, c + 1), (r + 1, c), (r + 1, c + 1)} ∨
    B = {(r, c), (r + 1, c), (r + 1, c + 1)} ∨
    B = {(r, c), (r, c + 1), (r + 1, c + 1)} ∨
    B = {(r, c), (r, c + 1), (r + 1, c)}

lemma isLTromino_card {B : Finset Square} (hB : IsLTromino B) : B.card = 3 := by
  rcases hB with ⟨r, c, h | h | h | h⟩ <;> subst h <;>
    simp [Finset.card_insert_of_notMem, Prod.mk.injEq]

/-- Shift a square by `(dr, dc)`. -/
def shiftSq (dr dc : ℕ) (p : Square) : Square :=
  (p.1 + dr, p.2 + dc)

lemma shiftSq_injective (dr dc : ℕ) : Function.Injective (shiftSq dr dc) := by
  intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
  simp only [shiftSq, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

/-- Shift a tile by `(dr, dc)`. -/
def shiftTile (dr dc : ℕ) (B : Finset Square) : Finset Square :=
  B.image (shiftSq dr dc)

lemma shiftTile_injective (dr dc : ℕ) : Function.Injective (shiftTile dr dc) :=
  Finset.image_injective (shiftSq_injective dr dc)

lemma isLTromino_shift {B : Finset Square} (dr dc : ℕ) (hB : IsLTromino B) :
    IsLTromino (shiftTile dr dc B) := by
  rcases hB with ⟨r, c, h | h | h | h⟩ <;> subst h
  · refine ⟨r + dr, c + dc, Or.inl ?_⟩
    ext ⟨x, y⟩; simp [shiftTile, shiftSq, Prod.mk.injEq]; omega
  · refine ⟨r + dr, c + dc, Or.inr (Or.inl ?_)⟩
    ext ⟨x, y⟩; simp [shiftTile, shiftSq, Prod.mk.injEq]; omega
  · refine ⟨r + dr, c + dc, Or.inr (Or.inr (Or.inl ?_))⟩
    ext ⟨x, y⟩; simp [shiftTile, shiftSq, Prod.mk.injEq]; omega
  · refine ⟨r + dr, c + dc, Or.inr (Or.inr (Or.inr ?_))⟩
    ext ⟨x, y⟩; simp [shiftTile, shiftSq, Prod.mk.injEq]; omega

/-- `T` is an L-tromino tiling of the `a × b` board with `hole` removed: every tile is an
L-tromino, every square of every tile lies inside `(rect a b).erase hole`, distinct tiles are
disjoint, and the tiles cover `(rect a b).erase hole` exactly. -/
def IsTiling (a b : ℕ) (hole : Square) (T : Finset (Finset Square)) : Prop :=
  (∀ B ∈ T, IsLTromino B) ∧
  (∀ B ∈ T, ∀ p ∈ B, p ∈ (rect a b).erase hole) ∧
  (T : Set (Finset Square)).PairwiseDisjoint id ∧
  T.biUnion id = (rect a b).erase hole

/-- Equivalent `∃!` formulation matching `BarTiling.CanTile`. -/
theorem isTiling_iff_existsUnique {a b : ℕ} {hole : Square} {T : Finset (Finset Square)} :
    IsTiling a b hole T ↔
      (∀ B ∈ T, IsLTromino B) ∧
      (∀ B ∈ T, ∀ p ∈ B, p.1 < a ∧ p.2 < b ∧ p ≠ hole) ∧
      ∀ r < a, ∀ c < b, (r, c) ≠ hole → ∃! B, B ∈ T ∧ (r, c) ∈ B := by
  constructor
  · rintro ⟨hL, hsub, hpd, hcov⟩
    refine ⟨hL, ?_, ?_⟩
    · intro B hB p hp
      have := Finset.mem_erase.1 (hsub B hB p hp)
      have := mem_rect.1 this.2
      exact ⟨this.1, this.2, by exact (Finset.mem_erase.1 (hsub B hB p hp)).1⟩
    · intro r hr c hc hne
      have hmem : (r, c) ∈ T.biUnion id := by
        rw [hcov]
        exact Finset.mem_erase.2 ⟨hne, mem_rect.2 ⟨hr, hc⟩⟩
      obtain ⟨B, hBT, hpB⟩ := Finset.mem_biUnion.1 hmem
      refine ⟨B, ⟨hBT, hpB⟩, ?_⟩
      intro B' ⟨hB'T, hpB'⟩
      by_contra hneB
      exact Finset.disjoint_left.1 (hpd hB'T hBT hneB) hpB' hpB
  · rintro ⟨hL, hsub, huniq⟩
    refine ⟨hL, ?_, ?_, ?_⟩
    · intro B hB p hp
      have ⟨h1, h2, h3⟩ := hsub B hB p hp
      exact Finset.mem_erase.2 ⟨h3, mem_rect.2 ⟨h1, h2⟩⟩
    · intro B₁ h₁ B₂ h₂ hne
      dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have ⟨h1, h2, h3⟩ := hsub B₁ h₁ p hp₁
      obtain ⟨B₀, _, hB₀⟩ := huniq p.1 h1 p.2 h2 h3
      exact hne ((hB₀ B₁ ⟨h₁, hp₁⟩).trans (hB₀ B₂ ⟨h₂, hp₂⟩).symm)
    · ext p
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_erase, mem_rect]
      constructor
      · rintro ⟨B, hB, hp⟩
        have ⟨h1, h2, h3⟩ := hsub B hB p hp
        exact ⟨h3, h1, h2⟩
      · rintro ⟨hne, hr, hc⟩
        obtain ⟨B, ⟨hB, hp⟩, _⟩ := huniq p.1 hr p.2 hc hne
        exact ⟨B, hB, hp⟩

/-- General set-tiling predicate on an arbitrary finite region `S`. -/
def IsTilingOn (S : Finset Square) (T : Finset (Finset Square)) : Prop :=
  (∀ B ∈ T, IsLTromino B) ∧
  (T : Set (Finset Square)).PairwiseDisjoint id ∧
  T.biUnion id = S

lemma isTiling_iff_on {a b : ℕ} {hole : Square} {T : Finset (Finset Square)} :
    IsTiling a b hole T ↔ IsTilingOn ((rect a b).erase hole) T := by
  constructor
  · rintro ⟨hL, _, hpd, hcov⟩
    exact ⟨hL, hpd, hcov⟩
  · rintro ⟨hL, hpd, hcov⟩
    refine ⟨hL, ?_, hpd, hcov⟩
    intro B hB p hp
    rw [← hcov]
    exact Finset.mem_biUnion.2 ⟨B, hB, hp⟩

lemma isTilingOn_shift {S : Finset Square} {T : Finset (Finset Square)}
    (dr dc : ℕ) (h : IsTilingOn S T) :
    IsTilingOn (S.image (shiftSq dr dc)) (T.image (shiftTile dr dc)) := by
  rcases h with ⟨hL, hpd, hcov⟩
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_image.1 hB with ⟨B₀, hB₀, rfl⟩
    exact isLTromino_shift dr dc (hL B₀ hB₀)
  · intro B₁ h₁ B₂ h₂ hne
    rcases Finset.mem_image.1 h₁ with ⟨A₁, hA₁, rfl⟩
    rcases Finset.mem_image.1 h₂ with ⟨A₂, hA₂, rfl⟩
    have hAne : A₁ ≠ A₂ := fun e => hne (congrArg _ e)
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.1 hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.1 hp₂ with ⟨q₂, hq₂, hqeq⟩
    have := shiftSq_injective dr dc hqeq
    subst this
    exact Finset.disjoint_left.1 (hpd hA₁ hA₂ hAne) hq₁ hq₂
  · rw [← hcov]
    ext p
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_image, shiftTile]
    constructor
    · rintro ⟨B, ⟨A, hA, rfl⟩, hp⟩
      rcases Finset.mem_image.1 hp with ⟨q, hq, rfl⟩
      exact ⟨q, ⟨A, hA, hq⟩, rfl⟩
    · rintro ⟨q, ⟨A, hA, hq⟩, rfl⟩
      exact ⟨A.image (shiftSq dr dc), ⟨A, hA, rfl⟩, Finset.mem_image_of_mem _ hq⟩

lemma isTilingOn_union {S₁ S₂ : Finset Square} {T₁ T₂ : Finset (Finset Square)}
    (hdisj : Disjoint S₁ S₂) (h₁ : IsTilingOn S₁ T₁) (h₂ : IsTilingOn S₂ T₂) :
    IsTilingOn (S₁ ∪ S₂) (T₁ ∪ T₂) := by
  rcases h₁ with ⟨hL₁, hpd₁, hcov₁⟩
  rcases h₂ with ⟨hL₂, hpd₂, hcov₂⟩
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_union.1 hB with hB | hB
    · exact hL₁ B hB
    · exact hL₂ B hB
  · intro B₁ hB₁ B₂ hB₂ hne
    rcases Finset.mem_union.1 hB₁ with h₁' | h₁' <;>
      rcases Finset.mem_union.1 hB₂ with h₂' | h₂'
    · exact hpd₁ h₁' h₂' hne
    · dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have hm₁ : p ∈ S₁ := hcov₁ ▸ Finset.mem_biUnion.2 ⟨B₁, h₁', hp₁⟩
      have hm₂ : p ∈ S₂ := hcov₂ ▸ Finset.mem_biUnion.2 ⟨B₂, h₂', hp₂⟩
      exact Finset.disjoint_left.1 hdisj hm₁ hm₂
    · dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have hm₁ : p ∈ S₂ := hcov₂ ▸ Finset.mem_biUnion.2 ⟨B₁, h₁', hp₁⟩
      have hm₂ : p ∈ S₁ := hcov₁ ▸ Finset.mem_biUnion.2 ⟨B₂, h₂', hp₂⟩
      exact Finset.disjoint_left.1 hdisj hm₂ hm₁
    · exact hpd₂ h₁' h₂' hne
  · rw [Finset.union_biUnion, hcov₁, hcov₂]

lemma isTilingOn_singleton {B : Finset Square} (hB : IsLTromino B) :
    IsTilingOn B {B} := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    simp only [Finset.mem_singleton] at hA
    exact hA ▸ hB
  · intro A hA C hC hne
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hA hC
    exact absurd (hA.trans hC.symm) hne
  · simp [Finset.singleton_biUnion]

/-- The shifted `m × m` quadrant anchored at `(dr, dc)`. -/
def quad (dr dc m : ℕ) : Finset Square :=
  (rect m m).image (shiftSq dr dc)

@[simp]
lemma mem_quad {dr dc m : ℕ} {p : Square} :
    p ∈ quad dr dc m ↔ dr ≤ p.1 ∧ p.1 < dr + m ∧ dc ≤ p.2 ∧ p.2 < dc + m := by
  simp only [quad, Finset.mem_image, mem_rect, shiftSq]
  constructor
  · rintro ⟨⟨r, c⟩, ⟨hr, hc⟩, h⟩
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    dsimp at hr hc h1 h2
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(p.1 - dr, p.2 - dc), ⟨by omega, by omega⟩, by ext <;> dsimp <;> omega⟩

lemma quad_erase_eq_image (dr dc m : ℕ) {h : Square} (_hh : h ∈ rect m m) :
    (quad dr dc m).erase (shiftSq dr dc h) = ((rect m m).erase h).image (shiftSq dr dc) := by
  ext p
  simp only [Finset.mem_erase, Finset.mem_image, quad]
  constructor
  · rintro ⟨hne, q, hq, rfl⟩
    exact ⟨q, ⟨fun e => hne (congrArg _ e), hq⟩, rfl⟩
  · rintro ⟨q, ⟨hne, hq⟩, rfl⟩
    exact ⟨fun e => hne (shiftSq_injective dr dc e), q, hq, rfl⟩

/-- Combine four disjoint quadrant tilings with one central L-tromino covering the three inner
corners not equal to the hole quadrant's corner. -/
private lemma combine_quads (m : ℕ) (hm : 1 ≤ m)
    {hole : Square} (hh : hole ∈ rect (2 * m) (2 * m))
    (ih : ∀ {q : Square}, q ∈ rect m m → ∃ T, IsTilingOn ((rect m m).erase q) T) :
    ∃ T, IsTilingOn ((rect (2 * m) (2 * m)).erase hole) T := by
  rcases hole with ⟨hx, hy⟩
  have hm_lt : hx < 2 * m ∧ hy < 2 * m := mem_rect.1 hh
  -- Corner coordinates of the central 2×2 block.
  let c00 : Square := (m - 1, m - 1)
  let c01 : Square := (m - 1, m)
  let c10 : Square := (m, m - 1)
  let c11 : Square := (m, m)
  -- Helper: each shifted quadrant has a tiling with any hole inside it.
  have qtile : ∀ dr dc : ℕ, ∀ p ∈ quad dr dc m, ∃ T, IsTilingOn ((quad dr dc m).erase p) T := by
    intro dr dc p hp
    have hpm := mem_quad.1 hp
    let q : Square := (p.1 - dr, p.2 - dc)
    have hq : q ∈ rect m m := mem_rect.2 ⟨by dsimp [q]; omega, by dsimp [q]; omega⟩
    have hshift : shiftSq dr dc q = p := Prod.ext (by dsimp [shiftSq, q]; omega) (by dsimp [shiftSq, q]; omega)
    obtain ⟨T, hT⟩ := ih hq
    refine ⟨T.image (shiftTile dr dc), ?_⟩
    rw [← hshift, quad_erase_eq_image dr dc m hq]
    exact isTilingOn_shift dr dc hT
  -- Disjointness among the four quadrants.
  have d00_01 : Disjoint (quad 0 0 m) (quad 0 m m) := by
    rw [Finset.disjoint_left]; intro p h1 h2; simp only [mem_quad] at h1 h2; omega
  have d00_10 : Disjoint (quad 0 0 m) (quad m 0 m) := by
    rw [Finset.disjoint_left]; intro p h1 h2; simp only [mem_quad] at h1 h2; omega
  have d00_11 : Disjoint (quad 0 0 m) (quad m m m) := by
    rw [Finset.disjoint_left]; intro p h1 h2; simp only [mem_quad] at h1 h2; omega
  have d01_10 : Disjoint (quad 0 m m) (quad m 0 m) := by
    rw [Finset.disjoint_left]; intro p h1 h2; simp only [mem_quad] at h1 h2; omega
  have d01_11 : Disjoint (quad 0 m m) (quad m m m) := by
    rw [Finset.disjoint_left]; intro p h1 h2; simp only [mem_quad] at h1 h2; omega
  have d10_11 : Disjoint (quad m 0 m) (quad m m m) := by
    rw [Finset.disjoint_left]; intro p h1 h2; simp only [mem_quad] at h1 h2; omega
  have hc00 : c00 ∈ quad 0 0 m := by simp [mem_quad, c00]; omega
  have hc01 : c01 ∈ quad 0 m m := by simp [mem_quad, c01]; omega
  have hc10 : c10 ∈ quad m 0 m := by simp [mem_quad, c10]; omega
  have hc11 : c11 ∈ quad m m m := by simp [mem_quad, c11]; omega
  -- Merge four quadrant tilings plus a central L-tromino.
  have merge : ∀ (p00 p01 p10 p11 : Square) (C : Finset Square),
      p00 ∈ quad 0 0 m → p01 ∈ quad 0 m m → p10 ∈ quad m 0 m → p11 ∈ quad m m m →
      IsLTromino C →
      ((quad 0 0 m).erase p00 ∪ (quad 0 m m).erase p01 ∪
        (quad m 0 m).erase p10 ∪ (quad m m m).erase p11) ∪ C =
        (rect (2 * m) (2 * m)).erase (hx, hy) →
      Disjoint ((quad 0 0 m).erase p00 ∪ (quad 0 m m).erase p01 ∪
        (quad m 0 m).erase p10 ∪ (quad m m m).erase p11) C →
      ∃ T, IsTilingOn ((rect (2 * m) (2 * m)).erase (hx, hy)) T := by
    intro p00 p01 p10 p11 C hp00 hp01 hp10 hp11 hC hEq hDisjC
    obtain ⟨T00, hT00⟩ := qtile 0 0 p00 hp00
    obtain ⟨T01, hT01⟩ := qtile 0 m p01 hp01
    obtain ⟨T10, hT10⟩ := qtile m 0 p10 hp10
    obtain ⟨T11, hT11⟩ := qtile m m p11 hp11
    have h01 := isTilingOn_union
      (d00_01.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hT00 hT01
    have h012 := isTilingOn_union
      (Finset.disjoint_union_left.2
        ⟨d00_10.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _),
         d01_10.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)⟩) h01 hT10
    have h0123 := isTilingOn_union
      (Finset.disjoint_union_left.2
        ⟨Finset.disjoint_union_left.2
          ⟨d00_11.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _),
           d01_11.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)⟩,
         d10_11.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)⟩) h012 hT11
    refine ⟨(T00 ∪ T01 ∪ T10 ∪ T11) ∪ {C}, ?_⟩
    rw [← hEq]
    exact isTilingOn_union hDisjC h0123 (isTilingOn_singleton hC)
  -- Case split on which quadrant contains `(hx, hy)`.
  by_cases hr : hx < m <;> by_cases hc : hy < m
  · -- (hx, hy) ∈ top-left quadrant (0, 0)
    let C : Finset Square := {(m - 1, m), (m, m - 1), (m, m)}
    have hC : IsLTromino C := ⟨m - 1, m - 1, Or.inl (by simp [C, Nat.sub_add_cancel hm])⟩
    have hh0 : (hx, hy) ∈ quad 0 0 m := by simp [mem_quad]; omega
    apply merge (hx, hy) c01 c10 c11 C hh0 hc01 hc10 hc11 hC
    · ext ⟨x, y⟩
      simp only [Finset.mem_union, Finset.mem_erase, mem_quad, mem_rect, C, c01, c10, c11,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ne_eq, not_and_or]
      omega
    · rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_union, Finset.mem_erase, mem_quad, c01, c10, c11,
        Finset.mem_insert, Finset.mem_singleton, C, Prod.mk.injEq, ne_eq, not_and_or] at h1 h2
      omega
  · -- (hx, hy) ∈ top-right quadrant (0, m)
    let C : Finset Square := {(m - 1, m - 1), (m, m - 1), (m, m)}
    have hC : IsLTromino C := ⟨m - 1, m - 1, Or.inr (Or.inl (by simp [C, Nat.sub_add_cancel hm]))⟩
    have hh1 : (hx, hy) ∈ quad 0 m m := by simp [mem_quad]; omega
    apply merge c00 (hx, hy) c10 c11 C hc00 hh1 hc10 hc11 hC
    · ext ⟨x, y⟩
      simp only [Finset.mem_union, Finset.mem_erase, mem_quad, mem_rect, C, c00, c10, c11,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ne_eq, not_and_or]
      omega
    · rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_union, Finset.mem_erase, mem_quad, c00, c10, c11,
        Finset.mem_insert, Finset.mem_singleton, C, Prod.mk.injEq, ne_eq, not_and_or] at h1 h2
      omega
  · -- (hx, hy) ∈ bottom-left quadrant (m, 0)
    let C : Finset Square := {(m - 1, m - 1), (m - 1, m), (m, m)}
    have hC : IsLTromino C :=
      ⟨m - 1, m - 1, Or.inr (Or.inr (Or.inl (by simp [C, Nat.sub_add_cancel hm])))⟩
    have hh2 : (hx, hy) ∈ quad m 0 m := by simp [mem_quad]; omega
    apply merge c00 c01 (hx, hy) c11 C hc00 hc01 hh2 hc11 hC
    · ext ⟨x, y⟩
      simp only [Finset.mem_union, Finset.mem_erase, mem_quad, mem_rect, C, c00, c01, c11,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ne_eq, not_and_or]
      omega
    · rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_union, Finset.mem_erase, mem_quad, c00, c01, c11,
        Finset.mem_insert, Finset.mem_singleton, C, Prod.mk.injEq, ne_eq, not_and_or] at h1 h2
      omega
  · -- (hx, hy) ∈ bottom-right quadrant (m, m)
    let C : Finset Square := {(m - 1, m - 1), (m - 1, m), (m, m - 1)}
    have hC : IsLTromino C :=
      ⟨m - 1, m - 1, Or.inr (Or.inr (Or.inr (by simp [C, Nat.sub_add_cancel hm])))⟩
    have hh3 : (hx, hy) ∈ quad m m m := by simp [mem_quad]; omega
    apply merge c00 c01 c10 (hx, hy) C hc00 hc01 hc10 hh3 hC
    · ext ⟨x, y⟩
      simp only [Finset.mem_union, Finset.mem_erase, mem_quad, mem_rect, C, c00, c01, c10,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ne_eq, not_and_or]
      omega
    · rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_union, Finset.mem_erase, mem_quad, c00, c01, c10,
        Finset.mem_insert, Finset.mem_singleton, C, Prod.mk.injEq, ne_eq, not_and_or] at h1 h2
      omega

/-- **Golomb's L-tromino tiling theorem (1954).** For every `n : ℕ` (including `n = 0` with the
empty tiling) and every square `hole` of the `2 ^ n × 2 ^ n` board, removing `hole` leaves a
region tileable by L-trominoes. -/
theorem golomb_tromino (n : ℕ) {hole : Square} (hh : hole ∈ rect (2 ^ n) (2 ^ n)) :
    ∃ T, IsTiling (2 ^ n) (2 ^ n) hole T := by
  suffices h : ∀ n : ℕ, ∀ {q : Square}, q ∈ rect (2 ^ n) (2 ^ n) →
      ∃ T, IsTilingOn ((rect (2 ^ n) (2 ^ n)).erase q) T by
    obtain ⟨T, hT⟩ := h n hh
    exact ⟨T, isTiling_iff_on.2 hT⟩
  intro k
  induction k with
  | zero =>
      intro q hq
      have hq' := mem_rect.1 hq
      have hqe : q = (0, 0) := Prod.ext (by omega) (by omega)
      subst hqe
      refine ⟨∅, ?_, ?_, ?_⟩
      · intro B hB; exact absurd hB (Finset.notMem_empty B)
      · intro B hB; exact absurd hB (Finset.notMem_empty B)
      · ext ⟨x, y⟩
        simp only [Finset.biUnion_empty, Finset.notMem_empty, Finset.mem_erase, mem_rect,
          false_iff, pow_zero, ne_eq, Prod.mk.injEq, not_and_or]
        omega
  | succ k ih =>
      intro q hq
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [hpow] at hq ⊢
      exact combine_quads (2 ^ k) (Nat.one_le_pow k 2 (by omega)) hq ih

/-- Necessary divisibility condition: if an `a × b` board minus one square can be tiled by
L-trominoes, then `3 ∣ (a * b - 1)`. -/
theorem three_dvd_of_isTiling {a b : ℕ} {hole : Square} {T : Finset (Finset Square)}
    (hh : hole ∈ rect a b) (hT : IsTiling a b hole T) : 3 ∣ (a * b - 1) := by
  rcases hT with ⟨hL, _, hpd, hcov⟩
  have hcard : ((rect a b).erase hole).card = T.sum Finset.card := by
    rw [← hcov, Finset.card_biUnion hpd]
    rfl
  rw [Finset.card_erase_of_mem hh, card_rect] at hcard
  have hsum : T.sum Finset.card = T.card * 3 := by
    calc T.sum Finset.card = T.sum (fun _ => 3) := Finset.sum_congr rfl fun B hB => isLTromino_card (hL B hB)
      _ = T.card * 3 := by simp
  rw [hsum] at hcard
  exact ⟨T.card, by omega⟩

/-- Corollary: no `a × b` board minus a square can be tiled when `¬ 3 ∣ (a * b - 1)`. -/
theorem not_tilable_of_not_three_dvd {a b : ℕ} {hole : Square}
    (hh : hole ∈ rect a b) (hndvd : ¬ 3 ∣ (a * b - 1)) :
    ¬ ∃ T, IsTiling a b hole T := by
  rintro ⟨T, hT⟩
  exact hndvd (three_dvd_of_isTiling hh hT)

end LeanBoard.Tromino
