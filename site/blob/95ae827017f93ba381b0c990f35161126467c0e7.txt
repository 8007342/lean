import LeanBoard.Tromino.Tiling

/-!
# Deficient Rectangle Theorem (Ash and Golomb, 2004)

Known mathematics: Ash and Golomb, "Tiling Deficient Rectangles with Trominoes", Mathematics
Magazine 77 (2004), 46–55 (statement taken from M. Aanjaneya, arXiv `cs/0606059v2`, Theorem 2),
extending Chu and Johnsonbaugh (1986) and Golomb (1954). Earlier Lean 4 work covers the `2 ^ n`
case (`tamnd/math3-lean`, 15 December 2026) and corner-only holes (`slef/TilingPolyomino`).
No earlier Lean 4 formalization of arbitrary single-square holes on all rectangles was found in
the search of 27 December 2026 (`research/lean/boards-prior-art.md`).

For `2 ≤ m ≤ n`, every `m × n` board with any single square removed can be tiled by L-trominoes
if and only if:
1. `3 ∣ (m * n - 1)` (equivalently `m * n % 3 = 1`),
2. `m = 2 → n = 2`, and
3. `m ≠ 5`.
-/

namespace LeanBoard.Tromino

/-! ## Symmetries of boards and L-tromino tilings -/

lemma isLTromino_swap {B : Finset Square} (hB : IsLTromino B) :
    IsLTromino (B.image Prod.swap) := by
  rcases hB with ⟨r, c, h | h | h | h⟩ <;> subst h
  · refine ⟨c, r, Or.inl ?_⟩
    ext ⟨x, y⟩; simp [Prod.mk.injEq, and_comm]; tauto
  · refine ⟨c, r, Or.inr (Or.inr (Or.inl ?_))⟩
    ext ⟨x, y⟩; simp [Prod.mk.injEq, and_comm]
  · refine ⟨c, r, Or.inr (Or.inl ?_)⟩
    ext ⟨x, y⟩; simp [Prod.mk.injEq, and_comm]
  · refine ⟨c, r, Or.inr (Or.inr (Or.inr ?_))⟩
    ext ⟨x, y⟩; simp [Prod.mk.injEq, and_comm]; tauto

lemma isLTromino_flipR {a : ℕ} {B : Finset Square} (hB : IsLTromino B)
    (hb : ∀ p ∈ B, p.1 < a) :
    IsLTromino (B.image fun p => (a - 1 - p.1, p.2)) := by
  rcases hB with ⟨r, c, h | h | h | h⟩ <;> subst h
  · have hr : r + 1 < a := hb (r + 1, c) (by simp)
    refine ⟨a - 2 - r, c, Or.inr (Or.inr (Or.inl ?_))⟩
    ext ⟨x, y⟩; simp [Prod.mk.injEq]; omega
  · have hr : r + 1 < a := hb (r + 1, c) (by simp)
    refine ⟨a - 2 - r, c, Or.inr (Or.inr (Or.inr ?_))⟩
    ext ⟨x, y⟩; simp [Prod.mk.injEq]; omega
  · have hr : r + 1 < a := hb (r + 1, c + 1) (by simp)
    refine ⟨a - 2 - r, c, Or.inl ?_⟩
    ext ⟨x, y⟩; simp [Prod.mk.injEq]; omega
  · have hr : r + 1 < a := hb (r + 1, c) (by simp)
    refine ⟨a - 2 - r, c, Or.inr (Or.inl ?_)⟩
    ext ⟨x, y⟩; simp [Prod.mk.injEq]; omega

lemma isLTromino_flipC {b : ℕ} {B : Finset Square} (hB : IsLTromino B)
    (hb : ∀ p ∈ B, p.2 < b) :
    IsLTromino (B.image fun p => (p.1, b - 1 - p.2)) := by
  rcases hB with ⟨r, c, h | h | h | h⟩ <;> subst h
  · have hc : c + 1 < b := hb (r, c + 1) (by simp)
    refine ⟨r, b - 2 - c, Or.inr (Or.inl ?_)⟩
    ext ⟨x, y⟩; simp [Prod.mk.injEq]; omega
  · have hc : c + 1 < b := hb (r + 1, c + 1) (by simp)
    refine ⟨r, b - 2 - c, Or.inl ?_⟩
    ext ⟨x, y⟩; simp [Prod.mk.injEq]; omega
  · have hc : c + 1 < b := hb (r, c + 1) (by simp)
    refine ⟨r, b - 2 - c, Or.inr (Or.inr (Or.inr ?_))⟩
    ext ⟨x, y⟩; simp [Prod.mk.injEq]; omega
  · have hc : c + 1 < b := hb (r, c + 1) (by simp)
    refine ⟨r, b - 2 - c, Or.inr (Or.inr (Or.inl ?_))⟩
    ext ⟨x, y⟩; simp [Prod.mk.injEq]; omega

private lemma isTilingOn_map {S : Finset Square} {T : Finset (Finset Square)}
    (f : Square → Square) (hinj : Set.InjOn f S)
    (hLmap : ∀ B ∈ T, IsLTromino (B.image f))
    (hT : IsTilingOn S T) :
    IsTilingOn (S.image f) (T.image fun B => B.image f) := by
  rcases hT with ⟨_, hpd, hcov⟩
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_image.1 hB with ⟨A, hA, rfl⟩
    exact hLmap A hA
  · intro B₁ h₁ B₂ h₂ hne
    rcases Finset.mem_image.1 h₁ with ⟨A₁, hA₁, rfl⟩
    rcases Finset.mem_image.1 h₂ with ⟨A₂, hA₂, rfl⟩
    have hAne : A₁ ≠ A₂ := fun e => hne (congrArg _ e)
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.1 hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.1 hp₂ with ⟨q₂, hq₂, hqeq⟩
    have hq₁S : q₁ ∈ S := hcov ▸ Finset.mem_biUnion.2 ⟨A₁, hA₁, hq₁⟩
    have hq₂S : q₂ ∈ S := hcov ▸ Finset.mem_biUnion.2 ⟨A₂, hA₂, hq₂⟩
    have heq := hinj hq₂S hq₁S hqeq
    subst heq
    exact Finset.disjoint_left.1 (hpd hA₁ hA₂ hAne) hq₁ hq₂
  · rw [← hcov]
    ext p
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_image]
    constructor
    · rintro ⟨B, ⟨A, hA, rfl⟩, hp⟩
      rcases Finset.mem_image.1 hp with ⟨q, hq, rfl⟩
      exact ⟨q, ⟨A, hA, hq⟩, rfl⟩
    · rintro ⟨q, ⟨A, hA, hq⟩, rfl⟩
      exact ⟨A.image f, ⟨A, hA, rfl⟩, Finset.mem_image_of_mem f hq⟩

theorem isTiling_swap {a b : ℕ} {hole : Square} {T : Finset (Finset Square)}
    (hT : IsTiling a b hole T) :
    IsTiling b a hole.swap (T.image fun B => B.image Prod.swap) := by
  rcases hole with ⟨hx, hy⟩
  rw [isTiling_iff_on] at hT ⊢
  have himg : ((rect a b).erase (hx, hy)).image Prod.swap = (rect b a).erase (hy, hx) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_erase, mem_rect, Prod.swap, Prod.mk.injEq, ne_eq]
    constructor
    · rintro ⟨⟨r, c⟩, ⟨hne, hr, hc⟩, h1, h2⟩
      subst h1; subst h2
      exact ⟨fun ⟨e1, e2⟩ => hne (Prod.ext e2 e1), hc, hr⟩
    · rintro ⟨hne, hy', hx'⟩
      exact ⟨(y, x), ⟨fun e => by rcases Prod.mk.inj e with ⟨e1, e2⟩; exact hne ⟨e2, e1⟩, hx', hy'⟩, rfl, rfl⟩
  dsimp only [Prod.swap]; rw [← himg]
  exact isTilingOn_map Prod.swap (fun _ _ _ _ h => Prod.swap_injective h)
    (fun B hB => isLTromino_swap (hT.1 B hB)) hT

theorem exists_isTiling_swap {a b : ℕ} {hole : Square}
    (h : ∃ T, IsTiling b a hole.swap T) : ∃ T, IsTiling a b hole T := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T.image fun B => B.image Prod.swap, ?_⟩
  simpa using isTiling_swap hT

theorem isTiling_flipR {a b : ℕ} {hole : Square} {T : Finset (Finset Square)}
    (hh : hole ∈ rect a b) (hT : IsTiling a b hole T) :
    IsTiling a b (a - 1 - hole.1, hole.2) (T.image fun B => B.image fun p => (a - 1 - p.1, p.2)) := by
  rcases hole with ⟨hx, hy⟩
  have hhh := mem_rect.1 hh
  rw [isTiling_iff_on] at hT ⊢
  let f : Square → Square := fun p => (a - 1 - p.1, p.2)
  have hsub : ∀ B ∈ T, ∀ p ∈ B, p.1 < a := fun B hB p hp => by
    have : p ∈ (rect a b).erase (hx, hy) := hT.2.2 ▸ Finset.mem_biUnion.2 ⟨B, hB, hp⟩
    exact (mem_rect.1 (Finset.mem_erase.1 this).2).1
  have hinj : Set.InjOn f ((rect a b).erase (hx, hy)) := by
    intro ⟨r₁, c₁⟩ h₁ ⟨r₂, c₂⟩ h₂ heq
    have hr₁ := (mem_rect.1 (Finset.mem_erase.1 h₁).2).1
    have hr₂ := (mem_rect.1 (Finset.mem_erase.1 h₂).2).1
    simp only [f, Prod.mk.injEq] at heq
    exact Prod.ext (by omega) heq.2
  have himg : ((rect a b).erase (hx, hy)).image f = (rect a b).erase (a - 1 - hx, hy) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_erase, mem_rect, f, Prod.mk.injEq, ne_eq]
    constructor
    · rintro ⟨⟨r, c⟩, ⟨hne, hr, hc⟩, h1, h2⟩
      subst h2
      exact ⟨fun ⟨e1, e2⟩ => hne (Prod.ext (by omega) e2), by omega, hc⟩
    · rintro ⟨hne, hx', hy'⟩
      exact ⟨(a - 1 - x, y), ⟨fun e => by rcases Prod.mk.inj e with ⟨e1, e2⟩; exact hne ⟨by omega, e2⟩, by omega, hy'⟩, by omega, rfl⟩
  rw [← himg]
  exact isTilingOn_map f hinj (fun B hB => isLTromino_flipR (hT.1 B hB) (hsub B hB)) hT

theorem isTiling_flipC {a b : ℕ} {hole : Square} {T : Finset (Finset Square)}
    (hh : hole ∈ rect a b) (hT : IsTiling a b hole T) :
    IsTiling a b (hole.1, b - 1 - hole.2) (T.image fun B => B.image fun p => (p.1, b - 1 - p.2)) := by
  rcases hole with ⟨hx, hy⟩
  have hhh := mem_rect.1 hh
  rw [isTiling_iff_on] at hT ⊢
  let f : Square → Square := fun p => (p.1, b - 1 - p.2)
  have hsub : ∀ B ∈ T, ∀ p ∈ B, p.2 < b := fun B hB p hp => by
    have : p ∈ (rect a b).erase (hx, hy) := hT.2.2 ▸ Finset.mem_biUnion.2 ⟨B, hB, hp⟩
    exact (mem_rect.1 (Finset.mem_erase.1 this).2).2
  have hinj : Set.InjOn f ((rect a b).erase (hx, hy)) := by
    intro ⟨r₁, c₁⟩ h₁ ⟨r₂, c₂⟩ h₂ heq
    have hc₁ := (mem_rect.1 (Finset.mem_erase.1 h₁).2).2
    have hc₂ := (mem_rect.1 (Finset.mem_erase.1 h₂).2).2
    simp only [f, Prod.mk.injEq] at heq
    exact Prod.ext heq.1 (by omega)
  have himg : ((rect a b).erase (hx, hy)).image f = (rect a b).erase (hx, b - 1 - hy) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_erase, mem_rect, f, Prod.mk.injEq, ne_eq]
    constructor
    · rintro ⟨⟨r, c⟩, ⟨hne, hr, hc⟩, h1, h2⟩
      subst h1
      exact ⟨fun ⟨e1, e2⟩ => hne (Prod.ext e1 (by omega)), hr, by omega⟩
    · rintro ⟨hne, hx', hy'⟩
      exact ⟨(x, b - 1 - y), ⟨fun e => by rcases Prod.mk.inj e with ⟨e1, e2⟩; exact hne ⟨e1, by omega⟩, hx', by omega⟩, rfl, by omega⟩
  rw [← himg]
  exact isTilingOn_map f hinj (fun B hB => isLTromino_flipC (hT.1 B hB) (hsub B hB)) hT

/-- Reduce any hole on an `n × n` square to the `D₄` fundamental octant `r ≤ c ∧ 2 * c < n`. -/
lemma reduce_to_octant {n : ℕ}
    (hoct : ∀ r c, r ≤ c → 2 * c < n → ∃ T, IsTiling n n (r, c) T)
    {hole : Square} (hh : hole ∈ rect n n) :
    ∃ T, IsTiling n n hole T := by
  rcases hole with ⟨r, c⟩
  have hrc := mem_rect.1 hh
  have r1 : ∃ T, IsTiling n n (min r (n - 1 - r), min c (n - 1 - c)) T := by
    let r' := min r (n - 1 - r)
    let c' := min c (n - 1 - c)
    have hr' : 2 * r' < n := by dsimp [r']; omega
    have hc' : 2 * c' < n := by dsimp [c']; omega
    by_cases hle : r' ≤ c'
    · exact hoct r' c' hle hc'
    · exact exists_isTiling_swap (hoct c' r' (by omega) hr')
  have r2 : ∃ T, IsTiling n n (r, min c (n - 1 - c)) T := by
    obtain ⟨T, hT⟩ := r1
    by_cases hr : r ≤ n - 1 - r
    · exact ⟨T, by rwa [min_eq_left hr] at hT⟩
    · rw [min_eq_right (by omega)] at hT
      have hmem : (n - 1 - r, min c (n - 1 - c)) ∈ rect n n := mem_rect.2 ⟨by omega, by omega⟩
      have hfl := isTiling_flipR hmem hT
      exact ⟨_, by rwa [show n - 1 - (n - 1 - r) = r by omega] at hfl⟩
  obtain ⟨T, hT⟩ := r2
  by_cases hc : c ≤ n - 1 - c
  · exact ⟨T, by rwa [min_eq_left hc] at hT⟩
  · rw [min_eq_right (by omega)] at hT
    have hmem : (r, n - 1 - c) ∈ rect n n := mem_rect.2 ⟨by omega, by omega⟩
    have hfl := isTiling_flipC hmem hT
    exact ⟨_, by rwa [show n - 1 - (n - 1 - c) = c by omega] at hfl⟩

/-! ## Full rectangular strips (no hole) -/

lemma tile_2x3 : ∃ T, IsTilingOn (rect 2 3) T := by
  let A : Finset Square := {(0, 0), (0, 1), (1, 0)}
  let B : Finset Square := {(0, 2), (1, 1), (1, 2)}
  refine ⟨{A, B}, ?_, ?_, ?_⟩
  · intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · exact ⟨0, 0, Or.inr (Or.inr (Or.inr rfl))⟩
    · exact ⟨0, 1, Or.inl rfl⟩
  · intro X hX Y hY hne
    change Disjoint X Y
    rw [Finset.mem_coe] at hX hY
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
      first | exact absurd rfl hne | decide
  · decide

lemma tile_3x2 : ∃ T, IsTilingOn (rect 3 2) T := by
  obtain ⟨T, hT⟩ := tile_2x3
  have himg : (rect 2 3).image Prod.swap = rect 3 2 := by
    ext ⟨x, y⟩; simp [mem_rect, Prod.swap, Prod.mk.injEq, and_comm]
  refine ⟨T.image fun B => B.image Prod.swap, ?_⟩
  rw [← himg]
  exact isTilingOn_map Prod.swap (fun _ _ _ _ h => Prod.swap_injective h)
    (fun B hB => isLTromino_swap (hT.1 B hB)) hT

lemma rect_union_cols (m p q : ℕ) :
    rect m p ∪ (rect m q).image (shiftSq 0 p) = rect m (p + q) := by
  ext ⟨r, c⟩
  simp only [Finset.mem_union, Finset.mem_image, mem_rect, shiftSq, Prod.mk.injEq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨⟨x, y⟩, ⟨h1, h2⟩, h3, h4⟩) <;> omega
  · rintro ⟨h1, h2⟩
    by_cases hc : c < p
    · exact Or.inl ⟨h1, hc⟩
    · exact Or.inr ⟨(r, c - p), ⟨h1, by omega⟩, by omega, by omega⟩

lemma rect_disj_cols (m p q : ℕ) :
    Disjoint (rect m p) ((rect m q).image (shiftSq 0 p)) := by
  rw [Finset.disjoint_left]
  rintro ⟨r, c⟩ h1 h2
  simp only [mem_rect, Finset.mem_image, shiftSq, Prod.mk.injEq] at h1 h2
  rcases h2 with ⟨⟨x, y⟩, ⟨_, _⟩, _, _⟩
  omega

lemma rect_union_rows (p q n : ℕ) :
    rect p n ∪ (rect q n).image (shiftSq p 0) = rect (p + q) n := by
  ext ⟨r, c⟩
  simp only [Finset.mem_union, Finset.mem_image, mem_rect, shiftSq, Prod.mk.injEq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨⟨x, y⟩, ⟨h1, h2⟩, h3, h4⟩) <;> omega
  · rintro ⟨h1, h2⟩
    by_cases hr : r < p
    · exact Or.inl ⟨hr, h2⟩
    · exact Or.inr ⟨(r - p, c), ⟨by omega, h2⟩, by omega, by omega⟩

lemma rect_disj_rows (p q n : ℕ) :
    Disjoint (rect p n) ((rect q n).image (shiftSq p 0)) := by
  rw [Finset.disjoint_left]
  rintro ⟨r, c⟩ h1 h2
  simp only [mem_rect, Finset.mem_image, shiftSq, Prod.mk.injEq] at h1 h2
  rcases h2 with ⟨⟨x, y⟩, ⟨_, _⟩, _, _⟩
  omega

lemma tile_rect_concat {m p q : ℕ}
    (hp : ∃ T, IsTilingOn (rect m p) T) (hq : ∃ T, IsTilingOn (rect m q) T) :
    ∃ T, IsTilingOn (rect m (p + q)) T := by
  obtain ⟨T₁, h₁⟩ := hp
  obtain ⟨T₂, h₂⟩ := hq
  refine ⟨T₁ ∪ T₂.image (shiftTile 0 p), ?_⟩
  rw [← rect_union_cols m p q]
  exact isTilingOn_union (rect_disj_cols m p q) h₁ (isTilingOn_shift 0 p h₂)

lemma tile_rect_stack {p q n : ℕ}
    (hp : ∃ T, IsTilingOn (rect p n) T) (hq : ∃ T, IsTilingOn (rect q n) T) :
    ∃ T, IsTilingOn (rect (p + q) n) T := by
  obtain ⟨T₁, h₁⟩ := hp
  obtain ⟨T₂, h₂⟩ := hq
  refine ⟨T₁ ∪ T₂.image (shiftTile p 0), ?_⟩
  rw [← rect_union_rows p q n]
  exact isTilingOn_union (rect_disj_rows p q n) h₁ (isTilingOn_shift p 0 h₂)

lemma tile_even_3 {m : ℕ} (hm : 2 ≤ m) (he : Even m) : ∃ T, IsTilingOn (rect m 3) T := by
  obtain ⟨k, rfl⟩ := he
  have hk : 1 ≤ k := by omega
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h0 : k = 0
    · subst h0; simpa using tile_2x3
    · have h1 := tile_rect_stack (ih (by omega) (by omega)) tile_2x3
      rwa [show k + k + 2 = k + 1 + (k + 1) by omega] at h1

lemma tile_any_6 {m : ℕ} (hm : 2 ≤ m) : ∃ T, IsTilingOn (rect m 6) T := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : m = 2
    · subst h; exact tile_rect_concat tile_2x3 tile_2x3
    · by_cases h3 : m = 3
      · subst h3; exact tile_rect_concat tile_3x2 (tile_rect_concat tile_3x2 tile_3x2)
      · have h1 := tile_rect_stack (ih (m - 2) (by omega) (by omega))
          (tile_rect_concat tile_2x3 tile_2x3)
        rwa [Nat.sub_add_cancel (by omega)] at h1

/-! ## Cutting lemma: peel a full strip off either the left or right edge -/

lemma peel_cols {m n w : ℕ} (hw : 2 * w ≤ n)
    (hstrip : ∃ T, IsTilingOn (rect m w) T)
    (hrest : ∀ hole ∈ rect m (n - w), ∃ T, IsTiling m (n - w) hole T) :
    ∀ hole ∈ rect m n, ∃ T, IsTiling m n hole T := by
  rintro ⟨r, c⟩ hh
  have ⟨hr, hc⟩ := mem_rect.1 hh
  obtain ⟨S, hS⟩ := hstrip
  by_cases hleft : c < n - w
  · -- hole stays in left `m × (n - w)`, full strip sits on right at col `n - w`
    obtain ⟨T, hT⟩ := hrest (r, c) (mem_rect.2 ⟨hr, hleft⟩)
    rw [isTiling_iff_on] at hT
    refine ⟨T ∪ S.image (shiftTile 0 (n - w)), isTiling_iff_on.2 ?_⟩
    have heq : (rect m (n - w)).erase (r, c) ∪ (rect m w).image (shiftSq 0 (n - w)) =
        (rect m n).erase (r, c) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_image, mem_rect, shiftSq,
        Prod.mk.injEq, ne_eq, not_and_or]
      constructor
      · rintro (⟨hne, hx, hy⟩ | ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, h1, h2⟩) <;> omega
      · rintro ⟨hne, hx, hy⟩
        by_cases hyl : y < n - w
        · exact Or.inl ⟨hne, hx, hyl⟩
        · exact Or.inr ⟨(x, y - (n - w)), ⟨hx, by omega⟩, by omega, by omega⟩
    have hdisj : Disjoint ((rect m (n - w)).erase (r, c)) ((rect m w).image (shiftSq 0 (n - w))) :=
      (rect_disj_cols m (n - w) w).mono (Finset.erase_subset _ _) Finset.Subset.rfl
    rw [← heq]
    exact isTilingOn_union hdisj hT (isTilingOn_shift 0 (n - w) hS)
  · -- `w ≤ c` (since `2 * w ≤ n`): full strip on left, hole in shifted right `m × (n - w)`
    have hwc : w ≤ c := by omega
    obtain ⟨T, hT⟩ := hrest (r, c - w) (mem_rect.2 ⟨hr, by omega⟩)
    rw [isTiling_iff_on] at hT
    refine ⟨S ∪ T.image (shiftTile 0 w), isTiling_iff_on.2 ?_⟩
    have heq : rect m w ∪ ((rect m (n - w)).erase (r, c - w)).image (shiftSq 0 w) =
        (rect m n).erase (r, c) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_image, mem_rect, shiftSq,
        Prod.mk.injEq, ne_eq]
      constructor
      · rintro (⟨hx, hy⟩ | ⟨⟨x₀, y₀⟩, ⟨hne, hx₀, hy₀⟩, h1, h2⟩)
        · exact ⟨fun ⟨_, e2⟩ => by omega, hx, by omega⟩
        · exact ⟨fun ⟨e1, e2⟩ => hne (Prod.ext (by omega) (by omega)), by omega, by omega⟩
      · rintro ⟨hne, hx, hy⟩
        by_cases hyl : y < w
        · exact Or.inl ⟨hx, hyl⟩
        · exact Or.inr ⟨(x, y - w), ⟨fun e => by rcases Prod.mk.inj e with ⟨e1, e2⟩; exact hne ⟨by omega, by omega⟩, hx, by omega⟩, by omega, by omega⟩
    have hdisj : Disjoint (rect m w) (((rect m (n - w)).erase (r, c - w)).image (shiftSq 0 w)) := by
      have h := rect_disj_cols m w (n - w)
      exact h.mono Finset.Subset.rfl (Finset.image_subset_image (Finset.erase_subset _ _))
    rw [← heq]
    exact isTilingOn_union hdisj hS (isTilingOn_shift 0 w hT)

/-! ## Fast bitmask checker for base boards -/

def tileOf (r c : ℕ) (d : Fin 4) : Finset Square :=
  match d.val with
  | 0 => {(r, c + 1), (r + 1, c), (r + 1, c + 1)}
  | 1 => {(r, c), (r + 1, c), (r + 1, c + 1)}
  | 2 => {(r, c), (r, c + 1), (r + 1, c + 1)}
  | _ => {(r, c), (r, c + 1), (r + 1, c)}

lemma isLTromino_tileOf (r c : ℕ) (d : Fin 4) : IsLTromino (tileOf r c d) := by
  fin_cases d
  · exact ⟨r, c, Or.inl rfl⟩
  · exact ⟨r, c, Or.inr (Or.inl rfl)⟩
  · exact ⟨r, c, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨r, c, Or.inr (Or.inr (Or.inr rfl))⟩

def tileList (r c : ℕ) (d : Fin 4) : List Square :=
  match d.val with
  | 0 => [(r, c + 1), (r + 1, c), (r + 1, c + 1)]
  | 1 => [(r, c), (r + 1, c), (r + 1, c + 1)]
  | 2 => [(r, c), (r, c + 1), (r + 1, c + 1)]
  | _ => [(r, c), (r, c + 1), (r + 1, c)]

lemma mem_tileOf_iff (r c : ℕ) (d : Fin 4) (p : Square) :
    p ∈ tileOf r c d ↔ p ∈ tileList r c d := by
  fin_cases d <;> simp [tileOf, tileList]

/-- Add square `p = (x, y)` to a bitmask `acc`, checking bounds and non-overlap. -/
def addCell (a b : ℕ) (p : Square) (acc : ℕ) : Option ℕ :=
  if p.1 < a ∧ p.2 < b then
    let idx := p.1 * b + p.2
    if acc.testBit idx then none else some (acc ||| (1 <<< idx))
  else none

/-- Add one tile's 3 squares to the bitmask. -/
def addTile (a b : ℕ) (t : ℕ × ℕ × Fin 4) (acc : ℕ) : Option ℕ :=
  match tileList t.1 t.2.1 t.2.2 with
  | [p₁, p₂, p₃] =>
      match addCell a b p₁ acc with
      | none => none
      | some m₁ =>
          match addCell a b p₂ m₁ with
          | none => none
          | some m₂ => addCell a b p₃ m₂
  | _ => none

def addTiles (a b : ℕ) : List (ℕ × ℕ × Fin 4) → ℕ → Option ℕ
  | [], acc => some acc
  | t :: ts, acc =>
      match addTile a b t acc with
      | none => none
      | some acc' => addTiles a b ts acc'

def checkTiling (a b : ℕ) (hole : Square) (ts : List (ℕ × ℕ × Fin 4)) : Bool :=
  match addTiles a b ts (1 <<< (hole.1 * b + hole.2)) with
  | some final => final == (1 <<< (a * b)) - 1
  | none => false

private lemma idx_inj {a b : ℕ} {p q : Square} (hp : p.1 < a ∧ p.2 < b) (hq : q.1 < a ∧ q.2 < b)
    (h : p.1 * b + p.2 = q.1 * b + q.2) : p = q := by
  have hb : 0 < b := by omega
  have h' : b * p.1 + p.2 = b * q.1 + q.2 := by linarith
  have hdiv : (b * p.1 + p.2) / b = (b * q.1 + q.2) / b := congrArg (· / b) h'
  have hmod : (b * p.1 + p.2) % b = (b * q.1 + q.2) % b := congrArg (· % b) h'
  rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hp.2, Nat.mul_add_div hb, Nat.div_eq_of_lt hq.2] at hdiv
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2, Nat.mul_add_mod, Nat.mod_eq_of_lt hq.2] at hmod
  exact Prod.ext (by omega) hmod

private lemma testBit_one_shiftLeft (k i : ℕ) : (1 <<< k).testBit i = decide (i = k) := by
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm]

private lemma addCell_spec {a b : ℕ} {p : Square} {acc acc' : ℕ}
    (h : addCell a b p acc = some acc') :
    p.1 < a ∧ p.2 < b ∧ acc.testBit (p.1 * b + p.2) = false ∧
      acc' = acc ||| (1 <<< (p.1 * b + p.2)) := by
  unfold addCell at h
  by_cases hb : p.1 < a ∧ p.2 < b
  · simp only [hb, and_self, ↓reduceIte] at h
    by_cases ht : acc.testBit (p.1 * b + p.2) = true
    · simp [ht] at h
    · have hf : acc.testBit (p.1 * b + p.2) = false := Bool.eq_false_iff.2 ht
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact ⟨hb.1, hb.2, hf, h.symm⟩
  · simp [hb] at h

private lemma addCell_mem_iff {a b : ℕ} {p : Square} {acc acc' : ℕ}
    (h : addCell a b p acc = some acc') (i : ℕ) :
    acc'.testBit i = true ↔ acc.testBit i = true ∨ i = p.1 * b + p.2 := by
  obtain ⟨_, _, _, rfl⟩ := addCell_spec h
  rw [Nat.testBit_or, testBit_one_shiftLeft]
  simp

private lemma addTile_spec {a b : ℕ} {t : ℕ × ℕ × Fin 4} {acc acc' : ℕ}
    (h : addTile a b t acc = some acc') :
    let B := tileOf t.1 t.2.1 t.2.2
    (∀ p ∈ B, p.1 < a ∧ p.2 < b ∧ acc.testBit (p.1 * b + p.2) = false) ∧
    (∀ i, acc'.testBit i = true ↔ acc.testBit i = true ∨ ∃ p ∈ B, i = p.1 * b + p.2) := by
  unfold addTile at h
  rcases t with ⟨r, c, d⟩
  have hL : ∃ p₁ p₂ p₃, tileList r c d = [p₁, p₂, p₃] := by
    fin_cases d <;> exact ⟨_, _, _, rfl⟩
  obtain ⟨p₁, p₂, p₃, hlist⟩ := hL
  dsimp only at h ⊢
  rw [hlist] at h
  dsimp only at h
  cases h1 : addCell a b p₁ acc with
  | none => rw [h1] at h; simp at h
  | some m₁ =>
    rw [h1] at h
    dsimp only at h
    cases h2 : addCell a b p₂ m₁ with
    | none => rw [h2] at h; simp at h
    | some m₂ =>
      rw [h2] at h
      dsimp only at h
      obtain ⟨b1r, b1c, f1, _⟩ := addCell_spec h1
      obtain ⟨b2r, b2c, f2, _⟩ := addCell_spec h2
      obtain ⟨b3r, b3c, f3, _⟩ := addCell_spec h
      have f2' : acc.testBit (p₂.1 * b + p₂.2) = false := by
        by_contra hc
        have : m₁.testBit (p₂.1 * b + p₂.2) = true := (addCell_mem_iff h1 _).2 (Or.inl (Bool.eq_true_of_not_eq_false hc))
        rw [f2] at this; exact Bool.false_ne_true this
      have f3' : acc.testBit (p₃.1 * b + p₃.2) = false := by
        by_contra hc
        have : m₁.testBit (p₃.1 * b + p₃.2) = true := (addCell_mem_iff h1 _).2 (Or.inl (Bool.eq_true_of_not_eq_false hc))
        have : m₂.testBit (p₃.1 * b + p₃.2) = true := (addCell_mem_iff h2 _).2 (Or.inl this)
        rw [f3] at this; exact Bool.false_ne_true this
      constructor
      · intro p hp
        rw [mem_tileOf_iff, hlist] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨b1r, b1c, f1⟩
        · exact ⟨b2r, b2c, f2'⟩
        · exact ⟨b3r, b3c, f3'⟩
      · intro i
        rw [addCell_mem_iff h, addCell_mem_iff h2, addCell_mem_iff h1]
        simp only [mem_tileOf_iff, hlist, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (((hi | hi) | hi) | hi)
          · exact Or.inl hi
          · exact Or.inr ⟨p₁, Or.inl rfl, hi⟩
          · exact Or.inr ⟨p₂, Or.inr (Or.inl rfl), hi⟩
          · exact Or.inr ⟨p₃, Or.inr (Or.inr rfl), hi⟩
        · rintro (hi | ⟨p, rfl | rfl | rfl, hi⟩)
          · exact Or.inl (Or.inl (Or.inl hi))
          · exact Or.inl (Or.inl (Or.inr hi))
          · exact Or.inl (Or.inr hi)
          · exact Or.inr hi

private lemma addTiles_spec {a b : ℕ} :
    ∀ (ts : List (ℕ × ℕ × Fin 4)) (acc final : ℕ),
      addTiles a b ts acc = some final →
      ∃ T : Finset (Finset Square),
        (∀ B ∈ T, IsLTromino B) ∧
        (T : Set (Finset Square)).PairwiseDisjoint id ∧
        (∀ p ∈ T.biUnion id, p.1 < a ∧ p.2 < b ∧ acc.testBit (p.1 * b + p.2) = false) ∧
        (∀ i, final.testBit i = true ↔ acc.testBit i = true ∨ ∃ p ∈ T.biUnion id, i = p.1 * b + p.2) := by
  intro ts
  induction ts with
  | nil =>
      intro acc final h
      simp only [addTiles, Option.some.injEq] at h
      subst h
      exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | cons t ts ih =>
      intro acc final h
      unfold addTiles at h
      cases h1 : addTile a b t acc with
      | none => rw [h1] at h; simp at h
      | some acc' =>
        rw [h1] at h
        obtain ⟨ht_ok, ht_bits⟩ := addTile_spec h1
        obtain ⟨T, hTL, hTpd, hTsub, hTbits⟩ := ih acc' final h
        let B := tileOf t.1 t.2.1 t.2.2
        have hdisj : ∀ A ∈ T, Disjoint B A := by
          intro A hA
          rw [Finset.disjoint_left]
          intro p hpB hpA
          have ⟨_, _, hfalse⟩ := hTsub p (Finset.mem_biUnion.2 ⟨A, hA, hpA⟩)
          have htrue : acc'.testBit (p.1 * b + p.2) = true := (ht_bits _).2 (Or.inr ⟨p, hpB, rfl⟩)
          rw [hfalse] at htrue
          exact Bool.false_ne_true htrue
        refine ⟨insert B T, ?_, ?_, ?_, ?_⟩
        · intro X hX
          rcases Finset.mem_insert.1 hX with rfl | hX
          · exact isLTromino_tileOf t.1 t.2.1 t.2.2
          · exact hTL X hX
        · intro X hX Y hY hne
          rw [Finset.mem_coe] at hX hY
          rcases Finset.mem_insert.1 hX with rfl | hX <;>
            rcases Finset.mem_insert.1 hY with rfl | hY
          · exact absurd rfl hne
          · exact hdisj Y hY
          · exact (hdisj X hX).symm
          · exact hTpd hX hY hne
        · intro p hp
          rw [Finset.biUnion_insert, Finset.mem_union] at hp
          rcases hp with hp | hp
          · exact ht_ok p hp
          · obtain ⟨hr, hc, hf'⟩ := hTsub p hp
            refine ⟨hr, hc, ?_⟩
            by_contra hnc
            have : acc'.testBit (p.1 * b + p.2) = true :=
              (ht_bits _).2 (Or.inl (Bool.eq_true_of_not_eq_false hnc))
            rw [hf'] at this
            exact Bool.false_ne_true this
        · intro i
          rw [hTbits, ht_bits, Finset.biUnion_insert]
          simp only [Finset.mem_union, or_assoc]
          constructor
          · rintro (hi | ⟨p, hp, hi⟩ | ⟨p, hp, hi⟩)
            · exact Or.inl hi
            · exact Or.inr ⟨p, Or.inl hp, hi⟩
            · exact Or.inr ⟨p, Or.inr hp, hi⟩
          · rintro (hi | ⟨p, hp | hp, hi⟩)
            · exact Or.inl hi
            · exact Or.inr (Or.inl ⟨p, hp, hi⟩)
            · exact Or.inr (Or.inr ⟨p, hp, hi⟩)

private lemma testBit_two_pow_sub_one (k i : ℕ) : ((1 <<< k) - 1).testBit i = decide (i < k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

/-- Soundness of the kernel bitmask checker. -/
theorem isTiling_of_check {a b : ℕ} {hole : Square} {ts : List (ℕ × ℕ × Fin 4)}
    (hh : hole ∈ rect a b) (hchk : checkTiling a b hole ts = true) :
    ∃ T, IsTiling a b hole T := by
  unfold checkTiling at hchk
  cases hadd : addTiles a b ts (1 <<< (hole.1 * b + hole.2)) with
  | none => rw [hadd] at hchk; simp at hchk
  | some final =>
    rw [hadd] at hchk
    have hfin : final = (1 <<< (a * b)) - 1 := by simpa using hchk
    obtain ⟨T, hTL, hTpd, hTsub, hTbits⟩ := addTiles_spec ts _ final hadd
    have hhh := mem_rect.1 hh
    refine ⟨T, isTiling_iff_on.2 ⟨hTL, hTpd, ?_⟩⟩
    ext p
    simp only [Finset.mem_erase, mem_rect]
    constructor
    · intro hp
      obtain ⟨hr, hc, hf⟩ := hTsub p hp
      refine ⟨?_, hr, hc⟩
      intro heq
      subst heq
      rw [testBit_one_shiftLeft] at hf
      simp at hf
    · rintro ⟨hne, hr, hc⟩
      have hidx_lt : p.1 * b + p.2 < a * b := by
        calc p.1 * b + p.2 < p.1 * b + b := by omega
          _ = (p.1 + 1) * b := by ring
          _ ≤ a * b := Nat.mul_le_mul_right b hr
      have htrue : final.testBit (p.1 * b + p.2) = true := by
        rw [hfin, testBit_two_pow_sub_one]
        exact decide_eq_true hidx_lt
      rcases (hTbits _).1 htrue with hhole | ⟨q, hq, heq⟩
      · rw [testBit_one_shiftLeft, decide_eq_true_eq] at hhole
        exact absurd (idx_inj ⟨hr, hc⟩ hhh hhole) hne
      · obtain ⟨qr, qc, _⟩ := hTsub q hq
        have hpq : p = q := idx_inj ⟨hr, hc⟩ ⟨qr, qc⟩ heq
        exact hpq ▸ hq

/-! ## The four base boards (`4 × 4`, `8 × 8`, `7 × 7`, `11 × 11`) -/

theorem base_4x4 {hole : Square} (hh : hole ∈ rect 4 4) : ∃ T, IsTiling 4 4 hole T :=
  golomb_tromino 2 hh

theorem base_8x8 {hole : Square} (hh : hole ∈ rect 8 8) : ∃ T, IsTiling 8 8 hole T :=
  golomb_tromino 3 hh

-- Base 7x7 (10 orbit reps)
def base_7_0_0 : List (ℕ × ℕ × Fin 4) := [(0, 5, 0), (0, 4, 3), (0, 2, 0), (0, 1, 3), (1, 0, 1), (2, 5, 0), (2, 4, 3), (2, 2, 2), (3, 0, 1), (3, 1, 2), (4, 5, 2), (5, 5, 1), (4, 3, 2), (5, 3, 1), (5, 0, 1), (5, 1, 2)]
def base_7_0_1 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 2, 1), (0, 3, 2), (0, 5, 2), (1, 4, 0), (2, 5, 0), (2, 0, 2), (3, 0, 1), (2, 2, 3), (4, 5, 2), (5, 5, 1), (3, 3, 2), (5, 0, 1), (5, 1, 2), (4, 2, 2), (5, 3, 0)]
def base_7_0_2 : List (ℕ × ℕ × Fin 4) := [(0, 0, 2), (1, 0, 1), (0, 5, 0), (0, 4, 3), (0, 2, 0), (2, 5, 0), (2, 4, 3), (2, 2, 2), (3, 0, 1), (3, 1, 2), (4, 5, 2), (5, 5, 1), (4, 3, 2), (5, 3, 1), (5, 0, 1), (5, 1, 2)]
def base_7_0_3 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 1, 2), (0, 5, 0), (0, 4, 3), (1, 2, 0), (2, 0, 2), (3, 0, 1), (2, 5, 0), (2, 4, 3), (3, 2, 3), (4, 5, 2), (5, 5, 1), (4, 3, 2), (5, 3, 1), (5, 0, 1), (5, 1, 2)]
def base_7_1_1 : List (ℕ × ℕ × Fin 4) := [(0, 0, 3), (0, 2, 1), (0, 3, 2), (0, 5, 2), (1, 4, 0), (2, 5, 0), (2, 0, 2), (3, 0, 1), (2, 2, 3), (4, 5, 2), (5, 5, 1), (3, 3, 2), (5, 0, 1), (5, 1, 2), (4, 2, 2), (5, 3, 0)]
def base_7_1_2 : List (ℕ × ℕ × Fin 4) := [(0, 2, 2), (0, 0, 2), (1, 0, 1), (0, 4, 1), (0, 5, 2), (2, 5, 0), (2, 4, 3), (2, 2, 2), (3, 0, 1), (3, 1, 2), (4, 5, 2), (5, 5, 1), (4, 3, 2), (5, 3, 1), (5, 0, 1), (5, 1, 2)]
def base_7_1_3 : List (ℕ × ℕ × Fin 4) := [(0, 3, 2), (0, 0, 1), (0, 1, 2), (0, 5, 2), (1, 4, 0), (2, 5, 0), (2, 0, 2), (3, 0, 1), (2, 2, 3), (4, 5, 2), (5, 5, 1), (3, 3, 2), (5, 0, 1), (5, 1, 2), (4, 2, 2), (5, 3, 0)]
def base_7_2_2 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 1, 2), (0, 3, 2), (1, 3, 1), (0, 5, 2), (1, 5, 1), (2, 0, 2), (3, 0, 1), (3, 2, 1), (3, 3, 2), (3, 5, 2), (4, 4, 0), (5, 5, 0), (5, 3, 1), (5, 0, 1), (5, 1, 2)]
def base_7_2_3 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 1, 2), (0, 3, 3), (0, 5, 2), (1, 4, 3), (2, 0, 1), (2, 1, 2), (2, 5, 2), (4, 0, 2), (5, 0, 1), (5, 2, 0), (4, 2, 3), (3, 3, 2), (3, 5, 1), (5, 4, 1), (5, 5, 2)]
def base_7_3_3 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 1, 2), (0, 3, 2), (1, 2, 0), (0, 5, 2), (1, 4, 0), (2, 5, 0), (3, 3, 0), (2, 0, 3), (3, 1, 2), (4, 0, 2), (5, 0, 1), (4, 5, 2), (5, 5, 1), (5, 2, 1), (5, 3, 2)]
-- Base 11x11 (21 orbit reps)
def base_11_0_0 : List (ℕ × ℕ × Fin 4) := [(0, 9, 0), (0, 8, 3), (0, 6, 0), (0, 5, 3), (0, 3, 0), (0, 2, 3), (0, 0, 0), (2, 0, 1), (2, 1, 2), (2, 3, 1), (2, 4, 2), (2, 6, 1), (2, 7, 2), (2, 9, 2), (3, 8, 0), (4, 9, 0), (4, 0, 1), (4, 1, 2), (4, 3, 1), (4, 4, 2), (4, 6, 2), (5, 5, 0), (5, 7, 0), (6, 0, 1), (6, 1, 2), (6, 3, 2), (7, 2, 0), (6, 9, 2), (8, 0, 2), (9, 0, 1), (9, 2, 1), (8, 3, 0), (9, 4, 0), (7, 5, 1), (7, 6, 2), (7, 8, 3), (8, 9, 2), (9, 9, 1), (9, 6, 1), (9, 7, 2)]
def base_11_0_1 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 2, 1), (0, 3, 2), (0, 5, 1), (0, 6, 2), (0, 8, 1), (0, 9, 2), (2, 0, 1), (2, 1, 2), (2, 3, 1), (2, 4, 2), (2, 6, 1), (2, 7, 2), (2, 9, 2), (3, 8, 0), (4, 9, 0), (4, 0, 1), (4, 1, 2), (4, 3, 1), (4, 4, 2), (4, 6, 2), (5, 5, 0), (5, 7, 0), (6, 0, 1), (6, 1, 2), (6, 3, 2), (7, 2, 0), (6, 9, 2), (8, 0, 2), (9, 0, 1), (9, 2, 1), (8, 3, 0), (9, 4, 0), (7, 5, 1), (7, 6, 2), (7, 8, 3), (8, 9, 2), (9, 9, 1), (9, 6, 1), (9, 7, 2)]
def base_11_0_2 : List (ℕ × ℕ × Fin 4) := [(0, 0, 2), (1, 0, 1), (0, 9, 0), (0, 8, 3), (0, 6, 0), (0, 5, 3), (0, 3, 2), (1, 2, 2), (2, 1, 0), (3, 0, 1), (2, 9, 0), (2, 8, 3), (2, 6, 0), (2, 5, 3), (2, 3, 0), (4, 9, 0), (4, 8, 3), (4, 6, 0), (4, 5, 3), (4, 3, 0), (4, 2, 3), (5, 0, 2), (6, 0, 1), (6, 2, 1), (6, 3, 2), (6, 5, 2), (7, 4, 0), (6, 7, 2), (7, 6, 0), (6, 9, 2), (7, 9, 1), (8, 8, 1), (9, 9, 0), (9, 7, 1), (8, 0, 2), (9, 0, 1), (8, 2, 2), (9, 2, 1), (9, 4, 1), (9, 5, 2)]
def base_11_0_3 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 1, 2), (0, 9, 0), (0, 8, 3), (0, 6, 0), (0, 5, 3), (0, 3, 0), (2, 0, 1), (2, 1, 2), (2, 3, 1), (2, 4, 2), (2, 6, 1), (2, 7, 2), (2, 9, 2), (3, 8, 0), (4, 9, 0), (4, 0, 1), (4, 1, 2), (4, 3, 1), (4, 4, 2), (4, 6, 2), (5, 5, 0), (5, 7, 0), (6, 0, 1), (6, 1, 2), (6, 3, 2), (7, 2, 0), (6, 9, 2), (8, 0, 2), (9, 0, 1), (9, 2, 1), (8, 3, 0), (9, 4, 0), (7, 5, 1), (7, 6, 2), (7, 8, 3), (8, 9, 2), (9, 9, 1), (9, 6, 1), (9, 7, 2)]
def base_11_0_4 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 1, 2), (0, 3, 1), (0, 5, 1), (0, 6, 2), (0, 8, 1), (0, 9, 2), (2, 0, 1), (2, 1, 2), (2, 3, 1), (2, 4, 2), (2, 6, 1), (2, 7, 2), (2, 9, 2), (3, 8, 0), (4, 9, 0), (4, 0, 1), (4, 1, 2), (4, 3, 1), (4, 4, 2), (4, 6, 2), (5, 5, 0), (5, 7, 0), (6, 0, 1), (6, 1, 2), (6, 3, 2), (7, 2, 0), (6, 9, 2), (8, 0, 2), (9, 0, 1), (9, 2, 1), (8, 3, 0), (9, 4, 0), (7, 5, 1), (7, 6, 2), (7, 8, 3), (8, 9, 2), (9, 9, 1), (9, 6, 1), (9, 7, 2)]
def base_11_0_5 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 1, 2), (0, 3, 2), (1, 2, 0), (0, 9, 0), (0, 8, 3), (0, 6, 2), (2, 0, 2), (3, 0, 1), (2, 9, 0), (2, 8, 3), (3, 2, 1), (2, 3, 0), (1, 5, 3), (2, 6, 2), (4, 9, 0), (4, 8, 3), (5, 0, 1), (5, 1, 2), (6, 9, 0), (6, 8, 3), (7, 0, 1), (7, 1, 2), (8, 9, 2), (9, 9, 1), (9, 0, 1), (9, 1, 2), (9, 3, 0), (8, 3, 3), (6, 3, 0), (5, 3, 3), (3, 4, 0), (3, 6, 1), (5, 5, 1), (5, 6, 2), (7, 5, 3), (7, 7, 1), (8, 6, 1), (9, 5, 1), (9, 7, 0)]
def base_11_1_1 : List (ℕ × ℕ × Fin 4) := [(0, 0, 3), (0, 2, 1), (0, 3, 2), (0, 5, 1), (0, 6, 2), (0, 8, 1), (0, 9, 2), (2, 0, 1), (2, 1, 2), (2, 3, 1), (2, 4, 2), (2, 6, 1), (2, 7, 2), (2, 9, 2), (3, 8, 0), (4, 9, 0), (4, 0, 1), (4, 1, 2), (4, 3, 1), (4, 4, 2), (4, 6, 2), (5, 5, 0), (5, 7, 0), (6, 0, 1), (6, 1, 2), (6, 3, 2), (7, 2, 0), (6, 9, 2), (8, 0, 2), (9, 0, 1), (9, 2, 1), (8, 3, 0), (9, 4, 0), (7, 5, 1), (7, 6, 2), (7, 8, 3), (8, 9, 2), (9, 9, 1), (9, 6, 1), (9, 7, 2)]
def base_11_1_2 : List (ℕ × ℕ × Fin 4) := [(0, 2, 2), (0, 0, 2), (1, 0, 1), (0, 4, 1), (0, 5, 2), (0, 7, 2), (1, 6, 0), (0, 9, 2), (1, 8, 0), (2, 9, 0), (3, 0, 1), (2, 1, 0), (2, 3, 1), (2, 4, 2), (4, 9, 0), (3, 8, 1), (3, 6, 2), (5, 0, 1), (4, 1, 0), (4, 3, 1), (4, 4, 2), (4, 6, 1), (5, 7, 0), (6, 9, 2), (7, 0, 1), (6, 1, 0), (6, 3, 1), (6, 4, 2), (6, 6, 1), (9, 0, 1), (8, 1, 0), (9, 2, 0), (8, 3, 2), (9, 4, 0), (8, 5, 2), (9, 6, 0), (7, 7, 0), (7, 9, 1), (9, 8, 1), (9, 9, 2)]
def base_11_1_3 : List (ℕ × ℕ × Fin 4) := [(0, 3, 2), (0, 0, 1), (0, 1, 2), (0, 5, 1), (0, 6, 2), (0, 8, 1), (0, 9, 2), (2, 0, 1), (2, 1, 2), (2, 3, 1), (2, 4, 2), (2, 6, 1), (2, 7, 2), (2, 9, 2), (3, 8, 0), (4, 9, 0), (4, 0, 1), (4, 1, 2), (4, 3, 1), (4, 4, 2), (4, 6, 2), (5, 5, 0), (5, 7, 0), (6, 0, 1), (6, 1, 2), (6, 3, 2), (7, 2, 0), (6, 9, 2), (8, 0, 2), (9, 0, 1), (9, 2, 1), (8, 3, 0), (9, 4, 0), (7, 5, 1), (7, 6, 2), (7, 8, 3), (8, 9, 2), (9, 9, 1), (9, 6, 1), (9, 7, 2)]
def base_11_1_4 : List (ℕ × ℕ × Fin 4) := [(0, 4, 2), (0, 0, 2), (1, 0, 1), (0, 2, 2), (1, 2, 1), (0, 6, 1), (0, 7, 2), (0, 9, 2), (1, 8, 0), (2, 9, 0), (3, 0, 1), (3, 1, 2), (4, 9, 0), (3, 8, 1), (2, 6, 0), (2, 5, 3), (2, 3, 0), (5, 0, 1), (5, 1, 2), (4, 3, 1), (4, 4, 2), (4, 6, 2), (5, 5, 0), (5, 7, 0), (6, 9, 2), (7, 0, 1), (7, 1, 2), (6, 3, 2), (7, 3, 1), (7, 5, 1), (7, 6, 2), (7, 8, 3), (8, 9, 2), (9, 9, 1), (9, 0, 1), (9, 1, 2), (9, 3, 1), (9, 4, 2), (9, 6, 1), (9, 7, 2)]
def base_11_1_5 : List (ℕ × ℕ × Fin 4) := [(0, 5, 2), (0, 0, 1), (0, 1, 2), (0, 3, 2), (1, 2, 0), (0, 7, 2), (1, 6, 0), (0, 9, 2), (1, 8, 0), (2, 9, 0), (2, 0, 2), (3, 0, 1), (3, 2, 1), (2, 3, 0), (2, 5, 1), (4, 9, 0), (3, 8, 1), (3, 6, 0), (5, 0, 1), (5, 1, 2), (6, 9, 0), (5, 8, 1), (5, 6, 0), (4, 5, 1), (4, 3, 0), (7, 0, 1), (7, 1, 2), (6, 3, 1), (6, 4, 2), (8, 9, 2), (9, 9, 1), (7, 7, 2), (7, 5, 0), (8, 6, 0), (9, 7, 0), (9, 5, 1), (8, 3, 2), (9, 3, 1), (9, 0, 1), (9, 1, 2)]
def base_11_2_2 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 1, 2), (0, 3, 1), (0, 4, 2), (0, 6, 1), (0, 7, 2), (0, 9, 2), (1, 8, 0), (2, 9, 0), (2, 0, 2), (3, 0, 1), (4, 9, 0), (3, 8, 1), (2, 6, 0), (2, 5, 3), (2, 3, 2), (3, 2, 2), (4, 1, 0), (5, 0, 1), (6, 9, 0), (5, 8, 1), (4, 6, 0), (4, 5, 3), (4, 3, 0), (7, 0, 1), (6, 1, 0), (6, 3, 1), (6, 4, 2), (6, 6, 2), (7, 5, 0), (7, 7, 0), (8, 9, 2), (9, 9, 1), (9, 0, 1), (8, 1, 0), (9, 2, 0), (8, 3, 2), (9, 4, 0), (9, 6, 1), (9, 7, 2)]
def base_11_2_3 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 1, 2), (0, 3, 1), (0, 4, 2), (0, 6, 1), (0, 7, 2), (0, 9, 2), (1, 8, 0), (2, 9, 0), (2, 0, 1), (2, 1, 2), (4, 0, 1), (4, 1, 2), (4, 9, 0), (3, 8, 1), (2, 6, 0), (2, 5, 3), (2, 3, 0), (4, 3, 1), (4, 4, 2), (4, 6, 2), (5, 5, 0), (5, 7, 0), (6, 0, 1), (6, 1, 2), (6, 3, 2), (7, 2, 0), (6, 9, 2), (8, 0, 2), (9, 0, 1), (9, 2, 1), (8, 3, 0), (9, 4, 0), (7, 5, 1), (7, 6, 2), (7, 8, 3), (8, 9, 2), (9, 9, 1), (9, 6, 1), (9, 7, 2)]
def base_11_2_4 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 1, 2), (0, 3, 1), (0, 4, 2), (0, 6, 1), (0, 7, 2), (0, 9, 2), (1, 8, 0), (2, 9, 0), (2, 0, 1), (2, 1, 2), (2, 3, 1), (2, 5, 1), (2, 6, 2), (3, 7, 0), (4, 0, 1), (4, 1, 2), (4, 3, 1), (4, 4, 2), (4, 6, 1), (4, 9, 2), (6, 0, 1), (6, 1, 2), (6, 3, 1), (6, 4, 2), (6, 6, 1), (5, 7, 0), (5, 9, 1), (7, 9, 0), (7, 8, 3), (8, 0, 2), (9, 0, 1), (8, 2, 2), (9, 2, 1), (8, 4, 2), (9, 4, 1), (8, 6, 2), (9, 6, 1), (9, 8, 1), (9, 9, 2)]
def base_11_2_5 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 1, 2), (0, 3, 1), (0, 4, 2), (0, 6, 1), (0, 7, 2), (0, 9, 2), (1, 8, 0), (2, 9, 0), (2, 0, 1), (2, 1, 2), (2, 3, 2), (3, 2, 0), (4, 0, 2), (5, 0, 1), (4, 9, 0), (3, 8, 1), (2, 6, 2), (5, 2, 1), (4, 3, 0), (3, 5, 2), (4, 5, 1), (4, 7, 1), (6, 9, 0), (6, 8, 3), (6, 6, 0), (6, 5, 3), (6, 3, 0), (7, 0, 1), (7, 1, 2), (8, 9, 2), (9, 9, 1), (8, 7, 2), (9, 7, 1), (8, 5, 2), (9, 5, 1), (8, 3, 2), (9, 3, 1), (9, 0, 1), (9, 1, 2)]
def base_11_3_3 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 1, 2), (0, 3, 1), (0, 4, 2), (2, 3, 2), (0, 6, 1), (0, 7, 2), (0, 9, 2), (1, 8, 0), (2, 9, 0), (2, 0, 1), (2, 1, 2), (2, 5, 1), (2, 6, 2), (3, 7, 0), (4, 0, 1), (4, 1, 2), (4, 3, 1), (4, 4, 2), (4, 6, 1), (4, 9, 2), (6, 0, 1), (6, 1, 2), (6, 3, 1), (6, 4, 2), (6, 6, 1), (5, 7, 0), (5, 9, 1), (7, 9, 0), (7, 8, 3), (8, 0, 2), (9, 0, 1), (8, 2, 2), (9, 2, 1), (8, 4, 2), (9, 4, 1), (8, 6, 2), (9, 6, 1), (9, 8, 1), (9, 9, 2)]
def base_11_3_4 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 1, 2), (0, 3, 1), (0, 4, 2), (2, 4, 2), (0, 6, 1), (0, 7, 2), (0, 9, 2), (1, 8, 0), (2, 9, 0), (2, 0, 2), (3, 0, 1), (2, 2, 2), (3, 2, 1), (2, 6, 2), (3, 5, 0), (3, 7, 0), (4, 3, 0), (4, 9, 2), (5, 0, 1), (5, 1, 2), (7, 0, 1), (7, 1, 2), (6, 3, 1), (5, 4, 0), (5, 6, 1), (5, 7, 2), (5, 9, 1), (7, 9, 0), (7, 8, 3), (7, 6, 0), (7, 5, 3), (9, 0, 1), (9, 1, 2), (8, 3, 2), (9, 3, 1), (9, 5, 1), (9, 6, 2), (9, 8, 1), (9, 9, 2)]
def base_11_3_5 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 1, 2), (0, 3, 1), (0, 4, 2), (0, 6, 1), (0, 7, 2), (2, 5, 2), (0, 9, 2), (1, 8, 0), (2, 7, 1), (2, 9, 0), (2, 0, 1), (2, 1, 2), (2, 3, 2), (3, 2, 0), (4, 0, 2), (5, 0, 1), (4, 9, 0), (4, 8, 3), (4, 6, 0), (4, 5, 3), (4, 3, 0), (5, 2, 1), (6, 9, 0), (6, 8, 3), (6, 6, 0), (6, 5, 3), (6, 3, 0), (7, 0, 1), (7, 1, 2), (8, 9, 2), (9, 9, 1), (8, 7, 2), (9, 7, 1), (8, 5, 2), (9, 5, 1), (8, 3, 2), (9, 3, 1), (9, 0, 1), (9, 1, 2)]
def base_11_4_4 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 1, 2), (0, 3, 1), (0, 4, 2), (0, 6, 1), (0, 7, 2), (0, 9, 2), (1, 8, 0), (2, 9, 0), (2, 0, 1), (2, 1, 2), (2, 3, 1), (2, 4, 2), (2, 6, 2), (3, 5, 0), (3, 7, 0), (4, 0, 1), (4, 1, 2), (4, 3, 1), (4, 9, 2), (6, 0, 1), (6, 1, 2), (6, 3, 1), (5, 4, 0), (5, 6, 1), (5, 7, 2), (5, 9, 1), (7, 9, 0), (7, 8, 3), (7, 6, 2), (7, 4, 0), (8, 5, 0), (9, 4, 1), (9, 6, 0), (8, 0, 2), (9, 0, 1), (8, 2, 2), (9, 2, 1), (9, 8, 1), (9, 9, 2)]
def base_11_4_5 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 1, 2), (0, 3, 1), (0, 4, 2), (0, 6, 1), (0, 7, 2), (0, 9, 2), (1, 8, 0), (2, 9, 0), (2, 0, 1), (2, 1, 2), (2, 3, 1), (2, 4, 2), (2, 6, 2), (3, 6, 1), (3, 8, 1), (4, 9, 0), (4, 0, 1), (4, 1, 2), (4, 3, 2), (5, 2, 0), (6, 0, 2), (7, 0, 1), (6, 9, 0), (5, 8, 1), (5, 6, 0), (5, 5, 3), (6, 3, 0), (7, 2, 1), (8, 9, 2), (9, 9, 1), (7, 7, 0), (7, 6, 3), (7, 4, 0), (9, 0, 1), (9, 1, 2), (9, 3, 1), (9, 4, 2), (9, 6, 1), (9, 7, 2)]
def base_11_5_5 : List (ℕ × ℕ × Fin 4) := [(0, 0, 1), (0, 1, 2), (0, 3, 1), (0, 4, 2), (0, 6, 1), (0, 7, 2), (0, 9, 2), (1, 8, 0), (2, 9, 0), (2, 0, 1), (2, 1, 2), (2, 3, 1), (2, 4, 2), (2, 6, 2), (3, 5, 0), (3, 7, 0), (4, 0, 1), (4, 1, 2), (4, 3, 2), (5, 2, 0), (4, 9, 2), (6, 0, 2), (7, 0, 1), (7, 2, 1), (6, 3, 0), (9, 0, 1), (9, 1, 2), (9, 3, 1), (9, 9, 0), (5, 5, 0), (5, 7, 1), (5, 8, 2), (6, 9, 0), (8, 9, 3), (7, 7, 0), (7, 6, 3), (7, 4, 0), (9, 4, 2), (9, 6, 1), (9, 7, 2)]


theorem base_7x7 {hole : Square} (hh : hole ∈ rect 7 7) : ∃ T, IsTiling 7 7 hole T := by
  refine reduce_to_octant ?_ hh
  intro r c hrc hc
  have hr : r ≤ 3 := by omega
  have hc' : c ≤ 3 := by omega
  interval_cases r <;> interval_cases c <;> try omega
  · exact isTiling_of_check (ts := base_7_0_0) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_7_0_1) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_7_0_2) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_7_0_3) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_7_1_1) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_7_1_2) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_7_1_3) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_7_2_2) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_7_2_3) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_7_3_3) (by decide) (by decide +kernel)

theorem base_11x11 {hole : Square} (hh : hole ∈ rect 11 11) : ∃ T, IsTiling 11 11 hole T := by
  refine reduce_to_octant ?_ hh
  intro r c hrc hc
  have hr : r ≤ 5 := by omega
  have hc' : c ≤ 5 := by omega
  interval_cases r <;> interval_cases c <;> try omega
  · exact isTiling_of_check (ts := base_11_0_0) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_0_1) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_0_2) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_0_3) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_0_4) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_0_5) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_1_1) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_1_2) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_1_3) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_1_4) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_1_5) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_2_2) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_2_3) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_2_4) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_2_5) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_3_3) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_3_4) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_3_5) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_4_4) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_4_5) (by decide) (by decide +kernel)
  · exact isTiling_of_check (ts := base_11_5_5) (by decide) (by decide +kernel)

/-! ## All non-exceptional rectangles by peeling strips of width 3 or 6 -/

private lemma peel_step3_cols {m n : ℕ} (hm : 2 ≤ m) (he : Even m) (_h0 : 4 ≤ n)
    (hbase : ∀ hole ∈ rect m n, ∃ T, IsTiling m n hole T)
    {k : ℕ} (hk : n ≤ k) (hmod : k % 3 = n % 3) :
    ∀ hole ∈ rect m k, ∃ T, IsTiling m k hole T := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : k = n
    · subst h; exact hbase
    · have hk' : n + 3 ≤ k := by omega
      exact peel_cols (w := 3) (by omega) (tile_even_3 hm he) (ih (k - 3) (by omega) (by omega) (by omega))

private lemma peel_step6_cols {m n : ℕ} (hm : 2 ≤ m) (_h0 : 7 ≤ n)
    (hbase : ∀ hole ∈ rect m n, ∃ T, IsTiling m n hole T)
    {k : ℕ} (hk : n ≤ k) (hmod : k % 6 = n % 6) :
    ∀ hole ∈ rect m k, ∃ T, IsTiling m k hole T := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : k = n
    · subst h; exact hbase
    · have hk' : n + 6 ≤ k := by omega
      exact peel_cols (w := 6) (by omega) (tile_any_6 hm) (ih (k - 6) (by omega) (by omega) (by omega))

private lemma rect_mod1_even {m n : ℕ} (hm : 4 ≤ m) (he : Even m) (hm3 : m % 3 = 1)
    (hn : 4 ≤ n) (hn3 : n % 3 = 1) :
    ∀ hole ∈ rect m n, ∃ T, IsTiling m n hole T := by
  have hrow : ∀ hole ∈ rect m 4, ∃ T, IsTiling m 4 hole T := fun hole hh => by
    apply exists_isTiling_swap
    exact peel_step3_cols (m := 4) (n := 4) (by norm_num) (by decide) (by norm_num)
      (@base_4x4) hm (by omega) hole.swap (mem_rect.2 ⟨(mem_rect.1 hh).2, (mem_rect.1 hh).1⟩)
  exact peel_step3_cols (m := m) (n := 4) (by omega) he (by norm_num) hrow hn (by omega)

private lemma rect_mod1_odd {m n : ℕ} (hm : 7 ≤ m) (ho : Odd m) (hm3 : m % 3 = 1)
    (hn : 7 ≤ n) (hno : Odd n) (hn3 : n % 3 = 1) :
    ∀ hole ∈ rect m n, ∃ T, IsTiling m n hole T := by
  have hm6 : m % 6 = 1 := by obtain ⟨k, rfl⟩ := ho; omega
  have hn6 : n % 6 = 1 := by obtain ⟨k, rfl⟩ := hno; omega
  have hrow : ∀ hole ∈ rect m 7, ∃ T, IsTiling m 7 hole T := fun hole hh => by
    apply exists_isTiling_swap
    exact peel_step6_cols (m := 7) (n := 7) (by norm_num) (by norm_num)
      (@base_7x7) hm (by omega) hole.swap (mem_rect.2 ⟨(mem_rect.1 hh).2, (mem_rect.1 hh).1⟩)
  exact peel_step6_cols (m := m) (n := 7) (by omega) (by norm_num) hrow hn (by omega)

private lemma rect_mod2_even {m n : ℕ} (hm : 8 ≤ m) (he : Even m) (hm3 : m % 3 = 2)
    (hn : 8 ≤ n) (hn3 : n % 3 = 2) :
    ∀ hole ∈ rect m n, ∃ T, IsTiling m n hole T := by
  have hrow : ∀ hole ∈ rect m 8, ∃ T, IsTiling m 8 hole T := fun hole hh => by
    apply exists_isTiling_swap
    exact peel_step3_cols (m := 8) (n := 8) (by norm_num) (by decide) (by norm_num)
      (@base_8x8) hm (by omega) hole.swap (mem_rect.2 ⟨(mem_rect.1 hh).2, (mem_rect.1 hh).1⟩)
  exact peel_step3_cols (m := m) (n := 8) (by omega) he (by norm_num) hrow hn (by omega)

private lemma rect_mod2_odd {m n : ℕ} (hm : 11 ≤ m) (ho : Odd m) (hm3 : m % 3 = 2)
    (hn : 11 ≤ n) (hno : Odd n) (hn3 : n % 3 = 2) :
    ∀ hole ∈ rect m n, ∃ T, IsTiling m n hole T := by
  have hm6 : m % 6 = 5 := by obtain ⟨k, rfl⟩ := ho; omega
  have hn6 : n % 6 = 5 := by obtain ⟨k, rfl⟩ := hno; omega
  have hrow : ∀ hole ∈ rect m 11, ∃ T, IsTiling m 11 hole T := fun hole hh => by
    apply exists_isTiling_swap
    exact peel_step6_cols (m := 11) (n := 11) (by norm_num) (by norm_num)
      (@base_11x11) hm (by omega) hole.swap (mem_rect.2 ⟨(mem_rect.1 hh).2, (mem_rect.1 hh).1⟩)
  exact peel_step6_cols (m := m) (n := 11) (by omega) (by norm_num) hrow hn (by omega)

/-- **All non-exceptional deficient rectangles** (`m, n ≥ 4`, neither `5`, `3 ∣ mn - 1`). -/
theorem deficient_rectangle {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) (hm5 : m ≠ 5) (hn5 : n ≠ 5)
    (hmod : m * n % 3 = 1) :
    ∀ hole ∈ rect m n, ∃ T, IsTiling m n hole T := by
  have hcases : (m % 3 = 1 ∧ n % 3 = 1) ∨ (m % 3 = 2 ∧ n % 3 = 2) := by
    have hmul : (m % 3) * (n % 3) % 3 = 1 := by simpa [Nat.mul_mod] using hmod
    have hm' : m % 3 < 3 := Nat.mod_lt m (by omega)
    have hn' : n % 3 < 3 := Nat.mod_lt n (by omega)
    have : ∀ a < 3, ∀ b < 3, a * b % 3 = 1 → (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by decide
    exact this (m % 3) hm' (n % 3) hn' hmul
  rcases hcases with ⟨hm3, hn3⟩ | ⟨hm3, hn3⟩
  · rcases Nat.even_or_odd m with hme | hmo
    · exact rect_mod1_even hm hme hm3 hn hn3
    · rcases Nat.even_or_odd n with hne | hno
      · intro hole hh
        exact exists_isTiling_swap
          (rect_mod1_even hn hne hn3 hm hm3 hole.swap (mem_rect.2 ⟨(mem_rect.1 hh).2, (mem_rect.1 hh).1⟩))
      · have hm7 : 7 ≤ m := by obtain ⟨k, rfl⟩ := hmo; omega
        have hn7 : 7 ≤ n := by obtain ⟨k, rfl⟩ := hno; omega
        exact rect_mod1_odd hm7 hmo hm3 hn7 hno hn3
  · rcases Nat.even_or_odd m with hme | hmo
    · have hm8 : 8 ≤ m := by obtain ⟨k, rfl⟩ := hme; omega
      have hn8 : 8 ≤ n := by omega
      exact rect_mod2_even hm8 hme hm3 hn8 hn3
    · rcases Nat.even_or_odd n with hne | hno
      · intro hole hh
        have hn8 : 8 ≤ n := by obtain ⟨k, rfl⟩ := hne; omega
        have hm8 : 8 ≤ m := by omega
        exact exists_isTiling_swap
          (rect_mod2_even hn8 hne hn3 hm8 hm3 hole.swap (mem_rect.2 ⟨(mem_rect.1 hh).2, (mem_rect.1 hh).1⟩))
      · have hm11 : 11 ≤ m := by obtain ⟨k, rfl⟩ := hmo; omega
        have hn11 : 11 ≤ n := by obtain ⟨k, rfl⟩ := hno; omega
        exact rect_mod2_odd hm11 hmo hm3 hn11 hno hn3

/-! ## The two exact geometric obstructions (`2 × n` for `n ≥ 3`, and `5 × n` for `n ≥ 2`) -/

/-- For any L-tromino `B`, it lies inside a `2 × 2` block `[r, r+1] × [c, c+1]`. -/
private lemma isLTromino_mem_block {B : Finset Square} (hB : IsLTromino B) :
    ∃ r c : ℕ, ∀ p ∈ B, (p.1 = r ∨ p.1 = r + 1) ∧ (p.2 = c ∨ p.2 = c + 1) := by
  rcases hB with ⟨r, c, h | h | h | h⟩ <;> subst h <;> refine ⟨r, c, ?_⟩ <;>
    intro p hp <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hp <;>
    rcases hp with rfl | rfl | rfl <;> omega

/-- Any L-tromino containing `(r₀, c₀)` has one of 12 explicit shapes. -/
private lemma lTromino_at {B : Finset Square} (hB : IsLTromino B) {r₀ c₀ : ℕ} (hp : (r₀, c₀) ∈ B) :
    ∃ r c : ℕ, (r = r₀ ∨ r + 1 = r₀) ∧ (c = c₀ ∨ c + 1 = c₀) ∧
      (B = {(r, c + 1), (r + 1, c), (r + 1, c + 1)} ∨
       B = {(r, c), (r + 1, c), (r + 1, c + 1)} ∨
       B = {(r, c), (r, c + 1), (r + 1, c + 1)} ∨
       B = {(r, c), (r, c + 1), (r + 1, c)}) := by
  rcases hB with ⟨r, c, h | h | h | h⟩
  · have hmem := hp; rw [h] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    exact ⟨r, c, by omega, by omega, Or.inl h⟩
  · have hmem := hp; rw [h] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    exact ⟨r, c, by omega, by omega, Or.inr (Or.inl h)⟩
  · have hmem := hp; rw [h] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    exact ⟨r, c, by omega, by omega, Or.inr (Or.inr (Or.inl h))⟩
  · have hmem := hp; rw [h] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    exact ⟨r, c, by omega, by omega, Or.inr (Or.inr (Or.inr h))⟩

/-- On a `2 × n` board (`n ≥ 3`), removing `(0, 2)` leaves a `2 × 2` corner `{(0,0),(0,1),(1,0),(1,1)}`
with only one exit `(1, 2)` — a forced count mismatch modulo 3! -/
theorem no_tiling_two_by_ge_three {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ T, IsTiling 2 n (0, 2) T := by
  rintro ⟨T, hT⟩
  rw [isTiling_iff_existsUnique] at hT
  obtain ⟨hL, hsub, huniq⟩ := hT
  have hcross_shape : ∀ B ∈ T, (∃ p ∈ B, p.2 < 2) → (∃ q ∈ B, 2 ≤ q.2) →
      B = {(0, 1), (1, 1), (1, 2)} := by
    intro B hBT ⟨⟨px, py⟩, hp, hplt⟩ ⟨⟨qx, qy⟩, hq, hqge⟩
    dsimp at hplt hqge
    obtain ⟨r, c, h | h | h | h⟩ := hL B hBT
    · have hp' := hp; have hq' := hq; rw [h] at hp' hq'
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp' hq'
      have hb1 := (hsub B hBT (r + 1, c) (by rw [h]; simp)).1
      have : r = 0 ∧ c = 1 := by omega
      rcases this with ⟨rfl, rfl⟩
      exact absurd rfl (hsub B hBT (0, 2) (by rw [h]; simp)).2.2
    · have hp' := hp; have hq' := hq; rw [h] at hp' hq'
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp' hq'
      have hb1 := (hsub B hBT (r + 1, c) (by rw [h]; simp)).1
      have : r = 0 ∧ c = 1 := by omega
      rcases this with ⟨rfl, rfl⟩
      exact h
    · have hp' := hp; have hq' := hq; rw [h] at hp' hq'
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp' hq'
      have hb1 := (hsub B hBT (r + 1, c + 1) (by rw [h]; simp)).1
      have : r = 0 ∧ c = 1 := by omega
      rcases this with ⟨rfl, rfl⟩
      exact absurd rfl (hsub B hBT (0, 2) (by rw [h]; simp)).2.2
    · have hp' := hp; have hq' := hq; rw [h] at hp' hq'
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp' hq'
      have hb1 := (hsub B hBT (r + 1, c) (by rw [h]; simp)).1
      have : r = 0 ∧ c = 1 := by omega
      rcases this with ⟨rfl, rfl⟩
      exact absurd rfl (hsub B hBT (0, 2) (by rw [h]; simp)).2.2
  obtain ⟨Bc, ⟨hBcT, hBc12⟩, hBc_uniq⟩ := huniq 1 (by omega) 2 (by omega) (by decide)
  have hsum_eq : ∑ B ∈ T, (B.filter fun p => p.2 < 2).card = 4 := by
    have hbij : (T.biUnion fun B => B.filter fun p => p.2 < 2) = rect 2 2 := by
      ext ⟨x, y⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, mem_rect]
      constructor
      · rintro ⟨B, hBT, hxyB, hy⟩
        exact ⟨(hsub B hBT (x, y) hxyB).1, hy⟩
      · rintro ⟨hx, hy⟩
        obtain ⟨B, ⟨hBT, hxyB⟩, _⟩ := huniq x hx y (by omega) (fun e => by
          have := congrArg Prod.snd e; dsimp at this; omega)
        exact ⟨B, hBT, hxyB, hy⟩
    have hpd : (T : Set (Finset Square)).PairwiseDisjoint (fun B => B.filter fun p => p.2 < 2) := by
      intro B₁ h₁ B₂ h₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have hp₁' := (Finset.mem_filter.1 hp₁).1
      have hp₂' := (Finset.mem_filter.1 hp₂).1
      have ⟨h1, h2, h3⟩ := hsub B₁ h₁ p hp₁'
      obtain ⟨_, _, hu⟩ := huniq p.1 h1 p.2 h2 h3
      exact hne ((hu B₁ ⟨h₁, hp₁'⟩).trans (hu B₂ ⟨h₂, hp₂'⟩).symm)
    have hcard := Finset.card_biUnion hpd
    rw [hbij, card_rect] at hcard
    exact hcard.symm
  have hsum_mod : (∑ B ∈ T, (B.filter fun p => p.2 < 2).card) % 3 =
      ((Bc.filter fun p => p.2 < 2).card) % 3 := by
    rw [← Finset.add_sum_erase T _ hBcT]
    have hrest : ∀ B ∈ T.erase Bc, (B.filter fun p => p.2 < 2).card % 3 = 0 := by
      intro B hB
      have hBT := (Finset.mem_erase.1 hB).2
      have hBne := (Finset.mem_erase.1 hB).1
      by_cases h1 : ∃ p ∈ B, p.2 < 2
      · by_cases h2 : ∃ q ∈ B, 2 ≤ q.2
        · have hs := hcross_shape B hBT h1 h2
          have h12 : (1, 2) ∈ B := by rw [hs]; simp
          exact absurd (hBc_uniq B ⟨hBT, h12⟩) hBne
        · push Not at h2
          have : B.filter (fun p => p.2 < 2) = B := Finset.filter_eq_self.2 h2
          rw [this, isLTromino_card (hL B hBT)]
      · push Not at h1
        have hfe : B.filter (fun p => p.2 < 2) = ∅ := Finset.filter_eq_empty_iff.2 fun p hp => by
          have := h1 p hp; omega
        rw [hfe]; simp
    obtain ⟨k, hk⟩ := Finset.dvd_sum fun B hB => Nat.dvd_of_mod_eq_zero (hrest B hB)
    rw [hk]; omega
  rw [hsum_eq] at hsum_mod
  by_cases h1 : ∃ p ∈ Bc, p.2 < 2
  · have hs := hcross_shape Bc hBcT h1 ⟨(1, 2), hBc12, le_rfl⟩
    rw [hs] at hsum_mod
    have : (({(0, 1), (1, 1), (1, 2)} : Finset Square).filter fun p => p.2 < 2).card = 2 := by decide
    rw [this] at hsum_mod; norm_num at hsum_mod
  · push Not at h1
    have hfe : Bc.filter (fun p => p.2 < 2) = ∅ := Finset.filter_eq_empty_iff.2 fun p hp => by
      have := h1 p hp; omega
    rw [hfe] at hsum_mod; simp at hsum_mod

/-- On a `5 × n` board (`n ≥ 2`), removing `(2, 1)` leaves NO L-tromino tiling:
the tile on `(2, 0)` must cover either `(1, 0), (1, 1)` (isolating `(0, 0)`) or
`(3, 0), (3, 1)` (isolating `(4, 0)`). -/
theorem no_tiling_five_by_ge_two {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ T, IsTiling 5 n (2, 1) T := by
  rintro ⟨T, hT⟩
  rw [isTiling_iff_existsUnique] at hT
  obtain ⟨hL, hsub, huniq⟩ := hT
  obtain ⟨B₀, ⟨hB₀T, h20⟩, _⟩ := huniq 2 (by omega) 0 (by omega) (by decide)
  obtain ⟨r₀, c₀, hr₀, hc₀, hsh₀⟩ := lTromino_at (hL B₀ hB₀T) h20
  have hc0 : c₀ = 0 := by omega
  subst hc0
  -- The tile covering `(0, 0)` must contain `(1, 0)` or `(1, 1)`.
  have top_dead : (1, 0) ∈ B₀ → (1, 1) ∈ B₀ → False := by
    intro h10 h11
    obtain ⟨B₁, ⟨hB₁T, h00⟩, _⟩ := huniq 0 (by omega) 0 (by omega) (by decide)
    have hne : B₁ ≠ B₀ := fun e => by
      subst e
      obtain ⟨r, c, hblk⟩ := isLTromino_mem_block (hL B₁ hB₁T)
      have := hblk (0, 0) h00; have := hblk (2, 0) h20; omega
    obtain ⟨r₁, c₁, hr₁, hc₁, hsh₁⟩ := lTromino_at (hL B₁ hB₁T) h00
    have hr1 : r₁ = 0 := by omega
    have hc1 : c₁ = 0 := by omega
    subst hr1; subst hc1
    rcases hsh₁ with h | h | h | h
    · rw [h] at h00; simp at h00
    · obtain ⟨_, _, hu⟩ := huniq 1 (by omega) 0 (by omega) (by decide)
      exact hne ((hu B₁ ⟨hB₁T, by rw [h]; simp⟩).trans (hu B₀ ⟨hB₀T, h10⟩).symm)
    · obtain ⟨_, _, hu⟩ := huniq 1 (by omega) 1 (by omega) (by decide)
      exact hne ((hu B₁ ⟨hB₁T, by rw [h]; simp⟩).trans (hu B₀ ⟨hB₀T, h11⟩).symm)
    · obtain ⟨_, _, hu⟩ := huniq 1 (by omega) 0 (by omega) (by decide)
      exact hne ((hu B₁ ⟨hB₁T, by rw [h]; simp⟩).trans (hu B₀ ⟨hB₀T, h10⟩).symm)
  -- The tile covering `(4, 0)` must contain `(3, 0)` or `(3, 1)`.
  have bot_dead : (3, 0) ∈ B₀ → (3, 1) ∈ B₀ → False := by
    intro h30 h31
    obtain ⟨B₁, ⟨hB₁T, h40⟩, _⟩ := huniq 4 (by omega) 0 (by omega) (by decide)
    have hne : B₁ ≠ B₀ := fun e => by
      subst e
      obtain ⟨r, c, hblk⟩ := isLTromino_mem_block (hL B₁ hB₁T)
      have := hblk (4, 0) h40; have := hblk (2, 0) h20; omega
    obtain ⟨r₁, c₁, hr₁, hc₁, hsh₁⟩ := lTromino_at (hL B₁ hB₁T) h40
    have hc1 : c₁ = 0 := by omega
    subst hc1
    have hr1 : r₁ = 3 := by
      rcases hsh₁ with h | h | h | h
      · have := (hsub B₁ hB₁T (r₁ + 1, 0) (by rw [h]; simp)).1; omega
      · have := (hsub B₁ hB₁T (r₁ + 1, 0) (by rw [h]; simp)).1; omega
      · have := (hsub B₁ hB₁T (r₁ + 1, 1) (by rw [h]; simp)).1; omega
      · have := (hsub B₁ hB₁T (r₁ + 1, 0) (by rw [h]; simp)).1; omega
    subst hr1
    rcases hsh₁ with h | h | h | h
    · obtain ⟨_, _, hu⟩ := huniq 3 (by omega) 1 (by omega) (by decide)
      exact hne ((hu B₁ ⟨hB₁T, by rw [h]; simp⟩).trans (hu B₀ ⟨hB₀T, h31⟩).symm)
    · obtain ⟨_, _, hu⟩ := huniq 3 (by omega) 0 (by omega) (by decide)
      exact hne ((hu B₁ ⟨hB₁T, by rw [h]; simp⟩).trans (hu B₀ ⟨hB₀T, h30⟩).symm)
    · rw [h] at h40; simp at h40
    · obtain ⟨_, _, hu⟩ := huniq 3 (by omega) 0 (by omega) (by decide)
      exact hne ((hu B₁ ⟨hB₁T, by rw [h]; simp⟩).trans (hu B₀ ⟨hB₀T, h30⟩).symm)
  rcases hr₀ with rfl | h' <;> rcases hsh₀ with h | h | h | h
  · exact absurd rfl (hsub B₀ hB₀T (2, 1) (by rw [h]; simp)).2.2
  · exact bot_dead (by rw [h]; simp) (by rw [h]; simp)
  · exact absurd rfl (hsub B₀ hB₀T (2, 1) (by rw [h]; simp)).2.2
  · exact absurd rfl (hsub B₀ hB₀T (2, 1) (by rw [h]; simp)).2.2
  · have hr1 : r₀ = 1 := by omega
    subst hr1
    exact absurd rfl (hsub B₀ hB₀T (2, 1) (by rw [h]; simp)).2.2
  · have hr1 : r₀ = 1 := by omega
    subst hr1
    exact absurd rfl (hsub B₀ hB₀T (2, 1) (by rw [h]; simp)).2.2
  · have hr1 : r₀ = 1 := by omega
    subst hr1
    exact absurd rfl (hsub B₀ hB₀T (2, 1) (by rw [h]; simp)).2.2
  · have hr1 : r₀ = 1 := by omega
    subst hr1
    exact top_dead (by rw [h]; simp) (by rw [h]; simp)

/-- **Deficient Rectangle Theorem (Ash and Golomb, 2004).** For `2 ≤ m ≤ n`, an `m × n`
board with any single square removed can be tiled by L-trominoes if and only if `3 ∣ (m * n - 1)`,
`m = 2 → n = 2`, and `m ≠ 5`. -/
theorem ash_golomb_iff {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (∀ hole ∈ rect m n, ∃ T, IsTiling m n hole T) ↔
      m * n % 3 = 1 ∧ (m = 2 → n = 2) ∧ m ≠ 5 := by
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · have h0 : (0, 0) ∈ rect m n := mem_rect.2 ⟨by omega, by omega⟩
      obtain ⟨T, hT⟩ := hall (0, 0) h0
      have hdvd := three_dvd_of_isTiling h0 hT
      have hpos : 1 ≤ m * n := Nat.mul_pos (by omega) (by omega)
      omega
    · rintro rfl
      by_contra hne
      exact no_tiling_two_by_ge_three (by omega) (hall (0, 2) (mem_rect.2 ⟨by omega, by omega⟩))
    · rintro rfl
      exact no_tiling_five_by_ge_two (by omega) (hall (2, 1) (mem_rect.2 ⟨by omega, by omega⟩))
  · rintro ⟨hmod, h2, h5⟩
    by_cases hm2 : m = 2
    · subst hm2
      have hn2 : n = 2 := h2 rfl
      subst hn2
      intro hole hh
      exact golomb_tromino 1 hh
    · by_cases hm3 : m = 3
      · subst hm3; omega
      · have hn5 : n ≠ 5 := by
          rintro rfl
          omega
        exact deficient_rectangle (by omega) (by omega) h5 hn5 hmod

end LeanBoard.Tromino
