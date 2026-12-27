import Mathlib

/-!
# De Bruijn's `1 × k` bar-tiling theorem (1969)

An `a × b` rectangular grid can be tiled by non-overlapping horizontal or vertical `1 × k` bars
(`k ≥ 1`) if and only if `k ∣ a` or `k ∣ b`. Area divisibility (`k ∣ a * b`) is not enough:
a `6 × 6` board has `36` squares (`4 ∣ 36`), yet cannot be tiled by `1 × 4` bars.

Proof:
* `(←)` Slice the rectangle into parallel rows (when `k ∣ b`) or parallel columns (when `k ∣ a`).
* `(→)` For `k ≥ 2`, weight each grid square `(r, c)` by `ζ ^ (r + c)`, where
  `ζ = exp (2 π i / k)` is a primitive `k`-th root of unity. Every `1 × k` bar covers `k`
  consecutive powers of `ζ`, so its weight sum is `0`. Summing over the disjoint union gives `0`
  for the whole rectangle, which factors as `(∑ r < a, ζ ^ r) * (∑ c < b, ζ ^ c) = 0` in `ℂ`.
  Since `ℂ` is an integral domain, one factor vanishes, forcing `ζ ^ a = 1` or `ζ ^ b = 1`,
  hence `k ∣ a` or `k ∣ b`.
-/

namespace LeanBoard.Bars

/-- A horizontal or vertical `1 × k` bar placed with its top-left corner at `(r, c)`. -/
inductive Bar (k : ℕ) where
  | horiz (r c : ℕ) : Bar k
  | vert  (r c : ℕ) : Bar k
  deriving DecidableEq, Repr

/-- The set of grid squares covered by a `1 × k` bar. -/
def Bar.cells {k : ℕ} : Bar k → Finset (ℕ × ℕ)
  | .horiz r c => (Finset.range k).image (fun t => (r, c + t))
  | .vert  r c => (Finset.range k).image (fun t => (r + t, c))

/-- Reflect a bar across the main diagonal `(r, c) ↦ (c, r)`. -/
def Bar.swap {k : ℕ} : Bar k → Bar k
  | .horiz r c => .vert c r
  | .vert  r c => .horiz c r

lemma Bar.swap_involutive {k : ℕ} (b : Bar k) : b.swap.swap = b := by
  cases b <;> rfl

lemma Bar.swap_injective {k : ℕ} : Function.Injective (Bar.swap (k := k)) :=
  Function.Involutive.injective Bar.swap_involutive

lemma Bar.cells_swap {k : ℕ} (b : Bar k) :
    b.swap.cells = b.cells.image Prod.swap := by
  cases b <;> simp [Bar.swap, Bar.cells, Finset.image_image, Function.comp_def]

/-- The `a × b` rectangular grid `{0, …, a - 1} × {0, …, b - 1}`. -/
def rect (a b : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range a ×ˢ Finset.range b

/-- A rectangle is tileable by `1 × k` bars if it is a pairwise-disjoint union of bar cells. -/
def TileableByBars (a b k : ℕ) : Prop :=
  ∃ T : Finset (Bar k),
    (T : Set (Bar k)).PairwiseDisjoint Bar.cells ∧
    T.biUnion Bar.cells = rect a b

/-- Transposing the board preserves tileability. -/
theorem tileable_comm {a b k : ℕ} (h : TileableByBars a b k) : TileableByBars b a k := by
  obtain ⟨T, hdisj, hunion⟩ := h
  refine ⟨T.image Bar.swap, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨x', hx', rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨y', hy', rfl⟩
    have hne : x' ≠ y' := fun heq => hxy (congrArg Bar.swap heq)
    have hd := hdisj hx' hy' hne
    dsimp only [Function.onFun] at hd ⊢
    rw [Bar.cells_swap, Bar.cells_swap, Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.1 hp1 with ⟨q1, hq1, rfl⟩
    rcases Finset.mem_image.1 hp2 with ⟨q2, hq2, hqeq⟩
    have : q1 = q2 := Prod.swap_injective hqeq.symm
    exact Finset.disjoint_left.1 hd hq1 (this ▸ hq2)
  · ext p
    constructor
    · intro hp
      rcases Finset.mem_biUnion.1 hp with ⟨x, hx, hpx⟩
      rcases Finset.mem_image.1 hx with ⟨x', hx', rfl⟩
      rw [Bar.cells_swap] at hpx
      rcases Finset.mem_image.1 hpx with ⟨q, hq, rfl⟩
      have hmem : q ∈ rect a b := hunion ▸ Finset.mem_biUnion.2 ⟨x', hx', hq⟩
      simp only [rect, Finset.mem_product, Finset.mem_range, Prod.swap] at hmem ⊢
      exact ⟨hmem.2, hmem.1⟩
    · intro hp
      simp only [rect, Finset.mem_product, Finset.mem_range] at hp
      have hmem : p.swap ∈ T.biUnion Bar.cells := by
        rw [hunion]
        simp [rect, Prod.swap, hp.1, hp.2]
      rcases Finset.mem_biUnion.1 hmem with ⟨x', hx', hq⟩
      refine Finset.mem_biUnion.2 ⟨x'.swap, Finset.mem_image_of_mem _ hx', ?_⟩
      rw [Bar.cells_swap]
      exact Finset.mem_image.2 ⟨p.swap, hq, by simp [Prod.swap]⟩

/-- Constructive direction: if `k ∣ b` and `k ≥ 1`, tile each row with horizontal `1 × k` bars. -/
theorem tileable_of_dvd_right {a b k : ℕ} (hk : 1 ≤ k) (hkb : k ∣ b) : TileableByBars a b k := by
  obtain ⟨q, rfl⟩ := hkb
  let T : Finset (Bar k) := (Finset.range a ×ˢ Finset.range q).image (fun p => Bar.horiz p.1 (k * p.2))
  refine ⟨T, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨⟨r1, j1⟩, -, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨⟨r2, j2⟩, -, rfl⟩
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Bar.cells, Finset.mem_image, Finset.mem_range] at hp1 hp2
    rcases hp1 with ⟨t1, ht1, rfl⟩
    rcases hp2 with ⟨t2, ht2, heq⟩
    have hr : r2 = r1 := congrArg Prod.fst heq
    have hc : k * j2 + t2 = k * j1 + t1 := congrArg Prod.snd heq
    have hj : j2 = j1 := by
      have h1 : (k * j2 + t2) / k = j2 := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt ht2, zero_add]
      have h2 : (k * j1 + t1) / k = j1 := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt ht1, zero_add]
      rw [← h1, hc, h2]
    exact hxy (by subst hr hj; rfl)
  · ext ⟨r, c⟩
    constructor
    · intro hp
      rcases Finset.mem_biUnion.1 hp with ⟨x, hx, hpx⟩
      rcases Finset.mem_image.1 hx with ⟨⟨r', j⟩, hrj, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range] at hrj
      simp only [Bar.cells, Finset.mem_image, Finset.mem_range] at hpx
      rcases hpx with ⟨t, ht, heq⟩
      have hr : r' = r := congrArg Prod.fst heq
      have hc : k * j + t = c := congrArg Prod.snd heq
      simp only [rect, Finset.mem_product, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have : k * (j + 1) ≤ k * q := Nat.mul_le_mul_left k hrj.2
      rw [mul_add, mul_one] at this
      omega
    · intro hp
      simp only [rect, Finset.mem_product, Finset.mem_range] at hp
      have hj : c / k < q := Nat.div_lt_of_lt_mul hp.2
      have ht : c % k < k := Nat.mod_lt c hk
      refine Finset.mem_biUnion.2 ⟨Bar.horiz r (k * (c / k)), ?_, ?_⟩
      · exact Finset.mem_image.2 ⟨(r, c / k),
          Finset.mem_product.2 ⟨Finset.mem_range.2 hp.1, Finset.mem_range.2 hj⟩, rfl⟩
      · simp only [Bar.cells, Finset.mem_image, Finset.mem_range]
        exact ⟨c % k, ht, by simp [Nat.div_add_mod]⟩

/-- Constructive direction: if `k ∣ a` and `k ≥ 1`, tile each column with vertical `1 × k` bars. -/
theorem tileable_of_dvd_left {a b k : ℕ} (hk : 1 ≤ k) (hka : k ∣ a) : TileableByBars a b k :=
  tileable_comm (tileable_of_dvd_right hk hka)

/-- Sum of `k` consecutive powers of a primitive `k`-th root of unity (`k ≥ 2`) vanishes. -/
private lemma geom_sum_primitive_eq_zero {k : ℕ} (hk : 2 ≤ k) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k) :
    ∑ t ∈ Finset.range k, ζ ^ t = 0 := by
  have hmul : (∑ t ∈ Finset.range k, ζ ^ t) * (ζ - 1) = 0 := by
    rw [geom_sum_mul, hζ.pow_eq_one, sub_self]
  exact (mul_eq_zero.1 hmul).resolve_right (sub_ne_zero.2 (hζ.ne_one (by omega)))

/-- Under the diagonal root-of-unity weight `ζ ^ (r + c)`, every `1 × k` bar sums to `0`. -/
private lemma sum_bar_eq_zero {k : ℕ} (hk : 2 ≤ k) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k) (bar : Bar k) :
    ∑ p ∈ bar.cells, ζ ^ (p.1 + p.2) = 0 := by
  cases bar with
  | horiz r c =>
      rw [Bar.cells, Finset.sum_image (by
        intro t1 _ t2 _ h
        exact add_left_cancel (congrArg Prod.snd h))]
      have : ∀ t ∈ Finset.range k, ζ ^ (r + (c + t)) = ζ ^ (r + c) * ζ ^ t := fun t _ => by
        rw [← add_assoc, pow_add]
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, geom_sum_primitive_eq_zero hk hζ, mul_zero]
  | vert r c =>
      rw [Bar.cells, Finset.sum_image (by
        intro t1 _ t2 _ h
        exact add_left_cancel (congrArg Prod.fst h))]
      have : ∀ t ∈ Finset.range k, ζ ^ (r + t + c) = ζ ^ (r + c) * ζ ^ t := fun t _ => by
        rw [show r + t + c = (r + c) + t by omega, pow_add]
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, geom_sum_primitive_eq_zero hk hζ, mul_zero]

/-- The diagonal weight sum over the `a × b` rectangle factors into row and column sums. -/
private lemma sum_rect_eq_mul (a b : ℕ) (ζ : ℂ) :
    ∑ p ∈ rect a b, ζ ^ (p.1 + p.2) =
      (∑ r ∈ Finset.range a, ζ ^ r) * (∑ c ∈ Finset.range b, ζ ^ c) := by
  rw [rect, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => pow_add ζ r c

/-- Obstruction direction: any `1 × k` bar tiling of an `a × b` rectangle forces `k ∣ a` or `k ∣ b`. -/
theorem dvd_of_tileable {a b k : ℕ} (hk : 1 ≤ k) (h : TileableByBars a b k) :
    k ∣ a ∨ k ∣ b := by
  by_cases hk1 : k = 1
  · exact Or.inl (hk1 ▸ one_dvd a)
  have hk2 : 2 ≤ k := by omega
  obtain ⟨T, hdisj, hunion⟩ := h
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k (by omega)
  have hsum_zero : ∑ p ∈ rect a b, ζ ^ (p.1 + p.2) = 0 := by
    rw [← hunion, Finset.sum_biUnion hdisj]
    exact Finset.sum_eq_zero fun bar _ => sum_bar_eq_zero hk2 hζ bar
  rw [sum_rect_eq_mul] at hsum_zero
  rcases mul_eq_zero.1 hsum_zero with ha | hb
  · left
    have hpow : ζ ^ a = 1 := sub_eq_zero.1 (by rw [← geom_sum_mul ζ a, ha, zero_mul])
    exact hζ.dvd_of_pow_eq_one a hpow
  · right
    have hpow : ζ ^ b = 1 := sub_eq_zero.1 (by rw [← geom_sum_mul ζ b, hb, zero_mul])
    exact hζ.dvd_of_pow_eq_one b hpow

/-- **De Bruijn's `1 × k` bar-tiling theorem (1969).** An `a × b` grid rectangle can be tiled by
non-overlapping horizontal and vertical `1 × k` bars (`k ≥ 1`) if and only if `k ∣ a` or `k ∣ b`. -/
theorem debruijn_bar_tiling {a b k : ℕ} (hk : 1 ≤ k) :
    TileableByBars a b k ↔ k ∣ a ∨ k ∣ b :=
  ⟨dvd_of_tileable hk, fun h =>
    h.elim (tileable_of_dvd_left hk) (tileable_of_dvd_right hk)⟩

/-- Boundary check for `k = 0`: empty bars cover only empty rectangles. -/
theorem tileable_zero_iff (a b : ℕ) : TileableByBars a b 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · rintro ⟨T, -, hunion⟩
    have hemp : rect a b = ∅ := by
      rw [← hunion]
      ext p
      simp [Bar.cells]
      intro x _
      cases x <;> simp
    by_contra h
    push Not at h
    have : (0, 0) ∈ rect a b := by
      simp [rect, Nat.pos_of_ne_zero h.1, Nat.pos_of_ne_zero h.2]
    rw [hemp] at this
    exact Finset.notMem_empty _ this
  · intro h
    refine ⟨∅, by simp, ?_⟩
    rcases h with rfl | rfl <;> simp [rect]

end LeanBoard.Bars
