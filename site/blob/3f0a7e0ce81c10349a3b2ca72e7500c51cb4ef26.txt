import LeanBoard.Defs.BarTiling
import LeanBoard.Bars.Tiling

/-!
# Bars on a board: a second proof, by counting colours only

`canTile_iff`: the trusted definition in `Defs/BarTiling.lean` and the one in `Tiling.lean` say the same.

`dvd_of_tileable_by_colours`: the hard half of the theorem without roots of unity. Paint the square in row `r` and
column `c` with the colour `(r + c) mod k`. So there are `k` colours, in stripes along the diagonals.

1. Every bar has each colour exactly once (`one_of_each`). So on a tiled board all colours are equally frequent
   (`colour_count`).
2. Suppose that `k` divides neither side. Cut off strips of width `k`, from the bottom and from the right, as long as it
   goes. In such a strip all colours are equally frequent too. A corner with `s` rows and `t` columns is left, and `s`
   and `t` are at least 1 and smaller than `k` (`cut_strips`).
3. In this corner the colours are not equally frequent (`corner`). Let `s ≤ t`. The colour `t - 1` is in every row. The
   colour `k - 1` is at most once in every row, and it is not in the first row. So it is less frequent.
-/

open BarTiling

namespace LeanBoard.Bars

lemma isBar_cells {k : ℕ} (x : Bar k) : IsBar k (x.cells : Set (ℕ × ℕ)) := by
  cases x with
  | horiz r c =>
      refine ⟨r, c, Or.inl ?_⟩
      ext ⟨p, q⟩
      simp only [Bar.cells, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio, Prod.mk.injEq,
        Set.mem_ofPred_eq]
      exact ⟨by rintro ⟨t, ht, rfl, rfl⟩; omega, fun h => ⟨q - c, by omega, by omega, by omega⟩⟩
  | vert r c =>
      refine ⟨r, c, Or.inr ?_⟩
      ext ⟨p, q⟩
      simp only [Bar.cells, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio, Prod.mk.injEq,
        Set.mem_ofPred_eq]
      exact ⟨by rintro ⟨t, ht, rfl, rfl⟩; omega, fun h => ⟨p - r, by omega, by omega, by omega⟩⟩

lemma exists_cells {k : ℕ} {B : Set (ℕ × ℕ)} (h : IsBar k B) : ∃ x : Bar k, (x.cells : Set (ℕ × ℕ)) = B := by
  obtain ⟨r, c, rfl | rfl⟩ := h
  · refine ⟨.horiz r c, ?_⟩
    ext ⟨p, q⟩
    simp only [Bar.cells, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio, Prod.mk.injEq,
      Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨t, ht, rfl, rfl⟩; omega, fun h => ⟨q - c, by omega, by omega, by omega⟩⟩
  · refine ⟨.vert r c, ?_⟩
    ext ⟨p, q⟩
    simp only [Bar.cells, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio, Prod.mk.injEq,
      Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨t, ht, rfl, rfl⟩; omega, fun h => ⟨p - r, by omega, by omega, by omega⟩⟩

lemma mem_rect {a b : ℕ} {p : ℕ × ℕ} : p ∈ rect a b ↔ p.1 < a ∧ p.2 < b := by simp [rect]

/-- **The two definitions say the same**, for every `k`. -/
theorem canTile_iff {a b k : ℕ} : CanTile a b k ↔ TileableByBars a b k := by
  constructor
  · rintro ⟨T, hbar, hin, hone⟩
    have h1 : ∀ p : ℕ × ℕ, ∃ x : Bar k, p ∈ rect a b → (x.cells : Set (ℕ × ℕ)) ∈ T ∧ p ∈ x.cells := fun p => by
      by_cases hp : p ∈ rect a b
      · obtain ⟨B, ⟨hB, hpB⟩, -⟩ := hone p.1 (mem_rect.1 hp).1 p.2 (mem_rect.1 hp).2
        obtain ⟨x, rfl⟩ := exists_cells (hbar B hB)
        exact ⟨x, fun _ => ⟨hB, hpB⟩⟩
      · exact ⟨.horiz 0 0, fun h => absurd h hp⟩
    -- one name for each bar in `T`, also for `k = 1`
    choose x hx using h1
    classical
    let name : Finset (ℕ × ℕ) → Bar k := fun s => if h : ∃ y : Bar k, y.cells = s then h.choose else .horiz 0 0
    have hname : ∀ y : Bar k, (name y.cells).cells = y.cells := fun y => by
      have h : ∃ z : Bar k, z.cells = y.cells := ⟨y, rfl⟩
      simp only [name, dite_eq_left h]
      exact h.choose_spec
    refine ⟨(rect a b).image fun p => name (x p).cells, ?_, ?_⟩
    · intro y hy z hz hyz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      refine Finset.disjoint_left.2 fun u hu hv => hyz ?_
      rw [hname] at hu hv
      have hu' := hin _ (hx p hp).1 u hu
      have := (hone u.1 hu'.1 u.2 hu'.2).unique ⟨(hx p hp).1, hu⟩ ⟨(hx q hq).1, hv⟩
      change name _ = name _
      rw [Finset.coe_injective this]
    · ext p
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, hp⟩
        rw [hname] at hp
        exact mem_rect.2 (hin _ (hx q hq).1 p hp)
      · exact fun hp => ⟨_, ⟨p, hp, rfl⟩, by rw [hname]; exact (hx p hp).2⟩
  · rintro ⟨T, hdis, hun⟩
    refine ⟨{B | ∃ x ∈ T, (x.cells : Set (ℕ × ℕ)) = B}, ?_, ?_, ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      exact isBar_cells x
    · rintro _ ⟨x, hx, rfl⟩ p hp
      exact mem_rect.1 (hun ▸ Finset.mem_biUnion.2 ⟨x, hx, hp⟩)
    · intro r hr c hc
      have h : (r, c) ∈ T.biUnion Bar.cells := hun ▸ mem_rect.2 ⟨hr, hc⟩
      obtain ⟨x, hx, hp⟩ := Finset.mem_biUnion.1 h
      refine ⟨_, ⟨⟨x, hx, rfl⟩, hp⟩, ?_⟩
      rintro _ ⟨⟨y, hy, rfl⟩, hq⟩
      by_contra hne
      exact Finset.disjoint_left.1 (hdis hy hx fun h => hne (by rw [h])) hq hp

/-- **The theorem for the trusted definition.** It holds for `k = 0` too: then only an empty board can be tiled, and 0
divides only 0. -/
theorem canTile_iff_dvd (a b k : ℕ) : CanTile a b k ↔ k ∣ a ∨ k ∣ b := by
  rw [canTile_iff]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [tileable_zero_iff, zero_dvd_iff, zero_dvd_iff]
  · exact debruijn_bar_tiling hk

/-! ## Counting colours -/

/-- 1 if the diagonal with the number `m` has the colour `i`, and 0 if not. -/
def hit (k i m : ℕ) : ℕ := if m % k = i then 1 else 0

/-- `k` diagonals in a row have each colour exactly once. -/
lemma one_of_each {k i : ℕ} (hi : i < k) (m : ℕ) : ∑ t ∈ Finset.range k, hit k i (m + t) = 1 := by
  have hk : 0 < k := by omega
  have hm := Nat.mod_lt m hk
  have h0 : (m + (i + k - m % k) % k) % k = i := by
    rw [Nat.add_mod_mod]
    have h1 := Nat.div_add_mod m k
    have h2 : m + (i + k - m % k) = i + k * (m / k + 1) := by
      rw [mul_add, mul_one]
      omega
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  rw [Finset.sum_eq_single ((i + k - m % k) % k)]
  · rw [hit, ite_eq_left h0]
  · intro t ht hne
    rw [hit, ite_eq_right]
    intro h
    have h1 : m + t ≡ m + (i + k - m % k) % k [MOD k] := h.trans h0.symm
    exact hne ((Nat.ModEq.add_left_cancel' m h1).eq_of_lt_of_lt (Finset.mem_range.1 ht) (Nat.mod_lt _ hk))
  · exact fun h => absurd (Finset.mem_range.2 (Nat.mod_lt _ hk)) h

/-- How often the colour `i` is on the board with `a` rows and `b` columns. -/
def colourCount (k a b i : ℕ) : ℕ := ∑ r ∈ Finset.range a, ∑ c ∈ Finset.range b, hit k i (r + c)

lemma colourCount_comm (k a b i : ℕ) : colourCount k a b i = colourCount k b a i := by
  unfold colourCount
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by rw [add_comm]

/-- On a tiled board every colour is as frequent as there are bars. -/
lemma colour_count {a b k i : ℕ} (hi : i < k) {T : Finset (Bar k)}
    (hdis : (T : Set (Bar k)).PairwiseDisjoint Bar.cells) (hun : T.biUnion Bar.cells = rect a b) :
    colourCount k a b i = T.card := by
  have h1 : colourCount k a b i = ∑ p ∈ rect a b, hit k i (p.1 + p.2) := by
    rw [rect, Finset.sum_product]
    rfl
  rw [h1, ← hun, Finset.sum_biUnion hdis, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases x with
  | horiz r c =>
      rw [Bar.cells, Finset.sum_image fun t _ u _ h => add_left_cancel (congrArg Prod.snd h)]
      simpa only [add_assoc] using one_of_each hi (r + c)
  | vert r c =>
      rw [Bar.cells, Finset.sum_image fun t _ u _ h => add_left_cancel (congrArg Prod.fst h)]
      simpa only [add_right_comm] using one_of_each hi (r + c)

/-- In a row, cut off pieces of `k` squares. -/
lemma cut_row {k i : ℕ} (hi : i < k) (m q t : ℕ) :
    ∑ c ∈ Finset.range (k * q + t), hit k i (m + c) = q + ∑ c ∈ Finset.range t, hit k i (m + c) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show k * (q + 1) + t = k * q + t + k by ring, Finset.sum_range_add, ih]
      have h := one_of_each hi (m + (k * q + t))
      simp only [add_assoc] at h ⊢
      rw [h]
      ring

/-- Cut off strips of `k` columns. Each one has every colour once in each row. -/
lemma cut_columns {k i : ℕ} (hi : i < k) (a b : ℕ) :
    colourCount k a b i = a * (b / k) + colourCount k a (b % k) i := by
  unfold colourCount
  conv_lhs => rw [← Nat.div_add_mod b k]
  simp only [cut_row hi, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Cut off all strips. What is cut off has all colours equally often. -/
lemma cut_strips {k i : ℕ} (hi : i < k) (a b : ℕ) :
    colourCount k a b i = a * (b / k) + b % k * (a / k) + colourCount k (a % k) (b % k) i := by
  rw [cut_columns hi, colourCount_comm k a, cut_columns hi, colourCount_comm k _ (a % k), add_assoc]

/-- In a corner with `s ≤ t < k` the colour `k - 1` is less frequent than the colour `t - 1`. -/
lemma corner {k s t : ℕ} (hs : 0 < s) (hst : s ≤ t) (ht : t < k) :
    colourCount k s t (k - 1) < colourCount k s t (t - 1) := by
  refine Finset.sum_lt_sum (fun r hr => ?_) ⟨0, Finset.mem_range.2 hs, ?_⟩
  · -- at most once, and at least once
    have hr' := Finset.mem_range.1 hr
    refine (Finset.sum_le_sum_of_subset (Finset.range_mono ht.le)).trans ?_
    rw [one_of_each (by omega) r]
    refine le_trans ?_ (Finset.single_le_sum (f := fun c => hit k (t - 1) (r + c)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega : t - 1 - r < t)))
    rw [show r + (t - 1 - r) = t - 1 by omega, hit, ite_eq_left (Nat.mod_eq_of_lt (by omega))]
  · rw [Finset.sum_eq_zero fun c hc => ?_]
    · refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun c => hit k (t - 1) (0 + c)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega : t - 1 < t)))
      rw [zero_add, hit, ite_eq_left (Nat.mod_eq_of_lt (by omega))]
      exact one_pos
    · have hc' := Finset.mem_range.1 hc
      rw [zero_add, hit, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]

/-- **The hard half by counting colours only**: if the board can be tiled, then `k` divides one of its sides. -/
theorem dvd_of_tileable_by_colours {a b k : ℕ} (hk : 1 ≤ k) (h : TileableByBars a b k) : k ∣ a ∨ k ∣ b := by
  obtain ⟨T, hdis, hun⟩ := h
  by_contra! hne
  have hs : 0 < a % k := Nat.pos_of_ne_zero fun h => hne.1 (Nat.dvd_of_mod_eq_zero h)
  have ht : 0 < b % k := Nat.pos_of_ne_zero fun h => hne.2 (Nat.dvd_of_mod_eq_zero h)
  have hs' := Nat.mod_lt a hk
  have ht' := Nat.mod_lt b hk
  -- all colours are equally frequent in the corner
  have same : ∀ i < k, ∀ j < k, colourCount k (a % k) (b % k) i = colourCount k (a % k) (b % k) j :=
    fun i hi j hj => by
      have h1 := (colour_count hi hdis hun).trans (colour_count hj hdis hun).symm
      rw [cut_strips hi, cut_strips hj] at h1
      exact Nat.add_left_cancel h1
  rcases le_total (a % k) (b % k) with h | h
  · exact (corner hs h ht').ne (same _ (by omega) _ (by omega))
  · have h1 := corner ht h hs'
    rw [colourCount_comm k (b % k), colourCount_comm k (b % k)] at h1
    exact h1.ne (same _ (by omega) _ (by omega))

/-- The whole theorem for the trusted definition, with the hard half by counting colours. -/
theorem canTile_iff_dvd_by_colours {a b k : ℕ} (hk : 1 ≤ k) : CanTile a b k ↔ k ∣ a ∨ k ∣ b :=
  ⟨fun h => dvd_of_tileable_by_colours hk (canTile_iff.1 h), fun h => canTile_iff.2
    (h.elim (tileable_of_dvd_left hk) (tileable_of_dvd_right hk))⟩

end LeanBoard.Bars
