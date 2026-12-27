import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Tournament kings (Landau 1953; Moon 1962; Maurer 1980)

In a finite round-robin tournament where every pair of distinct players meets once with no draws,
a **king** is a player `u` who can reach every other player `v` in at most two steps: either `u`
beat `v`, or `u` beat some player `w` who beat `v`.

Main theorems:
* `isKing_of_max_outDeg`: every player with the most wins is a king (so every nonempty finite
  tournament has at least one king).
* `exists_next_king`: if `u` is a king and not undefeated, some player `w` who beat `u` is also
  a king (take `w` with the most wins among those who beat `u`).
* `three_kings_of_no_undefeated` (Moon 1962): if no player won every game, there are at least
  **three pairwise distinct kings** — in fact `k₃ → k₂ → k₁`, where `k₁` has the most wins,
  `k₂` beats `k₁`, and `k₃` beats `k₂` (and cannot equal `k₁` by asymmetry!).
* `three_le_card_kings`: cardinality form `3 ≤ (Finset.univ.filter (IsKing T)).card`.
-/

namespace LeanBoard.Kings

/-- A round-robin tournament: every pair of distinct players plays once, with no draws. -/
structure Tournament (V : Type*) where
  beat : V → V → Prop
  irrefl : ∀ v, ¬ beat v v
  total : ∀ u v, u ≠ v → beat u v ∨ beat v u
  asym : ∀ u v, beat u v → ¬ beat v u

/-- Player `u` is a king: every other player is beaten by `u` directly or in two steps. -/
def IsKing {V : Type*} (T : Tournament V) (u : V) : Prop :=
  ∀ v, v ≠ u → T.beat u v ∨ ∃ w, T.beat u w ∧ T.beat w v

/-- Players that `u` beat. -/
def outSet {V : Type*} [Fintype V] (T : Tournament V) [DecidableRel T.beat] (u : V) : Finset V :=
  Finset.univ.filter (T.beat u)

/-- Players that beat `u`. -/
def inSet {V : Type*} [Fintype V] (T : Tournament V) [DecidableRel T.beat] (u : V) : Finset V :=
  Finset.univ.filter (fun x => T.beat x u)

/-- Players inside a subset `S` that `u` beat. -/
def outIn {V : Type*} (T : Tournament V) [DecidableRel T.beat] (S : Finset V) (u : V) : Finset V :=
  S.filter (T.beat u)

/-- General subtournament lemma: a player `u ∈ S` with the most wins *against `S`* reaches every
other player in `S` in at most two steps (staying inside `S`). -/
lemma reaches_in_two_of_max {V : Type*} (T : Tournament V) [DecidableRel T.beat]
    {S : Finset V} {u : V} (hu : u ∈ S)
    (hmax : ∀ x ∈ S, (outIn T S x).card ≤ (outIn T S u).card) :
    ∀ v ∈ S, v ≠ u → T.beat u v ∨ ∃ w ∈ S, T.beat u w ∧ T.beat w v := by
  classical
  intro v hv hvu
  by_cases huv : T.beat u v
  · exact Or.inl huv
  · right
    have hvu_beat : T.beat v u := (T.total v u hvu).resolve_right huv
    by_contra hnone
    push Not at hnone
    have hsub : insert u (outIn T S u) ⊆ outIn T S v := by
      intro w hw
      rw [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · exact Finset.mem_filter.2 ⟨hu, hvu_beat⟩
      · obtain ⟨hwS, huw⟩ := Finset.mem_filter.1 hw
        have hwv : w ≠ v := fun heq => huv (heq ▸ huw)
        have hvw : T.beat v w := (T.total v w hwv.symm).resolve_right (hnone w hwS huw)
        exact Finset.mem_filter.2 ⟨hwS, hvw⟩
    have hnotmem : u ∉ outIn T S u := fun h => T.irrefl u (Finset.mem_filter.1 h).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem] at hcard
    have := hmax v hv
    omega

/-- **Landau's king theorem:** any player with the most wins is a king. -/
theorem isKing_of_max_outDeg {V : Type*} [Fintype V] (T : Tournament V) [DecidableRel T.beat]
    {u : V} (hmax : ∀ v, (outSet T v).card ≤ (outSet T u).card) : IsKing T u := by
  intro v hvu
  have h := reaches_in_two_of_max T (S := Finset.univ) (Finset.mem_univ u)
    (fun x _ => by simpa [outIn, outSet] using hmax x) v (Finset.mem_univ v) hvu
  rcases h with h1 | ⟨w, -, h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨w, h1, h2⟩

/-- Every nonempty finite tournament has a king with maximum out-degree. -/
theorem exists_king_of_max_wins {V : Type*} [Fintype V] [Nonempty V]
    (T : Tournament V) [DecidableRel T.beat] :
    ∃ u, IsKing T u ∧ ∀ v, (outSet T v).card ≤ (outSet T u).card := by
  obtain ⟨u, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun v => (outSet T v).card) Finset.univ_nonempty
  exact ⟨u, isKing_of_max_outDeg T (fun v => hmax v (Finset.mem_univ v)),
    fun v => hmax v (Finset.mem_univ v)⟩

/-- **Next-king step:** if some player beat `u`, then a player `w` with the most wins *among those
who beat `u`* is a king of the whole tournament (and beats `u`). -/
theorem exists_next_king {V : Type*} [Fintype V] (T : Tournament V) [DecidableRel T.beat]
    {u : V} (hbeaten : ∃ x, T.beat x u) :
    ∃ w, T.beat w u ∧ IsKing T w := by
  obtain ⟨x₀, hx₀⟩ := hbeaten
  have hne : (inSet T u).Nonempty := ⟨x₀, Finset.mem_filter.2 ⟨Finset.mem_univ x₀, hx₀⟩⟩
  obtain ⟨w, hw_mem, hmax⟩ := Finset.exists_max_image (inSet T u)
    (fun x => (outIn T (inSet T u) x).card) hne
  have hwu : T.beat w u := (Finset.mem_filter.1 hw_mem).2
  refine ⟨w, hwu, fun v hvw => ?_⟩
  by_cases hvu : v = u
  · exact Or.inl (hvu ▸ hwu)
  · by_cases hv_in : v ∈ inSet T u
    · rcases reaches_in_two_of_max T hw_mem hmax v hv_in hvw with h1 | ⟨z, -, h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨z, h1, h2⟩
    · have hnot : ¬ T.beat v u := fun h => hv_in (Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩)
      have huv : T.beat u v := (T.total u v (Ne.symm hvu)).resolve_right hnot
      exact Or.inr ⟨u, hwu, huv⟩

/-- **Moon's three-kings theorem (1962):** in every nonempty finite tournament where no player won
every game, there exist three pairwise distinct kings `k₁, k₂, k₃` with `k₃ → k₂ → k₁`. -/
theorem three_kings_of_no_undefeated {V : Type*} [Fintype V] [Nonempty V]
    (T : Tournament V) (hno : ∀ u, ∃ v, T.beat v u) :
    ∃ k₁ k₂ k₃ : V,
      k₁ ≠ k₂ ∧ k₂ ≠ k₃ ∧ k₃ ≠ k₁ ∧
      T.beat k₂ k₁ ∧ T.beat k₃ k₂ ∧
      IsKing T k₁ ∧ IsKing T k₂ ∧ IsKing T k₃ := by
  classical
  obtain ⟨k₁, hk₁, -⟩ := exists_king_of_max_wins T
  obtain ⟨k₂, h21, hk₂⟩ := exists_next_king T (hno k₁)
  obtain ⟨k₃, h32, hk₃⟩ := exists_next_king T (hno k₂)
  have h12 : k₁ ≠ k₂ := fun h => T.irrefl k₁ (h ▸ h21)
  have h23 : k₂ ≠ k₃ := fun h => T.irrefl k₂ (h ▸ h32)
  have h31 : k₃ ≠ k₁ := fun h => T.asym k₂ k₁ h21 (h ▸ h32)
  exact ⟨k₁, k₂, k₃, h12, h23, h31, h21, h32, hk₁, hk₂, hk₃⟩

/-- Cardinality form: every nonempty finite tournament with no undefeated player has at least `3`
kings. -/
theorem three_le_card_kings {V : Type*} [Fintype V] [Nonempty V]
    (T : Tournament V) [DecidablePred (IsKing T)] (hno : ∀ u, ∃ v, T.beat v u) :
    3 ≤ (Finset.univ.filter (IsKing T)).card := by
  classical
  obtain ⟨k₁, k₂, k₃, h12, h23, h31, -, -, hk₁, hk₂, hk₃⟩ := three_kings_of_no_undefeated T hno
  have hsub : ({k₁, k₂, k₃} : Finset V) ⊆ Finset.univ.filter (IsKing T) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by assumption⟩
  have hcard : ({k₁, k₂, k₃} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h31.symm]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  exact hcard ▸ Finset.card_le_card hsub

/-- An undefeated player is always a king (and every other player loses to them in 1 step). -/
theorem isKing_of_undefeated {V : Type*} (T : Tournament V) {u : V}
    (hund : ∀ v, v ≠ u → T.beat u v) : IsKing T u :=
  fun v hv => Or.inl (hund v hv)

end LeanBoard.Kings
