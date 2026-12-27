import LeanBoard.Solitaire.Invariant

/-!
# Peg solitaire: games written out, and turned boards

* `check`: a program that replays a written game. `canEnd_of_check`: if it says yes, then the game is possible by the
  rules. The program remembers the pegs as the bits of one number, so that Lean's kernel can run it fast.
* `Turn`: a turned or mirrored board. `CanEnd.turn`: a game can be turned or mirrored too.
-/

open PegSolitaire

namespace LeanBoard.Solitaire

/-- The number of a hole. -/
def num (h : ℕ × ℕ) : ℕ := 7 * h.1 + h.2

/-- The holes of the board whose bit is set. -/
def pegs (B : Finset (ℕ × ℕ)) (m : ℕ) : Finset (ℕ × ℕ) := B.filter fun h => m.testBit (num h) = true

/-- One jump. `3133` means: the peg in `(3, 1)` jumps to `(3, 3)`. The program tests every rule. -/
def step (B : Finset (ℕ × ℕ)) (m j : ℕ) : Option ℕ :=
  let a := (j / 1000, j / 100 % 10)
  let c := (j / 10 % 10, j % 10)
  let b := ((a.1 + c.1) / 2, (a.2 + c.2) / 2)
  if InLine a b c ∧ a ∈ B ∧ b ∈ B ∧ c ∈ B ∧ m.testBit (num a) = true ∧ m.testBit (num b) = true ∧
    m.testBit (num c) = false then some (((m ^^^ 2 ^ num a) ^^^ 2 ^ num b) ^^^ 2 ^ num c) else none

def play (B : Finset (ℕ × ℕ)) : List ℕ → ℕ → Option ℕ
  | [], m => some m
  | j :: l, m => match step B m j with
    | some m' => play B l m'
    | none => none

/-- Replay the game `l` from the full board without the peg in `s`. Is one peg left at the end, in `q`? -/
def check (B : Finset (ℕ × ℕ)) (s q : ℕ × ℕ) (l : List ℕ) : Bool :=
  match play B l ((2 ^ 49 - 1) ^^^ 2 ^ num s) with
  | some m => decide (pegs B m = {q})
  | none => false

/-- A board inside the 7 by 7 square. -/
def Small (B : Finset (ℕ × ℕ)) : Prop := ∀ h ∈ B, h.1 < 7 ∧ h.2 < 7

lemma num_inj {B : Finset (ℕ × ℕ)} (hB : Small B) {a b : ℕ × ℕ} (ha : a ∈ B) (hb : b ∈ B) : num a = num b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h1 := hB a ha
  have h2 := hB b hb
  unfold num at h
  exact Prod.ext (by omega) (by omega)

lemma mem_flip {B : Finset (ℕ × ℕ)} (hB : Small B) {a : ℕ × ℕ} (ha : a ∈ B) (m : ℕ) {h : ℕ × ℕ} (hh : h ∈ B) :
    (m ^^^ 2 ^ num a).testBit (num h) = (m.testBit (num h) ^^ decide (a = h)) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  simp only [num_inj hB ha hh]

lemma step_sound {B : Finset (ℕ × ℕ)} (hB : Small B) {m j m' : ℕ} (h : step B m j = some m') :
    Jump B (pegs B m) (pegs B m') := by
  unfold step at h
  simp only at h
  split at h
  · rename_i h1
    obtain ⟨hl, ha, hb, hc, ma, mb, mc⟩ := h1
    generalize ((j / 1000 + j / 10 % 10) / 2, (j / 100 % 10 + j % 10) / 2) = b at *
    generalize (j / 1000, j / 100 % 10) = a at *
    generalize (j / 10 % 10, j % 10) = c at *
    obtain ⟨hab, hac, hbc⟩ := InLine.ne hl
    refine ⟨a, b, c, hl, Finset.mem_filter.2 ⟨ha, ma⟩, Finset.mem_filter.2 ⟨hb, mb⟩, hc, fun h2 => ?_, ?_⟩
    · rw [(Finset.mem_filter.1 h2).2] at mc
      exact Bool.false_ne_true mc.symm
    · rw [Option.some_inj] at h
      subst h
      ext x
      simp only [pegs, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      by_cases hx : x ∈ B
      · rw [mem_flip hB hc _ hx, mem_flip hB hb _ hx, mem_flip hB ha _ hx]
        by_cases e1 : a = x
        · subst e1; simp [ma, hab, hac, hab.symm, hac.symm]
        · by_cases e2 : b = x
          · subst e2; simp [mb, hab, hbc, hbc.symm]
          · by_cases e3 : c = x
            · subst e3; simp [mc, hx, hac, hbc]
            · simp [e1, e2, e3, hx, Ne.symm e1, Ne.symm e2, Ne.symm e3]
      · have : x ≠ c := fun e => hx (e ▸ hc)
        simp [hx, this]
  · simp at h

lemma play_sound {B : Finset (ℕ × ℕ)} (hB : Small B) {P : Finset (ℕ × ℕ)} :
    ∀ (l : List ℕ) (m m' : ℕ), Reach B P (pegs B m) → play B l m = some m' → Reach B P (pegs B m')
  | [], m, m', hr, h => by
      rw [play, Option.some_inj] at h
      exact h ▸ hr
  | j :: l, m, m', hr, h => by
      rw [play] at h
      split at h
      · rename_i m1 h1
        exact play_sound hB l m1 m' (.jump hr (step_sound hB h1)) h
      · simp at h

/-- **If the program says yes, the game is possible by the rules.** -/
theorem canEnd_of_check {B : Finset (ℕ × ℕ)} (hB : Small B) {s q : ℕ × ℕ} (hs : s ∈ B) {l : List ℕ}
    (h : check B s q l = true) : CanEnd B s q := by
  unfold check at h
  split at h
  · rename_i m hm
    have e : pegs B ((2 ^ 49 - 1) ^^^ 2 ^ num s) = B.erase s := by
      ext x
      simp only [pegs, Finset.mem_filter, Finset.mem_erase]
      by_cases hx : x ∈ B
      · have h1 : num x < 49 := by have := hB x hx; unfold num; omega
        rw [mem_flip hB hs _ hx, Nat.testBit_two_pow_sub_one]
        by_cases e1 : s = x
        · subst e1; simp [h1]
        · simp [h1, e1, hx, Ne.symm e1]
      · simp [hx]
    have h1 := play_sound hB l _ m .start hm
    rw [e, of_decide_eq_true h] at h1
    exact h1
  · simp at h

/-! ## Turned and mirrored boards -/

/-- `f` maps the board to itself, and lines to lines. -/
structure Turn (B : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ × ℕ) : Prop where
  inj : Function.Injective f
  board : B.image f = B
  line : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, InLine a b c → InLine (f a) (f b) (f c)

lemma Turn.comp {B : Finset (ℕ × ℕ)} {f g : ℕ × ℕ → ℕ × ℕ} (hf : Turn B f) (hg : Turn B g) : Turn B (f ∘ g) where
  inj := hf.inj.comp hg.inj
  board := by rw [← Finset.image_image, hg.board, hf.board]
  line a ha b hb c hc h := by
    have hm : ∀ x ∈ B, g x ∈ B := fun x hx => by
      have := Finset.mem_image_of_mem g hx
      rwa [hg.board] at this
    exact hf.line _ (hm a ha) _ (hm b hb) _ (hm c hc) (hg.line a ha b hb c hc h)

lemma Reach.turn {B P Q : Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℕ × ℕ} (hf : Turn B f) (hP : P ⊆ B) (h : Reach B P Q) :
    Reach B (P.image f) (Q.image f) := by
  induction h with
  | start => exact .start
  | jump hr hj ih =>
      refine .jump ih ?_
      have hQ := Reach.subset hP hr
      obtain ⟨a, b, c, hl, ha, hb, hc, hn, rfl⟩ := hj
      refine ⟨f a, f b, f c, hf.line a (hQ ha) b (hQ hb) c hc hl, Finset.mem_image_of_mem f ha,
        Finset.mem_image_of_mem f hb, ?_, fun h => hn (hf.inj.mem_finset_image.1 h), ?_⟩
      · have := Finset.mem_image_of_mem f hc
        rwa [hf.board] at this
      · rw [Finset.image_insert, Finset.image_erase hf.inj, Finset.image_erase hf.inj]

theorem CanEnd.turn {B : Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℕ × ℕ} (hf : Turn B f) {s q : ℕ × ℕ} (h : CanEnd B s q) :
    CanEnd B (f s) (f q) := by
  have h1 := Reach.turn hf (Finset.erase_subset s B) h
  rwa [Finset.image_erase hf.inj, hf.board, Finset.image_singleton] at h1

/-- The board upside down. -/
def flip (h : ℕ × ℕ) : ℕ × ℕ := (if h.1 ≤ 6 then 6 - h.1 else h.1, h.2)

lemma turn_swap {B : Finset (ℕ × ℕ)} (hB : B.image Prod.swap = B) : Turn B Prod.swap where
  inj := Prod.swap_injective
  board := hB
  line _ _ _ _ _ _ h := h.symm

lemma turn_flip {B : Finset (ℕ × ℕ)} (hs : Small B) (hB : B.image flip = B) : Turn B flip where
  inj a b h := by
    simp only [flip, Prod.mk.injEq] at h
    refine Prod.ext ?_ h.2
    have := h.1
    split_ifs at this <;> omega
  board := hB
  line a ha b hb c hc h := by
    have h1 := hs a ha
    have h2 := hs b hb
    have h3 := hs c hc
    unfold InLine at h ⊢
    simp only [flip]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    omega

/-- The eight ways to lay the board on itself. -/
def turns : List (ℕ × ℕ → ℕ × ℕ) :=
  [id, flip, Prod.swap, flip ∘ Prod.swap, Prod.swap ∘ flip, flip ∘ Prod.swap ∘ flip, Prod.swap ∘ flip ∘ Prod.swap,
    flip ∘ Prod.swap ∘ flip ∘ Prod.swap]

lemma turn_of_mem {B : Finset (ℕ × ℕ)} (hs : Small B) (h1 : B.image Prod.swap = B) (h2 : B.image flip = B)
    {f : ℕ × ℕ → ℕ × ℕ} (hf : f ∈ turns) : Turn B f := by
  have s := turn_swap h1
  have t := turn_flip hs h2
  simp only [turns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Function.injective_id, Finset.image_id, fun _ _ _ _ _ _ h => h⟩
  · exact t
  · exact s
  · exact t.comp s
  · exact s.comp t
  · exact t.comp (s.comp t)
  · exact s.comp (t.comp s)
  · exact t.comp (s.comp (t.comp s))

end LeanBoard.Solitaire
