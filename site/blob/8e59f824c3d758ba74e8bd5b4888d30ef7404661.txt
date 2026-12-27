import LeanBoard.Euler2D.Defs
import LeanBoard.NS3D.TimeSet

/-!
# What the flow carries

`E5` and `E7` of `plan/euler-2d.md`. `E7`: along a flow without friction the vorticity does not change, and its
derivatives change only by products with derivatives of the flow. One rule gives all of it (`along_dx`): if `F` changes
along the flow by `R`, then `∂ᵢF` changes by `∂ᵢR - ∑ⱼ ∂ᵢvⱼ ∂ⱼF`. `E5`: a quantity that grows more slowly than a barrier
stays below it.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff Laplacian

namespace LeanBoard.Euler2D

/-! ### Derivatives in space and time -/

/-- The partial derivative in the direction `i` of a function of place and time. -/
private noncomputable def dx (i : Fin 2) (F : Space 2 × ℝ → ℝ) (z : Space 2 × ℝ) : ℝ :=
  fderiv ℝ F z (EuclideanSpace.single i 1, 0)

variable {Ω : Set (Space 2 × ℝ)}

private lemma dx_smooth {F : Space 2 × ℝ → ℝ} {z : Space 2 × ℝ} (hF : ContDiffAt ℝ ∞ F z) (i : Fin 2) :
    ContDiffAt ℝ ∞ (dx i F) z :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private lemma diffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Space 2 × ℝ → E} {z : Space 2 × ℝ}
    (hF : ContDiffAt ℝ ∞ F z) : DifferentiableAt ℝ F z :=
  hF.differentiableAt (by simp)

private lemma pd_eq_dx {f : Space 2 → ℝ → ℝ} {x : Space 2} {t : ℝ}
    (hf : ContDiffAt ℝ ∞ (fun z : Space 2 × ℝ => f z.1 z.2) (x, t)) (i : Fin 2) :
    pd i (f · t) x = dx i (fun z => f z.1 z.2) (x, t) := by
  have h : HasFDerivAt (fun y : Space 2 => ((y, t) : Space 2 × ℝ)) (.inl ℝ (Space 2) ℝ) x := hasFDerivAt_prodMk_left x t
  have h2 := (diffAt hf).hasFDerivAt.comp x h
  rw [pd, show (f · t) = (fun z : Space 2 × ℝ => f z.1 z.2) ∘ fun y => (y, t) from rfl, h2.fderiv]
  rfl

private lemma apply_split (A : Space 2 × ℝ →L[ℝ] ℝ) (w : Space 2) :
    A (w, 0) = ∑ j, w j * A (EuclideanSpace.single j 1, 0) := by
  have h : ((w, 0) : Space 2 × ℝ) = w 0 • (EuclideanSpace.single 0 1, 0) + w 1 • (EuclideanSpace.single 1 1, 0) := by
    ext i
    · fin_cases i <;> simp
    · simp
  rw [h, map_add, map_smul, map_smul, Fin.sum_univ_two]
  rfl

/-- **The rule.** If `F` changes along the flow by `R`, then `∂ᵢF` changes by `∂ᵢR - ∑ⱼ ∂ᵢvⱼ ∂ⱼF`. -/
private lemma along_dx (hΩ : IsOpen Ω) {F R : Space 2 × ℝ → ℝ} {V : Space 2 × ℝ → Space 2}
    (hF : ∀ z ∈ Ω, ContDiffAt ℝ ∞ F z) (hV : ∀ z ∈ Ω, ContDiffAt ℝ ∞ V z)
    (h : ∀ z ∈ Ω, fderiv ℝ F z (V z, 1) = R z) {z : Space 2 × ℝ} (hz : z ∈ Ω) (i : Fin 2) :
    fderiv ℝ (dx i F) z (V z, 1) = dx i R z - ∑ j, dx i (fun z => V z j) z * dx j F z := by
  set e : Space 2 × ℝ := (EuclideanSpace.single i 1, 0) with he
  have hF' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) z) z :=
    (((hF z hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hV' : HasFDerivAt V (fderiv ℝ V z) z := (diffAt (hV z hz)).hasFDerivAt
  -- differentiate the hypothesis in the direction `e`
  have h1 := hF'.clm_apply (hV'.prodMk (hasFDerivAt_const (1 : ℝ) z))
  have h2 : fderiv ℝ R z = _ :=
    ((h1.congr_of_eventuallyEq ((hΩ.eventually_mem hz).mono fun y hy => (h y hy).symm)).fderiv)
  have h3 := congrArg (fun A => A e) h2
  -- the derivative of `∂ᵢF`
  have h4 := (hF'.clm_apply (hasFDerivAt_const e z)).fderiv
  have h5 : fderiv ℝ (dx i F) z (V z, 1) = fderiv ℝ (fderiv ℝ F) z (V z, 1) e := by
    change fderiv ℝ (fun y => fderiv ℝ F y e) z _ = _
    rw [h4]
    simp
  have hsym : fderiv ℝ (fderiv ℝ F) z (V z, 1) e = fderiv ℝ (fderiv ℝ F) z e (V z, 1) :=
    ((hF z hz).isSymmSndFDerivAt (by simp)).eq _ _
  have h6 : dx i R z = fderiv ℝ F z (fderiv ℝ V z e, 0) + fderiv ℝ (fderiv ℝ F) z e (V z, 1) := by
    change fderiv ℝ R z e = _
    simpa using h3
  have h7 : ∀ j, dx i (fun z => V z j) z = fderiv ℝ V z e j := fun j => by
    have := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp z hV').fderiv
    exact congrArg (fun A => A e) this
  rw [h5, hsym, h6, apply_split]
  simp only [h7]
  simp only [dx]
  ring

private lemma dx_congr {F G : Space 2 × ℝ → ℝ} (hΩ : IsOpen Ω) (h : ∀ z ∈ Ω, F z = G z) {z : Space 2 × ℝ} (hz : z ∈ Ω)
    (i : Fin 2) : dx i F z = dx i G z := by
  have h2 : F =ᶠ[𝓝 z] G := (hΩ.eventually_mem hz).mono h
  rw [dx, h2.fderiv_eq, dx]

private lemma dx_sum_mul {a b : Fin 2 → Space 2 × ℝ → ℝ} {z : Space 2 × ℝ} (ha : ∀ j, ContDiffAt ℝ ∞ (a j) z)
    (hb : ∀ j, ContDiffAt ℝ ∞ (b j) z) (i : Fin 2) :
    dx i (fun z => -∑ j, a j z * b j z) z = -∑ j, (dx i (a j) z * b j z + a j z * dx i (b j) z) := by
  have h := (HasFDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    (diffAt (ha j)).hasFDerivAt.mul (diffAt (hb j)).hasFDerivAt).neg
  have h2 := congrArg (fun A => A (EuclideanSpace.single i 1, 0)) h.fderiv
  refine (h2 : dx i _ z = _).trans ?_
  simp [dx, Fin.sum_univ_two]
  ring

private theorem gradient_apply (f : Space 2 → ℝ) (x : Space 2) (i : Fin 2) : gradient f x i = pd i f x := by
  have h : inner ℝ (gradient f x) (EuclideanSpace.single i 1) = fderiv ℝ f x (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [pd, ← h, EuclideanSpace.inner_single_right]
  simp

/-- **E7.** What the flow carries: the vorticity itself, and its derivatives up to products with derivatives of `v`.
Here `mat f` is the change of `f` along the flow. -/
theorem vorticity_carried {T : ℝ} {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ} (hv : NSOn 0 (Ico 0 T) v p) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (x : Space 2) :
    let om : Space 2 → ℝ → ℝ := fun y s => vorticity (v · s) y
    let mat : (Space 2 → ℝ → ℝ) → ℝ := fun f => fderiv ℝ (fun z : Space 2 × ℝ => f z.1 z.2) (x, t) (v x t, 1)
    mat om = 0 ∧
    (∀ i, mat (fun y s => pd i (om · s) y) = -∑ j, pd i (fun y => v y t j) x * pd j (om · t) x) ∧
    ∀ i l, mat (fun y s => pd i (pd l (om · s)) y) =
      -∑ j, (pd i (pd l fun y => v y t j) x * pd j (om · t) x + pd l (fun y => v y t j) x * pd i (pd j (om · t)) x +
        pd i (fun y => v y t j) x * pd l (pd j (om · t)) x) := by
  intro om mat
  set Ω : Set (Space 2 × ℝ) := univ ×ˢ Ioo 0 T with hΩdef
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_Ioo
  have hsub : Ω ⊆ univ ×ˢ Ico 0 T := prod_mono_right Ioo_subset_Ico_self
  let V : Space 2 × ℝ → Space 2 := fun z => v z.1 z.2
  let P : Space 2 × ℝ → ℝ := fun z => p z.1 z.2
  have hnh : ∀ z ∈ Ω, (univ ×ˢ Ico 0 T : Set (Space 2 × ℝ)) ∈ 𝓝 z := fun z hz => mem_of_superset (hΩ.mem_nhds hz) hsub
  have hV : ∀ z ∈ Ω, ContDiffAt ℝ ∞ V z := fun z hz => ((hv z.2 (hsub hz).2).vel z.1).contDiffAt (hnh z hz)
  have hP : ∀ z ∈ Ω, ContDiffAt ℝ ∞ P z := fun z hz => ((hv z.2 (hsub hz).2).pre z.1).contDiffAt (hnh z hz)
  have hVj : ∀ j, ∀ z ∈ Ω, ContDiffAt ℝ ∞ (fun z => V z j) z := fun j z hz =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp z (hV z hz)
  have hproj : ∀ j, ∀ z ∈ Ω, ∀ w, fderiv ℝ (fun z => V z j) z w = fderiv ℝ V z w j := fun j z hz w => by
    have := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp z (diffAt (hV z hz)).hasFDerivAt).fderiv
    exact congrArg (fun A => A w) this
  have hslice : ∀ z ∈ Ω, ∀ w, fderiv ℝ (v · z.2) z.1 w = fderiv ℝ V z (w, 0) := fun z hz w => by
    have h2 := (diffAt (hV z hz)).hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2)
    exact congrArg (fun A => A w) h2.fderiv
  -- the equation of Euler, component by component
  have hE : ∀ k, ∀ z ∈ Ω, fderiv ℝ (fun z => V z k) z (V z, 1) = -dx k P z := fun k z hz => by
    have h := (hv z.2 (hsub hz).2).eqn z.1
    have h1 : derivWithin (v z.1 ·) (Ico 0 T) z.2 = fderiv ℝ V z (0, 1) := by
      rw [derivWithin_of_mem_nhds (Ico_mem_nhds hz.2.1 hz.2.2)]
      have h3 : HasDerivAt (fun s : ℝ => ((z.1, s) : Space 2 × ℝ)) (0, 1) z.2 :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      exact ((diffAt (hV z hz)).hasFDerivAt.comp_hasDerivAt z.2 h3).deriv
    rw [h1, hslice z hz, ← map_add, zero_smul, zero_sub] at h
    have h2 := congrArg (fun w : Space 2 => w k) h
    simp only [PiLp.neg_apply] at h2
    rw [gradient_apply, pd_eq_dx (hP z hz)] at h2
    rw [hproj k z hz]
    simpa using h2
  have hdiv : ∀ z ∈ Ω, dx 0 (fun z => V z 0) z + dx 1 (fun z => V z 1) z = 0 := fun z hz => by
    have h := (hv z.2 (hsub hz).2).div_free z.1
    rw [divergence, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ), Fin.sum_univ_two] at h
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
      ContinuousLinearMap.coe_coe] at h
    rw [hslice z hz, hslice z hz] at h
    simp only [dx, hproj _ z hz]
    exact h
  -- the vorticity
  let W : Space 2 × ℝ → ℝ := fun z => om z.1 z.2
  have hW' : ∀ z ∈ Ω, W z = dx 0 (fun z => V z 1) z - dx 1 (fun z => V z 0) z := fun z hz => by
    simp only [W, om, vorticity]
    rw [hslice z hz, hslice z hz]
    simp only [dx, hproj _ z hz]
  have hWs : ∀ z ∈ Ω, ContDiffAt ℝ ∞ W z := fun z hz =>
    ((dx_smooth (hVj 1 z hz) 0).sub (dx_smooth (hVj 0 z hz) 1)).congr_of_eventuallyEq
      ((hΩ.eventually_mem hz).mono hW')
  have hdxP : ∀ k, ∀ z ∈ Ω, ContDiffAt ℝ ∞ (dx k P) z := fun k z hz => dx_smooth (hP z hz) k
  have hcommP : ∀ z ∈ Ω, dx 0 (dx 1 P) z = dx 1 (dx 0 P) z := fun z hz => by
    have key : ∀ a b, dx a (dx b P) z =
        fderiv ℝ (fderiv ℝ P) z (EuclideanSpace.single a 1, 0) (EuclideanSpace.single b 1, 0) := fun a b => by
      have h := ((((hP z hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
        (hasFDerivAt_const ((EuclideanSpace.single b 1, 0) : Space 2 × ℝ) z)).fderiv
      change fderiv ℝ (fun y => fderiv ℝ P y _) z _ = _
      rw [h]
      simp
    rw [key, key]
    exact ((hP z hz).isSymmSndFDerivAt (by simp)).eq _ _
  have hneg : ∀ i k z, dx i (fun z => -dx k P z) z = -dx i (dx k P) z := fun i k z => by
    simp only [dx]
    rw [fderiv_fun_neg]
    rfl
  have h0 : ∀ z ∈ Ω, fderiv ℝ W z (V z, 1) = 0 := fun z hz => by
    have e : fderiv ℝ W z = fderiv ℝ (dx 0 fun z => V z 1) z - fderiv ℝ (dx 1 fun z => V z 0) z := by
      rw [(show W =ᶠ[𝓝 z] _ from (hΩ.eventually_mem hz).mono hW').fderiv_eq]
      exact fderiv_fun_sub (diffAt (dx_smooth (hVj 1 z hz) 0)) (diffAt (dx_smooth (hVj 0 z hz) 1))
    have h1 := along_dx hΩ (hVj 1) hV (hE 1) hz 0
    have h2 := along_dx hΩ (hVj 0) hV (hE 0) hz 1
    rw [e]
    change fderiv ℝ (dx 0 fun z => V z 1) z (V z, 1) - fderiv ℝ (dx 1 fun z => V z 0) z (V z, 1) = 0
    rw [h1, h2, hneg, hneg, hcommP z hz]
    simp only [Fin.sum_univ_two]
    linear_combination (-(dx 0 (fun z => V z 1) z - dx 1 (fun z => V z 0) z)) * hdiv z hz
  have h1 : ∀ i, ∀ z ∈ Ω, fderiv ℝ (dx i W) z (V z, 1) = -∑ j, dx i (fun z => V z j) z * dx j W z := fun i z hz => by
    rw [along_dx hΩ hWs hV h0 hz i]
    simp [dx]
  have h2 : ∀ i l, ∀ z ∈ Ω, fderiv ℝ (dx i (dx l W)) z (V z, 1) =
      -∑ j, (dx i (dx l fun z => V z j) z * dx j W z + dx l (fun z => V z j) z * dx i (dx j W) z +
        dx i (fun z => V z j) z * dx j (dx l W) z) := fun i l z hz => by
    rw [along_dx hΩ (fun z hz => dx_smooth (hWs z hz) l) hV (h1 l) hz i,
      dx_sum_mul (fun j => dx_smooth (hVj j z hz) l) (fun j => dx_smooth (hWs z hz) j)]
    simp only [Fin.sum_univ_two]
    ring
  -- back to derivatives in space at a fixed time
  have hx : (x, t) ∈ Ω := ⟨mem_univ _, ht⟩
  have c1 : ∀ i, ∀ z ∈ Ω, pd i (om · z.2) z.1 = dx i W z := fun i z hz => pd_eq_dx (f := om) (hWs z hz) i
  have c1V : ∀ i j, ∀ z ∈ Ω, pd i (fun y => v y z.2 j) z.1 = dx i (fun z => V z j) z := fun i j z hz =>
    pd_eq_dx (f := fun y s => v y s j) (hVj j z hz) i
  have c2 : ∀ i l, ∀ z ∈ Ω, pd i (pd l (om · z.2)) z.1 = dx i (dx l W) z := fun i l z hz => by
    have hs : ContDiffAt ℝ ∞ (fun z : Space 2 × ℝ => pd l (om · z.2) z.1) z :=
      (dx_smooth (hWs z hz) l).congr_of_eventuallyEq ((hΩ.eventually_mem hz).mono (c1 l))
    rw [← dx_congr hΩ (c1 l) hz i]
    exact pd_eq_dx (f := fun y s => pd l (om · s) y) hs i
  have c2V : ∀ i l j, ∀ z ∈ Ω, pd i (pd l fun y => v y z.2 j) z.1 = dx i (dx l fun z => V z j) z := fun i l j z hz => by
    have hs : ContDiffAt ℝ ∞ (fun z : Space 2 × ℝ => pd l (fun y => v y z.2 j) z.1) z :=
      (dx_smooth (hVj j z hz) l).congr_of_eventuallyEq ((hΩ.eventually_mem hz).mono (c1V l j))
    rw [← dx_congr hΩ (c1V l j) hz i]
    exact pd_eq_dx (f := fun y s => pd l (fun y => v y s j) y) hs i
  have m : ∀ {F : Space 2 × ℝ → ℝ} {f : Space 2 → ℝ → ℝ}, (∀ z ∈ Ω, f z.1 z.2 = F z) →
      mat f = fderiv ℝ F (x, t) (V (x, t), 1) := fun {F f} h => by
    simp only [mat]
    rw [(show (fun z : Space 2 × ℝ => f z.1 z.2) =ᶠ[𝓝 (x, t)] F from (hΩ.eventually_mem hx).mono h).fderiv_eq]
  have hs : ContDiff ℝ ∞ (om · t) := contDiff_iff_contDiffAt.2 fun y => by
    have h : ContDiffAt ℝ ∞ (fun y : Space 2 => ((y, t) : Space 2 × ℝ)) y :=
      (contDiff_id.prodMk contDiff_const).contDiffAt
    exact ContDiffAt.comp (g := W) y (hWs (y, t) ⟨mem_univ _, ht⟩) h
  have hcomm : ∀ l j, dx j (dx l W) (x, t) = pd l (pd j (om · t)) x := fun l j => by
    rw [← c2 j l _ hx]
    exact congrFun (pd_comm hs j l) x
  refine ⟨h0 _ hx, fun i => ?_, fun i l => ?_⟩
  · rw [m (f := fun y s => pd i (om · s) y) (c1 i), h1 i _ hx]
    simp only [← c1 _ _ hx, ← c1V _ _ _ hx]
  · rw [m (f := fun y s => pd i (pd l (om · s)) y) (c2 i l), h2 i l _ hx]
    simp only [hcomm, ← c1 _ _ hx, ← c1V _ _ _ hx, ← c2V _ _ _ _ hx]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ => by rw [congrFun (pd_comm hs j i) x])

/-! ### The barrier -/

/-- **E5.** A barrier for a quantity that is carried by a flow `U`. If at every place where it is largest and equal to
`b` it grows along the flow more slowly than `b`, it never reaches `b`. -/
theorem carried_lt_barrier {T : ℝ} {g : Space 2 → ℝ → ℝ} {U : Space 2 → ℝ → Space 2} {b b' : ℝ → ℝ}
    (hg : ContinuousOn (fun z : Space 2 × ℝ => g z.1 z.2) (univ ×ˢ Ico 0 T))
    (hper : ∀ t ∈ Ico 0 T, IsOnePeriodic (g · t))
    (hb : ContinuousOn b (Ico 0 T)) (hb' : ∀ t ∈ Ioo 0 T, HasDerivAt b (b' t) t) (h0 : ∀ x, g x 0 < b 0)
    (hd : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, g y t ≤ b t) → g x t = b t →
      ∃ A : Space 2 × ℝ →L[ℝ] ℝ, HasFDerivAt (fun z : Space 2 × ℝ => g z.1 z.2) A (x, t) ∧ A (U x t, 1) < b' t) :
    ∀ t ∈ Ico 0 T, ∀ x, g x t < b t := by
  intro t₁ ht₁ x₁
  by_contra hcon
  push Not at hcon
  -- the times and places in the closed box, up to `t₁`, at which the barrier is reached
  let φ : Space 2 × ℝ → ℝ := fun z => g z.1 z.2 - b z.2
  have hsub : cube 2 ×ˢ Icc 0 t₁ ⊆ univ ×ˢ Ico 0 T := prod_mono (subset_univ _) (Icc_subset_Ico_right ht₁.2)
  have hφ : ContinuousOn φ (univ ×ˢ Ico 0 T) := hg.sub (hb.comp continuousOn_snd fun z hz => hz.2)
  have hcpt : IsCompact (cube 2 ×ˢ Icc (0 : ℝ) t₁) := isCompact_cube.prod isCompact_Icc
  have hK : IsCompact ((cube 2 ×ˢ Icc (0 : ℝ) t₁) ∩ φ ⁻¹' Ici 0) :=
    hcpt.of_isClosed_subset ((hφ.mono hsub).preimage_isClosed_of_isClosed hcpt.isClosed isClosed_Ici) inter_subset_left
  have move : ∀ t ∈ Ico 0 T, ∀ y, ∃ y' ∈ cube 2, g y' t = g y t := fun t ht y => by
    obtain ⟨m, hm⟩ := exists_add_int_mem_box y
    exact ⟨_, box_subset_cube hm, (hper t ht).add_int m y⟩
  obtain ⟨y₁, hy₁, he₁⟩ := move t₁ ht₁ x₁
  have hne : ((cube 2 ×ˢ Icc (0 : ℝ) t₁) ∩ φ ⁻¹' Ici 0).Nonempty :=
    ⟨(y₁, t₁), ⟨hy₁, ht₁.1, le_rfl⟩, by simp only [φ, mem_preimage, mem_Ici]; linarith⟩
  -- the first such time
  obtain ⟨⟨x, t⟩, ⟨⟨-, ht⟩, hφt⟩, hmin⟩ := hK.exists_isMinOn hne continuousOn_snd
  simp only at ht
  have htT : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_lt ht₁.2⟩
  have hge : b t ≤ g x t := by simpa [φ] using hφt
  have hbefore : ∀ s ∈ Ico 0 t, ∀ y, g y s < b s := fun s hs y => by
    by_contra h
    push Not at h
    have hsT : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans htT.2⟩
    obtain ⟨y', hy', he⟩ := move s hsT y
    have := hmin (a := (y', s)) ⟨⟨hy', hs.1, hs.2.le.trans ht.2⟩, by simp only [φ, mem_preimage, mem_Ici]; linarith⟩
    exact absurd hs.2 (not_lt.2 this)
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with h | h
    · exact absurd (h0 x) (not_lt.2 (h ▸ hge))
    · exact h
  have htI : t ∈ Ioo 0 T := ⟨ht0, htT.2⟩
  have hnhd : (univ ×ˢ Ico 0 T : Set (Space 2 × ℝ)) ∈ 𝓝 (x, t) := prod_mem_nhds univ_mem (Ico_mem_nhds ht0 htT.2)
  -- everywhere at the time `t` the value is at most `b t`
  have hle : ∀ y, g y t ≤ b t := fun y => by
    have hc : ContinuousAt (fun s : ℝ => g y s - b s) t := by
      have h1 : ContinuousAt φ (y, t) := (hφ (y, t) ⟨mem_univ _, htT⟩).continuousAt
        (prod_mem_nhds univ_mem (Ico_mem_nhds ht0 htT.2))
      exact ContinuousAt.comp (g := φ) (f := fun s : ℝ => (y, s)) h1 (by fun_prop)
    have h2 : Tendsto (fun s : ℝ => g y s - b s) (𝓝[<] t) (𝓝 (g y t - b t)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : ∀ᶠ s in 𝓝[<] t, g y s - b s ≤ 0 :=
      eventually_of_mem (Ioo_mem_nhdsLT ht0) fun s hs => by linarith [hbefore s ⟨hs.1.le, hs.2⟩ y]
    linarith [le_of_tendsto h2 h3]
  obtain ⟨A, hA, hlt⟩ := hd t htI x hle (le_antisymm (hle x) hge)
  -- no slope in space at a maximum
  have hspace : ∀ w : Space 2, A (w, 0) = 0 := fun w => by
    have h1 : HasFDerivAt (g · t) (A.comp (.inl ℝ (Space 2) ℝ)) x := 
      HasFDerivAt.comp (g := fun z : Space 2 × ℝ => g z.1 z.2) x hA (hasFDerivAt_prodMk_left x t)
    have h2 : IsLocalMax (g · t) x := .of_forall fun y => (hle y).trans hge
    exact congrArg (fun B => B w) (h2.hasFDerivAt_eq_zero h1)
  -- and in time it rises at least as fast as the barrier
  have htime : b' t ≤ A (0, 1) := by
    have h1 : HasDerivAt (fun s : ℝ => g x s - b s) (A (0, 1) - b' t) t := by
      have h2 : HasDerivAt (fun s : ℝ => ((x, s) : Space 2 × ℝ)) (0, 1) t :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      exact (hA.comp_hasDerivAt t h2).sub (hb' t htI)
    have h3 := hasDerivWithinAt_iff_tendsto_slope.1 (h1.hasDerivWithinAt (s := Iio t))
    rw [diff_singleton_eq_self (by simp)] at h3
    have h4 : ∀ᶠ s in 𝓝[<] t, 0 ≤ slope (fun s : ℝ => g x s - b s) t s := by
      filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
      rw [slope_def_field]
      refine div_nonneg_of_nonpos ?_ (by linarith [hs.2])
      linarith [hbefore s ⟨hs.1.le, hs.2⟩ x]
    linarith [ge_of_tendsto h3 h4]
  have hsum : A (U x t, 1) = A (U x t, 0) + A (0, 1) := by rw [← map_add]; simp
  rw [hsum, hspace] at hlt
  linarith

end LeanBoard.Euler2D
