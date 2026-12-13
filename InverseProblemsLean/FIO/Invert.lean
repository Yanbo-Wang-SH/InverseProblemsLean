import InverseProblemsLean.FIO.HamFlow
import InverseProblemsLean.ODE.IFT

/-!
# Inverting maps close to the identity

`near_id_solve`: if `g − id` is `½`-Lipschitz on `B̄(c, R)` and moves points by at most `R/2`,
then `g z = x` has exactly one solution `z ∈ B̄(c, R)` for each `x ∈ B̄(c, R/2)`.
`lip_of_fderiv`: the Lipschitz bound from `‖Dg − I‖ ≤ ½`.
-/

open Set Filter Topology Metric
open scoped NNReal ContDiff

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem near_id_solve {g : E → E} {c : E} {R : ℝ} (hR : 0 ≤ R)
    (hlip : ∀ z ∈ closedBall c R, ∀ z' ∈ closedBall c R, ‖(g z - z) - (g z' - z')‖ ≤ 1 / 2 * ‖z - z'‖)
    (hmove : ∀ z ∈ closedBall c R, ‖g z - z‖ ≤ R / 2) {x : E} (hx : x ∈ closedBall c (R / 2)) :
    ∃ z ∈ closedBall c R, g z = x ∧ ∀ z' ∈ closedBall c R, g z' = x → z' = z := by
  set f : E → E := fun z => x - (g z - z)
  have hmaps : MapsTo f (closedBall c R) (closedBall c R) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hx ⊢
    calc ‖f z - c‖ = ‖(x - c) - (g z - z)‖ := by simp only [f]; abel_nf
      _ ≤ ‖x - c‖ + ‖g z - z‖ := norm_sub_le _ _
      _ ≤ R / 2 + R / 2 := add_le_add hx (hmove z hz)
      _ = R := by ring
  have hcon : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict f _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨z, hz⟩ ⟨z', hz'⟩
    simp only [MapsTo.restrict, Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm]
    have := hlip z hz z' hz'
    calc ‖f z - f z'‖ = ‖(g z - z) - (g z' - z')‖ := by simp only [f]; rw [← norm_neg]; congr 1; abel
      _ ≤ 1 / 2 * ‖z - z'‖ := this
      _ = _ := by push_cast; ring
  have hc : c ∈ closedBall c R := mem_closedBall_self hR
  obtain ⟨z, hz, hfix, -⟩ := hcon.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hc
    (edist_ne_top _ _)
  have hgz : g z = x := by
    have : f z = z := hfix
    simp only [f] at this
    have h2 : x - g z = 0 := by rw [← sub_eq_zero.2 this]; abel
    exact (sub_eq_zero.1 h2).symm
  refine ⟨z, hz, hgz, fun z' hz' hgz' => ?_⟩
  have h := hlip z' hz' z hz
  rw [hgz, hgz', show x - z' - (x - z) = -(z' - z) by abel, norm_neg] at h
  have : ‖z' - z‖ ≤ 0 := by linarith [norm_nonneg (z' - z)]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- the Lipschitz bound for `g − id` from `‖Dg − I‖ ≤ ½` on a convex set -/
lemma lip_of_fderiv {g : E → E} {s : Set E} (hs : Convex ℝ s) (hd : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hD : ∀ z ∈ s, ‖fderiv ℝ g z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ∀ z ∈ s, ∀ z' ∈ s, ‖(g z - z) - (g z' - z')‖ ≤ 1 / 2 * ‖z - z'‖ := by
  intro z hz z' hz'
  have h := hs.norm_image_sub_le_of_norm_fderiv_le (f := fun w => g w - w) (C := 1 / 2)
    (fun w hw => (hd w hw).sub differentiableAt_id) (fun w hw => by
      have h1 : HasFDerivAt (fun w => g w - w) (fderiv ℝ g w - ContinuousLinearMap.id ℝ E) w :=
        (hd w hw).hasFDerivAt.sub (hasFDerivAt_id w)
      rw [h1.fderiv]; exact hD w hw) hz' hz
  simpa using h

section param

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ E]

/-- the data of a parametrised near-identity map on `B̄(c, R)` -/
structure NearId (X : P → E → E) (S0 : Set P) (c : E) (R : ℝ) : Prop where
  R_pos : 0 < R
  cpt : IsCompact S0
  cont : ContinuousOn (fun w : P × E => X w.1 w.2) (S0 ×ˢ closedBall c R)
  lip : ∀ ρ ∈ S0, ∀ z ∈ closedBall c R, ∀ z' ∈ closedBall c R,
    ‖(X ρ z - z) - (X ρ z' - z')‖ ≤ 1 / 2 * ‖z - z'‖
  move : ∀ ρ ∈ S0, ∀ z ∈ closedBall c R, ‖X ρ z - z‖ ≤ R / 2

open Classical in
/-- the inverse `Z ρ x` (the solution of `X ρ z = x` in `B̄(c, R)`) -/
noncomputable def invZ (X : P → E → E) (c : E) (R : ℝ) (ρ : P) (x : E) : E :=
  if h : ∃ z ∈ closedBall c R, X ρ z = x then h.choose else c

variable {X : P → E → E} {S0 : Set P} {c : E} {R : ℝ}

lemma NearId.solve (h : NearId X S0 c R) {ρ : P} (hρ : ρ ∈ S0) {x : E} (hx : x ∈ closedBall c (R / 2)) :
    invZ X c R ρ x ∈ closedBall c R ∧ X ρ (invZ X c R ρ x) = x := by
  obtain ⟨z, hz, hzx, -⟩ := near_id_solve h.R_pos.le (h.lip ρ hρ) (h.move ρ hρ) hx
  have hex : ∃ z ∈ closedBall c R, X ρ z = x := ⟨z, hz, hzx⟩
  simp only [invZ, dif_pos hex]
  exact ⟨hex.choose_spec.1, hex.choose_spec.2⟩

lemma NearId.unique (h : NearId X S0 c R) {ρ : P} (hρ : ρ ∈ S0) {z z' : E} (hz : z ∈ closedBall c R)
    (hz' : z' ∈ closedBall c R) (he : X ρ z = X ρ z') : z = z' := by
  have hl := h.lip ρ hρ z hz z' hz'
  rw [he, show X ρ z' - z - (X ρ z' - z') = -(z - z') by abel, norm_neg] at hl
  have : ‖z - z'‖ ≤ 0 := by linarith [norm_nonneg (z - z')]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- the inverse is continuous -/
theorem NearId.continuousOn (h : NearId X S0 c R) :
    ContinuousOn (fun w : P × E => invZ X c R w.1 w.2) (S0 ×ˢ closedBall c (R / 2)) := by
  have hK : IsCompact (S0 ×ˢ closedBall c R) := h.cpt.prod (isCompact_closedBall c R)
  have huc := hK.uniformContinuousOn_of_continuous h.cont
  rw [Metric.uniformContinuousOn_iff] at huc
  intro w hw
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := huc (ε / 4) (by positivity)
  refine ⟨min δ (ε / 4), lt_min hδ (by positivity), fun w' hw' hd => ?_⟩
  obtain ⟨hZ, hXZ⟩ := h.solve hw.1 hw.2
  obtain ⟨hZ', hXZ'⟩ := h.solve hw'.1 hw'.2
  set z := invZ X c R w.1 w.2
  set z' := invZ X c R w'.1 w'.2
  -- `‖z − z'‖ ≤ 2 ‖X ρ z − X ρ z'‖`
  have hl := h.lip w.1 hw.1 z hZ z' hZ'
  have h1 : ‖z - z'‖ ≤ 2 * ‖X w.1 z - X w.1 z'‖ := by
    have : ‖z - z'‖ ≤ ‖X w.1 z - X w.1 z'‖ + ‖(X w.1 z - z) - (X w.1 z' - z')‖ := by
      calc ‖z - z'‖ = ‖(X w.1 z - X w.1 z') - ((X w.1 z - z) - (X w.1 z' - z'))‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    linarith
  have h2 : dist (X w'.1 z') (X w.1 z') < ε / 4 := by
    refine hδε (w'.1, z') ⟨hw'.1, hZ'⟩ (w.1, z') ⟨hw.1, hZ'⟩ ?_
    calc dist ((w'.1, z') : P × E) (w.1, z') ≤ dist w' w := by
          rw [Prod.dist_eq, Prod.dist_eq, dist_self]
          exact max_le (le_max_left _ _) (by positivity)
      _ < δ := lt_of_lt_of_le hd (min_le_left _ _)
  have hxx : dist w'.2 w.2 < ε / 4 := lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_right _ _)
    (lt_of_lt_of_le hd (min_le_right _ _))
  rw [dist_eq_norm] at h2 hxx ⊢
  rw [hXZ'] at h2
  have h3 : ‖X w.1 z - X w.1 z'‖ ≤ ‖w.2 - w'.2‖ + ‖w'.2 - X w.1 z'‖ := by
    rw [hXZ]; calc ‖w.2 - X w.1 z'‖ = ‖(w.2 - w'.2) + (w'.2 - X w.1 z')‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  rw [norm_sub_rev] at hxx
  have : ‖z' - z‖ = ‖z - z'‖ := norm_sub_rev _ _

  linarith

/-- **smoothness of the inverse** (inverse function theorem) -/
theorem NearId.contDiffAt (h : NearId X S0 c R) {O : Set (P × E)} (hO : IsOpen O)
    (hXs : ContDiffOn ℝ ∞ (fun w : P × E => X w.1 w.2) O) (hsub : S0 ×ˢ closedBall c R ⊆ O)
    (hDz : ∀ ρ ∈ S0, ∀ z ∈ closedBall c R,
      ‖(fderiv ℝ (fun w : P × E => X w.1 w.2) (ρ, z)).comp (ContinuousLinearMap.inr ℝ P E) -
        ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2)
    {ρ : P} {x : E} (hint : (ρ, x) ∈ interior (S0 ×ˢ closedBall c (R / 2))) :
    ContDiffAt ℝ ∞ (fun w : P × E => invZ X c R w.1 w.2) (ρ, x) := by
  have hmem : (ρ, x) ∈ S0 ×ˢ closedBall c (R / 2) := interior_subset hint
  obtain ⟨hZ, hXZ⟩ := h.solve hmem.1 hmem.2
  set u : P × E → E := fun w => X w.1 w.2
  set z := invZ X c R ρ x
  set a : P × E := (ρ, z)
  have ha : a ∈ O := hsub ⟨hmem.1, hZ⟩
  have hua : ContDiffAt ℝ ∞ u a := hXs.contDiffAt (hO.mem_nhds ha)
  set f : P × E → P × E := fun w => (w.1, u w)
  have hf : ContDiffAt ℝ ∞ f a := contDiffAt_fst.prodMk hua
  set f' : P × E →L[ℝ] P × E := (ContinuousLinearMap.fst ℝ P E).prod (fderiv ℝ u a)
  have hf' : HasFDerivAt f f' a :=
    (hasFDerivAt_fst).prodMk (hua.differentiableAt (by simp)).hasFDerivAt
  have hinj : Function.Injective (f' : P × E →ₗ[ℝ] P × E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨dρ, dz⟩ h0
    simp only [ContinuousLinearMap.coe_coe, f', ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', Prod.mk_eq_zero] at h0
    obtain ⟨h1, h2⟩ := h0
    subst h1
    have hb := (hDz ρ hmem.1 z hZ)
    have h3 : ‖dz‖ ≤ 1 / 2 * ‖dz‖ := by
      have := ContinuousLinearMap.le_of_opNorm_le _ hb dz
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearMap.id_apply] at this
      rw [h2, zero_sub, norm_neg] at this
      exact this
    have : ‖dz‖ = 0 := by linarith [norm_nonneg dz]
    simp [norm_eq_zero.1 this]
  set e : (P × E) ≃L[ℝ] (P × E) :=
    (LinearMap.linearEquivOfInjective (f' : P × E →ₗ[ℝ] P × E) hinj rfl).toContinuousLinearEquiv
  have he : (e : P × E →L[ℝ] P × E) = f' := by ext w <;> rfl
  have hfa : f a = (ρ, x) := by simp [f, u, a, hXZ]
  set g : P × E → P × E := fun y => (y.1, invZ X c R y.1 y.2)
  have hnhds : S0 ×ˢ closedBall c (R / 2) ∈ 𝓝 (ρ, x) := mem_interior_iff_mem_nhds.1 hint
  have hgc : ContinuousAt g (f a) := by
    rw [hfa]
    exact continuousAt_fst.prodMk ((h.continuousOn (ρ, x) hmem).continuousAt hnhds)
  have hga : g (f a) = a := by rw [hfa]
  have hfg : ∀ᶠ y in 𝓝 (f a), f (g y) = y := by
    rw [hfa]
    filter_upwards [hnhds] with y hy
    simp only [f, g, u, (h.solve hy.1 hy.2).2]
  have hinv := ODE.contDiffAt_local_inverse hf (he ▸ hf') (by simp) hgc hga hfg
  rw [hfa] at hinv
  exact contDiffAt_snd.comp _ hinv

end param

end InverseProblemsLean.FIO
