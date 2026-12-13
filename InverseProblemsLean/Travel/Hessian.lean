import InverseProblemsLean.Travel.Eikonal

/-!
# The two-point travel time: gradients at both ends and the mixed Hessian

`Γ(y, x) = ‖G(y, x)‖ / n(y)`, where `v = G(y, x)` is the initial momentum of the ray from `y`
to `x` (`G` a continuous local inverse of `(y, v) ↦ (y, x(1; y, v))`).  Then
`∇_x Γ = (n(y)/‖v‖) p(1)` and `∇_y Γ = -(n(y)/‖v‖) v`; the mixed Hessian is
`∂_x ∇_y Γ (∂_v E u) = -(n(y)/‖v‖) P_⊥ u`, i.e. `H = -(n(y)/‖v‖) P_⊥ (∂_v E)^{-1}` with
`∂_v E` the Jacobi matrix (`P_⊥` the projection orthogonal to `v`).
-/

open Set Filter Topology InnerProductSpace Real
open scoped NNReal Gradient

namespace InverseProblemsLean.Travel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {n : F → ℝ} (hn : ContDiff ℝ 3 n) (hpos : ∀ x, 0 < n x)
include hn hpos

/-- **two-point eikonal**: gradients of the travel time at the source and at the receiver -/
theorem two_point_grad {c : F × F → ℝ} {φ : ℝ → F × F → F × F}
    (hφ0 : ∀ b, φ 0 b = b) (hφc : ∀ b, Continuous fun t => φ t b)
    (hφd : ∀ b, ∀ t ∈ Ico (0:ℝ) 1,
      HasDerivWithinAt (fun t => φ t b) (rayVc n c (φ t b)) (Ici t) t)
    (hφJ : ∀ b, ∃ J : ℝ → (F × F) →L[ℝ] (F × F), J 0 = ContinuousLinearMap.id ℝ _ ∧
      Continuous J ∧ (∀ t ∈ Ico (0:ℝ) 1,
        HasDerivWithinAt J ((fderiv ℝ (rayVc n c) (φ t b)).comp (J t)) (Ici t) t) ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt (φ t) (J t) b)
    {O : Set (F × F)} (hO : IsOpen O) {G : F → F → F}
    (hEG : ∀ q ∈ O, (φ 1 (q.1, G q.1 q.2)).1 = q.2)
    {y x : F} (hq : (y, x) ∈ O) (hGc : ContinuousAt (fun q : F × F => G q.1 q.2) (y, x))
    (hv0 : G y x ≠ 0)
    (hc1 : ∀ t ∈ Icc (0:ℝ) 1, c =ᶠ[𝓝 (φ t (y, G y x))] fun _ => 1)
    (hinj : Function.Injective (fderiv ℝ (fun w => (φ 1 (y, w)).1) (G y x))) :
    HasFDerivAt (fun q : F × F => ‖G q.1 q.2‖ / n q.1)
      ((n y / ‖G y x‖) • ((innerSL ℝ (φ 1 (y, G y x)).2).comp (ContinuousLinearMap.snd ℝ F F)
        - (innerSL ℝ (G y x)).comp (ContinuousLinearMap.fst ℝ F F))) (y, x) := by
  set v := G y x with hv
  have hn0 := hpos y
  obtain ⟨J, hJ0, hJc, hJd, hJ⟩ := hφJ (y, v)
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the joint map `(y, v) ↦ (y, E(y, v))` and its derivative
  set Et : F × F → F × F := fun w => (w.1, (φ 1 w).1) with hEt
  set D : (F × F) →L[ℝ] (F × F) := (ContinuousLinearMap.fst ℝ F F).prod
    ((ContinuousLinearMap.fst ℝ F F).comp (J 1)) with hD
  have hEtd : HasFDerivAt Et D (y, v) :=
    (hasFDerivAt_fst).prodMk ((hasFDerivAt_fst (𝕜 := ℝ) (E := F) (F := F)).comp (y, v)
      (hJ 1 h01))
  -- `∂_v E` is the restriction of `J 1` to `(0, ·)`
  have hEv : HasFDerivAt (fun w => (φ 1 (y, w)).1)
      (((ContinuousLinearMap.fst ℝ F F).comp (J 1)).comp (ContinuousLinearMap.inr ℝ F F)) v :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := F) (F := F)).comp v
      ((hJ 1 h01).comp v (hasFDerivAt_prodMk_right y v))
  have hinj' : Function.Injective fun u => (J 1 (0, u)).1 := by
    have := hinj; rw [hEv.fderiv] at this; exact this
  have hDinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).mpr ?_
    rintro ⟨ξ, η⟩ h
    simp only [hD, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, Prod.mk_eq_zero] at h
    obtain ⟨rfl, h2⟩ := h
    have : η = 0 := hinj' (by
      show (J 1 (0, η)).1 = (J 1 (0, 0)).1
      rw [h2, Prod.mk_zero_zero, map_zero]; rfl)
    simp [this]
  set De : (F × F) ≃L[ℝ] (F × F) :=
    (LinearEquiv.ofInjectiveEndo (D : (F × F) →ₗ[ℝ] (F × F)) hDinj).toContinuousLinearEquiv
  have hDeD : (De : (F × F) →L[ℝ] (F × F)) = D := by ext <;> rfl
  -- the joint inverse
  set Gt : F × F → F × F := fun q => (q.1, G q.1 q.2) with hGt
  have hGtc : ContinuousAt Gt (y, x) := continuousAt_fst.prodMk hGc
  have hGtd : HasFDerivAt Gt (De.symm : (F × F) →L[ℝ] (F × F)) (y, x) := by
    refine HasFDerivAt.of_local_left_inverse hGtc (by rw [hDeD]; exact hEtd) ?_
    filter_upwards [hO.mem_nhds hq] with q hq'
    simp only [hGt, hEt]
    rw [hEG q hq']
  -- the function `w ↦ ‖w.2‖ / n w.1` at `(y, v)`
  have hnd : HasFDerivAt n (fderiv ℝ n y) y := ((hn.differentiable (by norm_num)) y).hasFDerivAt
  have hsq := (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hnv : ‖v‖ ^ 2 ≠ 0 := by positivity
  have hnorm : HasFDerivAt (fun u : F => ‖u‖) ((1 / (2 * √(‖v‖ ^ 2))) •
      (2 • innerSL ℝ v)) v := by
    have := hsq.sqrt hnv
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  have h1 := hnorm.comp (y, v) (hasFDerivAt_snd (𝕜 := ℝ) (E := F) (F := F))
  have h2' : HasFDerivAt (fun w : F × F => n w.1)
      ((fderiv ℝ n y).comp (ContinuousLinearMap.fst ℝ F F)) (y, v) :=
    hnd.comp (y, v) (hasFDerivAt_fst (𝕜 := ℝ) (E := F) (F := F))
  have h2 := (hasDerivAt_inv hn0.ne').comp_hasFDerivAt (y, v) h2'
  have hf := h1.mul h2
  have hGtd' : HasFDerivAt Gt (De.symm : (F × F) →L[ℝ] (F × F)) (y, x) := hGtd
  have hGyx : Gt (y, x) = (y, v) := rfl
  rw [← hGyx] at hf
  have hcomp := hf.comp (y, x) hGtd'
  refine (hcomp.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  swap
  · simp [hGt, div_eq_mul_inv]
  -- identify the derivative through the Gauss lemma
  apply ContinuousLinearMap.ext
  rintro ⟨ξ, η⟩
  obtain ⟨⟨ξ', u⟩, hpre⟩ : ∃ w, De w = (ξ, η) := ⟨De.symm (ξ, η), by simp⟩
  have hDw : De (ξ', u) = D (ξ', u) := by rw [← hDeD]; rfl
  rw [← hpre]
  have hsymm : (De.symm : (F × F) →L[ℝ] (F × F)) (De (ξ', u)) = (ξ', u) := by simp
  rw [ContinuousLinearMap.comp_apply, hsymm, hDw]
  have hg := gauss hn hpos zero_le_one hφ0 hφc hφd hJ0 hJc hJd hJ hc1 (ξ', u)
  simp only [one_mul] at hg
  have hnvv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  simp only [hD, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Function.comp_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.sub_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Real.sqrt_sq (norm_nonneg _)]
  rw [hg]
  unfold hamD
  simp only [hGyx]
  field_simp
  ring

omit hn in
/-- **mixed Hessian of the travel time**: `x ↦ ∇_y Γ(y, x) = -(n(y)/‖G(y,x)‖) G(y,x)` has
derivative `H` with `H (∂_v E u) = -(n(y)/‖v‖) P_⊥ u`, i.e. `H = -(n(y)/‖v‖) P_⊥ (∂_v E)^{-1}`. -/
theorem mixed_hessian {φ : ℝ → F × F → F × F} {y x : F} {G : F → F}
    (hJ : HasFDerivAt (fun w => (φ 1 (y, w)).1)
      (fderiv ℝ (fun w => (φ 1 (y, w)).1) (G x)) (G x))
    {U : Set F} (hU : IsOpen U) (hx : x ∈ U) (hEG : ∀ x' ∈ U, (φ 1 (y, G x')).1 = x')
    (hGc : ContinuousAt G x) (hv0 : G x ≠ 0)
    (hinj : Function.Injective (fderiv ℝ (fun w => (φ 1 (y, w)).1) (G x))) :
    ∃ L : F →L[ℝ] F, HasFDerivAt (fun x' => -(n y / ‖G x'‖) • G x') L x ∧
      ∀ u, L (fderiv ℝ (fun w => (φ 1 (y, w)).1) (G x) u) =
        -(n y / ‖G x‖) • (u - (⟪G x, u⟫_ℝ / ‖G x‖ ^ 2) • G x) := by
  set v := G x with hv
  set Ld := fderiv ℝ (fun w => (φ 1 (y, w)).1) v
  set Le : F ≃L[ℝ] F :=
    (LinearEquiv.ofInjectiveEndo (Ld : F →ₗ[ℝ] F) hinj).toContinuousLinearEquiv
  have hLeL : (Le : F →L[ℝ] F) = Ld := by ext; rfl
  have hGd : HasFDerivAt G (Le.symm : F →L[ℝ] F) x :=
    HasFDerivAt.of_local_left_inverse hGc (by rw [hLeL]; exact hJ)
      (by filter_upwards [hU.mem_nhds hx] with x' hx' using hEG x' hx')
  -- `w ↦ -(n y) ‖w‖⁻¹ • w`
  have hnv : ‖v‖ ^ 2 ≠ 0 := by positivity
  have hnvv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  have hnorm : HasFDerivAt (fun u : F => ‖u‖) ((1 / (2 * √(‖v‖ ^ 2))) •
      (2 • innerSL ℝ v)) v := by
    have := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.sqrt hnv
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  have hinv := ((hasDerivAt_inv hnvv).comp_hasFDerivAt v hnorm).const_mul (-(n y))
  have hh := hinv.smul (hasFDerivAt_id v)
  have hcomp := hh.comp x hGd
  refine ⟨_, hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x' => ?_), fun u => ?_⟩
  · simp only [Function.comp_apply, Pi.smul_apply', id]
    rw [div_eq_mul_inv, neg_mul]
  · have hsymm : (Le.symm : F →L[ℝ] F) (Ld u) = u := by
      rw [← hLeL]; simp
    simp only [ContinuousLinearMap.comp_apply, hsymm, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Real.sqrt_sq (norm_nonneg _)]
    simp only [Nat.cast_ofNat, Function.comp_apply, id]
    have e1 : -n y * ‖v‖⁻¹ = -(n y / ‖v‖) := by rw [div_eq_mul_inv, neg_mul]
    have e2 : -n y * (-(‖v‖ ^ 2)⁻¹ * (1 / (2 * ‖v‖) * (2 * ⟪v, u⟫_ℝ))) =
        (n y / ‖v‖) * (⟪v, u⟫_ℝ / ‖v‖ ^ 2) := by
      field_simp
    rw [e1, e2]
    module

end InverseProblemsLean.Travel
