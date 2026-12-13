import InverseProblemsLean.Travel.Hessian

/-!
# Variation fields of the two-point ray: Jacobi representation and transversality

For the two-point ray `γ_{y,x}(s) = x(s; y, G(y,x))` (momentum parametrisation, `s ∈ [0,1]`), the
derivative in the end points is `∂γ(s)(ξ, u) = (J(s) L(ξ, u))_x`, where `J` solves the linearised
ray equation (`J' = DV(z(s)) J`, `J(0) = I`) and `L(ξ, u)` is the initial variation with
`(L(ξ,u))_x = ξ` and `(J(1) L(ξ,u))_x = u` (`variation_field`): the variation field is the
two-point Jacobi field with boundary values `ξ` at the source and `u` at the receiver.  The cases
`ξ = 0` and `u = 0` are `J(t)J(T)⁻¹u` and `K(t)K(0)⁻¹ξ`.

Moreover (Gauss lemma) `⟨p(s), ∂γ(s)(ξ, u)⟩ = (1 - s)⟨p(0), ξ⟩ + s⟨p(1), u⟩`; in particular the
variation fields of transverse end point variations are transverse along the whole ray
(`variation_transverse`): their longitudinal component vanishes.
-/

open Set Filter Topology InnerProductSpace Real
open scoped NNReal Gradient

namespace InverseProblemsLean.Travel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {n : F → ℝ} (hn : ContDiff ℝ 3 n) (hpos : ∀ x, 0 < n x)
include hn hpos

/-- **variation fields of the two-point ray** -/
theorem variation_field {c : F × F → ℝ} {φ : ℝ → F × F → F × F}
    (hφ0 : ∀ b, φ 0 b = b) (hφc : ∀ b, Continuous fun t => φ t b)
    (hφd : ∀ b, ∀ t ∈ Ico (0:ℝ) 1,
      HasDerivWithinAt (fun t => φ t b) (rayVc n c (φ t b)) (Ici t) t)
    {O : Set (F × F)} (hO : IsOpen O) {G : F → F → F}
    (hEG : ∀ q ∈ O, (φ 1 (q.1, G q.1 q.2)).1 = q.2)
    {y x : F} (hq : (y, x) ∈ O) (hGc : ContinuousAt (fun q : F × F => G q.1 q.2) (y, x))
    (hc1 : ∀ t ∈ Icc (0:ℝ) 1, c =ᶠ[𝓝 (φ t (y, G y x))] fun _ => 1)
    {J : ℝ → (F × F) →L[ℝ] (F × F)} (hJ0 : J 0 = ContinuousLinearMap.id ℝ _)
    (hJc : Continuous J) (hJd : ∀ t ∈ Ico (0:ℝ) 1,
      HasDerivWithinAt J ((fderiv ℝ (rayVc n c) (φ t (y, G y x))).comp (J t)) (Ici t) t)
    (hJ : ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt (φ t) (J t) (y, G y x))
    (hinj : Function.Injective (fderiv ℝ (fun w => (φ 1 (y, w)).1) (G y x))) :
    ∃ L : (F × F) →L[ℝ] (F × F),
      (∀ q, (L q).1 = q.1) ∧ (∀ q, (J 1 (L q)).1 = q.2) ∧
      (∀ s ∈ Icc (0:ℝ) 1, HasFDerivAt (fun q : F × F => (φ s (q.1, G q.1 q.2)).1)
        ((ContinuousLinearMap.fst ℝ F F).comp ((J s).comp L)) (y, x)) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ q : F × F,
        ⟪(φ s (y, G y x)).2, (J s (L q)).1⟫_ℝ =
          (1 - s) * ⟪G y x, q.1⟫_ℝ + s * ⟪(φ 1 (y, G y x)).2, q.2⟫_ℝ := by
  set v := G y x with hv
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set Et : F × F → F × F := fun w => (w.1, (φ 1 w).1) with hEt
  set D : (F × F) →L[ℝ] (F × F) := (ContinuousLinearMap.fst ℝ F F).prod
    ((ContinuousLinearMap.fst ℝ F F).comp (J 1)) with hD
  have hEtd : HasFDerivAt Et D (y, v) :=
    (hasFDerivAt_fst).prodMk ((hasFDerivAt_fst (𝕜 := ℝ) (E := F) (F := F)).comp (y, v)
      (hJ 1 h01))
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
  set Gt : F × F → F × F := fun q => (q.1, G q.1 q.2) with hGt
  have hGtc : ContinuousAt Gt (y, x) := continuousAt_fst.prodMk hGc
  have hGtd : HasFDerivAt Gt (De.symm : (F × F) →L[ℝ] (F × F)) (y, x) := by
    refine HasFDerivAt.of_local_left_inverse hGtc (by rw [hDeD]; exact hEtd) ?_
    filter_upwards [hO.mem_nhds hq] with q hq'
    simp only [hGt, hEt]
    rw [hEG q hq']
  set L : (F × F) →L[ℝ] (F × F) := (De.symm : (F × F) →L[ℝ] (F × F))
  have hDL : ∀ q, D (L q) = q := fun q => by
    rw [← hDeD]; simp [L]
  have hL1 : ∀ q, (L q).1 = q.1 := fun q => by
    have := congrArg Prod.fst (hDL q); simpa [hD] using this
  have hL2 : ∀ q, (J 1 (L q)).1 = q.2 := fun q => by
    have := congrArg Prod.snd (hDL q); simpa [hD] using this
  -- the Gauss lemma on `[0, s]`
  have hgs : ∀ s ∈ Icc (0:ℝ) 1, ∀ δ : F × F,
      ⟪(φ s (y, v)).2, (J s δ).1⟫_ℝ = ⟪v, δ.1⟫_ℝ + s * hamD n (y, v) δ := by
    intro s hs δ
    have := gauss hn hpos hs.1 hφ0 hφc
      (fun b t ht => hφd b t ⟨ht.1, lt_of_lt_of_le ht.2 hs.2⟩) hJ0 hJc
      (fun t ht => hJd t ⟨ht.1, lt_of_lt_of_le ht.2 hs.2⟩)
      (fun t ht => hJ t ⟨ht.1, ht.2.trans hs.2⟩)
      (fun t ht => hc1 t ⟨ht.1, ht.2.trans hs.2⟩) δ
    simpa using this
  refine ⟨L, hL1, hL2, fun s hs => ?_, fun s hs q => ?_⟩
  · have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := F) (F := F)).comp (y, x)
      ((hJ s hs).comp (y, x) hGtd)
    exact h
  · have e1 := hgs s hs (L q)
    have e2 := hgs 1 h01 (L q)
    rw [hL2, hL1] at e2
    rw [e1, hL1]
    have : hamD n (y, v) (L q) = ⟪(φ 1 (y, v)).2, q.2⟫_ℝ - ⟪v, q.1⟫_ℝ := by linarith
    rw [this]; ring

/-- **transversality**: if the end point variations are transverse
(`⟨p(0), ξ⟩ = 0`, `⟨p(1), u⟩ = 0`), the variation field is transverse along the whole ray -/
theorem variation_transverse {c : F × F → ℝ} {φ : ℝ → F × F → F × F}
    (hφ0 : ∀ b, φ 0 b = b) (hφc : ∀ b, Continuous fun t => φ t b)
    (hφd : ∀ b, ∀ t ∈ Ico (0:ℝ) 1,
      HasDerivWithinAt (fun t => φ t b) (rayVc n c (φ t b)) (Ici t) t)
    {O : Set (F × F)} (hO : IsOpen O) {G : F → F → F}
    (hEG : ∀ q ∈ O, (φ 1 (q.1, G q.1 q.2)).1 = q.2)
    {y x : F} (hq : (y, x) ∈ O) (hGc : ContinuousAt (fun q : F × F => G q.1 q.2) (y, x))
    (hc1 : ∀ t ∈ Icc (0:ℝ) 1, c =ᶠ[𝓝 (φ t (y, G y x))] fun _ => 1)
    {J : ℝ → (F × F) →L[ℝ] (F × F)} (hJ0 : J 0 = ContinuousLinearMap.id ℝ _)
    (hJc : Continuous J) (hJd : ∀ t ∈ Ico (0:ℝ) 1,
      HasDerivWithinAt J ((fderiv ℝ (rayVc n c) (φ t (y, G y x))).comp (J t)) (Ici t) t)
    (hJ : ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt (φ t) (J t) (y, G y x))
    (hinj : Function.Injective (fderiv ℝ (fun w => (φ 1 (y, w)).1) (G y x)))
    {ξ u : F} (hξ : ⟪G y x, ξ⟫_ℝ = 0) (hu : ⟪(φ 1 (y, G y x)).2, u⟫_ℝ = 0) :
    ∀ s ∈ Icc (0:ℝ) 1, ⟪(φ s (y, G y x)).2,
      fderiv ℝ (fun q : F × F => (φ s (q.1, G q.1 q.2)).1) (y, x) (ξ, u)⟫_ℝ = 0 := by
  obtain ⟨L, -, -, hd, hg⟩ := variation_field hn hpos hφ0 hφc hφd hO hEG hq hGc hc1 hJ0 hJc hJd
    hJ hinj
  intro s hs
  rw [(hd s hs).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
  rw [hg s hs (ξ, u), hξ, hu]; ring

end InverseProblemsLean.Travel
