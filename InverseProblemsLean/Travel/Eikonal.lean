import InverseProblemsLean.Travel.Gauss
import InverseProblemsLean.Travel.Calibration
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The travel time of a point source solves the eikonal equation; rays minimise travel time

Point source `x₀`, exponential map `E v = x(1; x₀, v)` (ray started with momentum `v`).
If `G` is a continuous local inverse of `E` on an open set `U` (with values in a set `W` of
non-zero momenta on which `dE` is injective and the cut-off is `≡ 1` along the rays), then
`Γ x = ‖G x‖ / n(x₀)` is differentiable on `U` with `∇Γ = (n(x₀)/‖v‖) p(1)` and `|∇Γ| = n`.
Consequently the ray from `x₀` to `E v` has travel time `‖v‖/n(x₀)` and no curve running
through `U` is faster.
-/

open Set Filter Topology InnerProductSpace
open scoped NNReal Gradient

namespace InverseProblemsLean.Travel

/-- a continuous right derivative is a derivative -/
lemma hasDerivAt_of_right {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f f' : ℝ → G} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) (hf' : Continuous f')
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t) :
    ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t := by
  set g : ℝ → G := fun t => f a + ∫ s in a..t, f' s with hg
  have hgd : ∀ t, HasDerivAt g (f' t) t := fun t =>
    ((hf'.integral_hasStrictDerivAt a t).hasDerivAt).const_add _
  have hfg := eq_of_has_deriv_right_eq hd (fun t _ => (hgd t).hasDerivWithinAt) hf
    (fun t _ => (hgd t).continuousAt.continuousWithinAt) (by simp [hg])
  intro t ht
  refine (hgd t).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using hfg s hs

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {n : F → ℝ} (hn : ContDiff ℝ 3 n) (hpos : ∀ x, 0 < n x)
include hn hpos

/-- **eikonal equation** for the travel time of a point source -/
theorem eikonal {c : F × F → ℝ} {φ : ℝ → F × F → F × F}
    (hφ0 : ∀ b, φ 0 b = b) (hφc : ∀ b, Continuous fun t => φ t b)
    (hφd : ∀ b, ∀ t ∈ Ico (0:ℝ) 1,
      HasDerivWithinAt (fun t => φ t b) (rayVc n c (φ t b)) (Ici t) t)
    (hφJ : ∀ b, ∃ J : ℝ → (F × F) →L[ℝ] (F × F), J 0 = ContinuousLinearMap.id ℝ _ ∧
      Continuous J ∧ (∀ t ∈ Ico (0:ℝ) 1,
        HasDerivWithinAt J ((fderiv ℝ (rayVc n c) (φ t b)).comp (J t)) (Ici t) t) ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt (φ t) (J t) b)
    (x₀ : F) {W U : Set F} (hU : IsOpen U) {G : F → F}
    (hW0 : ∀ v ∈ W, v ≠ 0)
    (hc1 : ∀ v ∈ W, ∀ t ∈ Icc (0:ℝ) 1, c =ᶠ[𝓝 (φ t (x₀, v))] fun _ => 1)
    (hinj : ∀ v ∈ W, Function.Injective (fderiv ℝ (fun w => (φ 1 (x₀, w)).1) v))
    (hGW : ∀ x ∈ U, G x ∈ W) (hEG : ∀ x ∈ U, (φ 1 (x₀, G x)).1 = x)
    (hGc : ∀ x ∈ U, ContinuousAt G x) :
    ∀ x ∈ U, HasFDerivAt (fun y => (n x₀)⁻¹ * ‖G y‖)
        ((n x₀ / ‖G x‖) • innerSL ℝ (φ 1 (x₀, G x)).2) x ∧
      ‖(n x₀ / ‖G x‖) • innerSL ℝ (φ 1 (x₀, G x)).2‖ = n x := by
  intro x hx
  set v := G x with hv
  have hvW : v ∈ W := hGW x hx
  have hv0 : v ≠ 0 := hW0 v hvW
  have hn0 := hpos x₀
  obtain ⟨J, hJ0, hJc, hJd, hJ⟩ := hφJ (x₀, v)
  set E : F → F := fun w => (φ 1 (x₀, w)).1 with hE
  set L : F →L[ℝ] F := ((ContinuousLinearMap.fst ℝ F F).comp (J 1)).comp
    (ContinuousLinearMap.inr ℝ F F) with hL
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hEd : HasFDerivAt E L v :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := F) (F := F)).comp v
      ((hJ 1 h01).comp v (hasFDerivAt_prodMk_right x₀ v))
  have hLinj : Function.Injective L := by
    have := hinj v hvW
    rwa [hEd.fderiv] at this
  set Le : F ≃L[ℝ] F :=
    (LinearEquiv.ofInjectiveEndo (L : F →ₗ[ℝ] F) hLinj).toContinuousLinearEquiv with hLe
  have hLeL : (Le : F →L[ℝ] F) = L := by ext; rfl
  have hEd' : HasFDerivAt E (Le : F →L[ℝ] F) (G x) := by rw [hLeL]; exact hEd
  have hGd : HasFDerivAt G (Le.symm : F →L[ℝ] F) x :=
    HasFDerivAt.of_local_left_inverse (hGc x hx) hEd'
      (by filter_upwards [hU.mem_nhds hx] with y hy using hEG y hy)
  -- the norm
  have hsq := hGd.norm_sq
  have hnv : ‖G x‖ ^ 2 ≠ 0 := by rw [← hv]; positivity
  have hsqrt := hsq.sqrt hnv
  have hnorm : (fun y => √(‖G y‖ ^ 2)) = fun y => ‖G y‖ := by
    funext y; exact Real.sqrt_sq (norm_nonneg _)
  rw [hnorm] at hsqrt
  have hΓ := hsqrt.const_mul (n x₀)⁻¹
  -- the Gauss lemma identifies the derivative
  set P := (φ 1 (x₀, v)).2 with hP
  have hgauss : ∀ u, ⟪P, L u⟫_ℝ = ⟪v, u⟫_ℝ / n x₀ ^ 2 := by
    intro u
    have := gauss hn hpos zero_le_one hφ0 hφc hφd hJ0 hJc hJd hJ (hc1 v hvW) (0, u)
    simp only [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.coe_fst', inner_zero_right, zero_add, one_mul] at this ⊢
    rw [this]
    unfold hamD
    simp
  have hD : (n x₀)⁻¹ • ((1 / (2 * √(‖G x‖ ^ 2))) •
      (2 • (innerSL ℝ (G x)).comp (Le.symm : F →L[ℝ] F))) =
      (n x₀ / ‖G x‖) • innerSL ℝ P := by
    ext η
    obtain ⟨u, rfl⟩ : ∃ u, Le u = η := ⟨Le.symm η, by simp⟩
    have hLu : (Le u : F) = L u := by rw [← hLeL]; rfl
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, innerSL_apply_apply,
      smul_eq_mul, nsmul_eq_mul]
    rw [hLu, hgauss u, Real.sqrt_sq (norm_nonneg _), ← hv]
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [← hD]; exact hΓ
  · -- conservation of `H` gives `‖P‖ = n x ‖v‖ / n x₀`
    have hcons := ham_const hn hpos c (γ := fun t => φ t (x₀, v)) (hφc _).continuousOn
      (hφd _) 1 h01
    simp only [hφ0] at hcons
    have hx' : (φ 1 (x₀, v)).1 = x := hEG x hx
    unfold ham at hcons
    rw [hx'] at hcons
    have hnx := hpos x
    have hPn : ‖P‖ = n x * ‖v‖ / n x₀ := by
      have h2 : ‖P‖ ^ 2 = (n x * ‖v‖ / n x₀) ^ 2 := by
        rw [hP]
        field_simp at hcons ⊢
        linear_combination hcons
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
    rw [norm_smul, innerSL_apply_norm, hPn, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    field_simp

omit [FiniteDimensional ℝ F] in
lemma norm_p_of_ham {z w : F × F} (h : ham n z = ham n w) :
    ‖z.2‖ = n z.1 * ‖w.2‖ / n w.1 := by
  unfold ham at h
  have h1 := hpos z.1
  have h2 := hpos w.1
  have hsq : ‖z.2‖ ^ 2 = (n z.1 * ‖w.2‖ / n w.1) ^ 2 := by
    field_simp at h ⊢
    linear_combination h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- **Rays minimise travel time.**  The ray from the point source `x₀` with initial momentum
`v` has travel time `‖v‖/n(x₀)`, and every curve from `x₀` to its end point running through
`U` takes at least as long. -/
theorem ray_min {c : F × F → ℝ} {φ : ℝ → F × F → F × F}
    (hφ0 : ∀ b, φ 0 b = b) (hφc : ∀ b, Continuous fun t => φ t b)
    (hφd : ∀ b, ∀ t ∈ Ico (0:ℝ) 1,
      HasDerivWithinAt (fun t => φ t b) (rayVc n c (φ t b)) (Ici t) t)
    (hφJ : ∀ b, ∃ J : ℝ → (F × F) →L[ℝ] (F × F), J 0 = ContinuousLinearMap.id ℝ _ ∧
      Continuous J ∧ (∀ t ∈ Ico (0:ℝ) 1,
        HasDerivWithinAt J ((fderiv ℝ (rayVc n c) (φ t b)).comp (J t)) (Ici t) t) ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt (φ t) (J t) b)
    (x₀ : F) {W U : Set F} (hU : IsOpen U) {G : F → F}
    (hW0 : ∀ v ∈ W, v ≠ 0)
    (hc1 : ∀ v ∈ W, ∀ t ∈ Icc (0:ℝ) 1, c =ᶠ[𝓝 (φ t (x₀, v))] fun _ => 1)
    (hinj : ∀ v ∈ W, Function.Injective (fderiv ℝ (fun w => (φ 1 (x₀, w)).1) v))
    (hGW : ∀ x ∈ U, G x ∈ W) (hEG : ∀ x ∈ U, (φ 1 (x₀, G x)).1 = x)
    (hGc : ContinuousOn G (insert x₀ U)) (hG0 : G x₀ = 0)
    {v : F} (hv : v ∈ W) (hvU : (φ 1 (x₀, v)).1 ∈ U) (hGv : G (φ 1 (x₀, v)).1 = v) :
    let r := fun s => (φ s (x₀, v)).1
    let r' := fun s => (rayV n (φ s (x₀, v))).1
    r 0 = x₀ ∧ (∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt r (r' s) s) ∧ len n r r' = ‖v‖ / n x₀ ∧
    ∀ {d d' : ℝ → F}, Continuous d → Continuous d' →
      (∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt d (d' s) s) → (∀ s ∈ Ioo (0:ℝ) 1, d s ∈ U) →
      d 0 = x₀ → d 1 = r 1 → len n r r' ≤ len n d d' := by
  intro r r'
  have hcont_n : Continuous n := hn.continuous
  have hr'c : Continuous r' :=
    continuous_fst.comp ((contDiff_rayV hn hpos).continuous.comp (hφc _))
  -- the ray is a `C¹` curve with velocity `r'`
  have hrd : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt r (r' s) s := by
    refine hasDerivAt_of_right (continuous_fst.comp (hφc _)).continuousOn hr'c ?_
    intro t ht
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := F) (F := F)).comp_hasDerivWithinAt t
      (hφd (x₀, v) t ht)
    have hct : c (φ t (x₀, v)) = 1 := (hc1 v hv t (Ico_subset_Icc_self ht)).self_of_nhds
    refine h1.congr_deriv ?_
    simp [rayVc, hct, r']
  -- its length
  have hlen : len n r r' = ‖v‖ / n x₀ := by
    unfold len
    have : EqOn (fun s => n (r s) * ‖r' s‖) (fun _ => ‖v‖ / n x₀) (uIcc 0 1) := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      have hcons := ham_const hn hpos c (γ := fun t => φ t (x₀, v)) (hφc _).continuousOn
        (hφd _) s hs
      simp only [hφ0] at hcons
      have hp := norm_p_of_ham hn hpos hcons
      have := hpos (φ s (x₀, v)).1
      have := hpos x₀
      simp only [r, r', rayV, norm_smul, Real.norm_eq_abs]
      rw [hp, abs_of_nonneg (by positivity)]
      field_simp
    rw [intervalIntegral.integral_congr this]
    simp
  refine ⟨by simp [r, hφ0], hrd, hlen, ?_⟩
  intro d d' hd hd' hdd hdU hd0 hd1
  have hE := eikonal hn hpos hφ0 hφc hφd hφJ x₀ hU hW0 hc1 hinj hGW hEG
    (fun x hx => hGc.continuousAt (by
      exact mem_nhds_iff.mpr ⟨U, subset_insert _ _, hU, hx⟩))
  have hcal := calib_le (Γ := fun y => (n x₀)⁻¹ * ‖G y‖) (n := n)
    (DΓ := fun x => (n x₀ / ‖G x‖) • innerSL ℝ (φ 1 (x₀, G x)).2) (U := U)
    (fun x hx => (hE x hx).1) (fun x hx => (hE x hx).2.le) hcont_n hd hd' hdd hdU (by
      refine (continuous_const.mul continuous_norm).comp_continuousOn
        (hGc.comp hd.continuousOn ?_)
      intro s hs
      rcases eq_or_lt_of_le hs.1 with h0 | h0
      · rw [← h0, hd0]; exact mem_insert _ _
      rcases eq_or_lt_of_le hs.2 with h1 | h1
      · rw [h1, hd1]; exact mem_insert_of_mem _ hvU
      exact mem_insert_of_mem _ (hdU s ⟨h0, h1⟩))
  simp only [hd0, hd1, hG0, norm_zero, mul_zero, sub_zero, r, hGv] at hcal
  rw [hlen]
  have := hpos x₀
  calc ‖v‖ / n x₀ = (n x₀)⁻¹ * ‖v‖ := by field_simp
    _ ≤ _ := hcal

end InverseProblemsLean.Travel
