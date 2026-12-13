import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Plancherel for `L¹ ∩ L²` functions on `ℝ`

For `G ∈ L¹ ∩ L²`, the `L²`-Fourier transform agrees a.e. with the Fourier integral, hence
`∫ |Ĝ|² = ∫ |G|²`. -/

open MeasureTheory FourierTransform SchwartzMap
open scoped ContDiff ComplexInnerProductSpace

namespace InverseProblemsLean.Plancherel

lemma self_adjoint {φ G : ℝ → ℂ} (hφ : Integrable φ) (hG : Integrable G) :
    ∫ x, 𝓕 φ x • G x = ∫ ξ, φ ξ • 𝓕 G ξ := by
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      (μ := volume) (ν := volume) Real.continuous_fourierChar continuous_inner hφ hG
  have e : ∀ x, VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ).flip G x = 𝓕 G x := by
    intro x
    show _ = VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) G x
    unfold VectorFourier.fourierIntegral
    congr 1; ext v
    simp [real_inner_comm]
  simp only [e] at key
  exact key

/-- The `L²` Fourier transform of an `L¹ ∩ L²` function is its Fourier integral. -/
theorem fourier_toLp_ae_eq {G : ℝ → ℂ} (h1 : Integrable G) (h2 : MemLp G 2) :
    ⇑(𝓕 (h2.toLp G) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 G := by
  set g : Lp ℂ 2 (volume : Measure ℝ) := h2.toLp G
  have hcont : Continuous (𝓕 G) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h1
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 g : Lp ℂ 2 (volume : Measure ℝ))).locallyIntegrable (by norm_num)) hcont.locallyIntegrable
  intro φ0 hφ0 hφc
  let gc : ℝ → ℂ := fun x => (φ0 x : ℂ)
  have hgc' : HasCompactSupport gc := hφc.comp_left Complex.ofReal_zero
  have hgd : ContDiff ℝ ∞ gc := Complex.ofRealCLM.contDiff.comp hφ0
  let φ : 𝓢(ℝ, ℂ) := hgc'.toSchwartzMap hgd
  have hφe : ∀ x, φ x = (φ0 x : ℂ) := fun x => rfl
  have lhs : ∫ x, φ0 x • (⇑(𝓕 g : Lp ℂ 2 (volume : Measure ℝ))) x = (Lp.toTemperedDistribution (𝓕 g : Lp ℂ 2 (volume : Measure ℝ))) φ := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show φ0 x • _ = φ x • _
    rw [hφe, Complex.coe_smul]
  rw [lhs, ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply]
  have h3 : ∫ x, (𝓕 φ) x • (g : ℝ → ℂ) x = ∫ x, (𝓕 (φ : ℝ → ℂ)) x • G x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx, fourier_coe]
  rw [h3, self_adjoint φ.integrable h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show φ x • _ = φ0 x • _
  rw [hφe, Complex.coe_smul]

lemma L2_norm_sq_eq (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ x, ‖(f : ℝ → ℂ) x‖ ^ 2 := by
  have h := @norm_sq_eq_re_inner ℂ _ _ _ _ f
  rw [h, MeasureTheory.L2.inner_def]
  rw [← integral_re (L2.integrable_inner f f)]
  congr 1; ext x
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- **Plancherel** for `G ∈ L¹ ∩ L²`: `∫ |Ĝ|² = ∫ |G|²`. -/
theorem integral_norm_sq_fourier {G : ℝ → ℂ} (h1 : Integrable G) (h2 : MemLp G 2) :
    ∫ ξ, ‖𝓕 G ξ‖ ^ 2 = ∫ x, ‖G x‖ ^ 2 := by
  have hn := Lp.norm_fourier_eq (h2.toLp G : Lp ℂ 2 (volume : Measure ℝ))
  have e1 := L2_norm_sq_eq (𝓕 (h2.toLp G : Lp ℂ 2 (volume : Measure ℝ)))
  have e2 := L2_norm_sq_eq (h2.toLp G)
  rw [hn, e2] at e1
  rw [integral_congr_ae ((h2.coeFn_toLp).mono fun x hx => by rw [hx])] at e1
  rw [e1]
  exact integral_congr_ae ((fourier_toLp_ae_eq h1 h2).mono fun x hx => by simp only [hx])

end InverseProblemsLean.Plancherel
