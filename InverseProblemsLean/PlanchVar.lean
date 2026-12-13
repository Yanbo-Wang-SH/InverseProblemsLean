import InverseProblemsLean.PlancherelL1L2
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # the principal (change-of-variables) term

If `φ' ≥ m > 0` on `(a,b)` and `g ∈ L¹ ∩ L²(a,b)`, then
`∫_ℝ |∫_a^b g(s) e^{ikφ(s)} ds|² dk ≤ (2π/m) ∫_a^b |g|²`.
Proof: substitute `θ = φ(s)` and apply Plancherel.  -/

open MeasureTheory Set FourierTransform
open scoped Real

namespace InverseProblemsLean.PlanchVar

theorem planch_var {a b m : ℝ} (hm : 0 < m) {φ φ' : ℝ → ℝ}
    (hφ : ∀ s ∈ Ioo a b, HasDerivAt φ (φ' s) s) (hm' : ∀ s ∈ Ioo a b, m ≤ φ' s)
    {g : ℝ → ℂ} (hg1 : IntegrableOn g (Ioo a b))
    (hg2 : IntegrableOn (fun s => ‖g s‖ ^ 2) (Ioo a b)) :
    ∫ k : ℝ, ‖∫ s in Ioo a b, g s * Complex.exp (Complex.I * k * φ s)‖ ^ 2 ≤
      2 * π / m * ∫ s in Ioo a b, ‖g s‖ ^ 2 := by
  set S := Ioo a b
  have hpos : ∀ s ∈ S, 0 < φ' s := fun s hs => lt_of_lt_of_le hm (hm' s hs)
  have hmono : StrictMonoOn φ S := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo a b)
    · exact fun s hs => (hφ s hs).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      intro s hs; rw [(hφ s hs).deriv]; exact hpos s hs
  have hinj : InjOn φ S := hmono.injOn
  have hφW : ∀ s ∈ S, HasDerivWithinAt φ (φ' s) S s := fun s hs => (hφ s hs).hasDerivWithinAt
  have hSm : MeasurableSet (φ '' S) := measurableSet_Ioo.image_of_monotoneOn hmono.monotoneOn
  set ψ := Function.invFunOn φ S
  have hψ : ∀ s ∈ S, ψ (φ s) = s := fun s hs => hinj.leftInvOn_invFunOn hs
  set G0 : ℝ → ℂ := fun θ => g (ψ θ) / ((φ' (ψ θ) : ℝ) : ℂ)
  set G : ℝ → ℂ := (φ '' S).indicator G0
  -- pull-back identities
  have hpull : ∀ s ∈ S, |φ' s| • G0 (φ s) = g s := by
    intro s hs
    have h0 : φ' s ≠ 0 := (hpos s hs).ne'
    simp only [G0, hψ s hs, abs_of_pos (hpos s hs), Complex.real_smul]
    field_simp
  -- integrability of G
  have hG0int : IntegrableOn G0 (φ '' S) := by
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hφW hinj]
    exact hg1.congr_fun (fun s hs => (hpull s hs).symm) measurableSet_Ioo
  have hGint : Integrable G := (integrable_indicator_iff hSm).2 hG0int
  -- the pulled-back square
  have hsqpull : ∀ s ∈ S, |φ' s| • ‖G0 (φ s)‖ ^ 2 = ‖g s‖ ^ 2 / deriv φ s := by
    intro s hs
    have h0 : φ' s ≠ 0 := (hpos s hs).ne'
    rw [(hφ s hs).deriv]
    simp only [G0, hψ s hs, abs_of_pos (hpos s hs), smul_eq_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (hpos s hs).le]
    field_simp
  have hgd : IntegrableOn (fun s => ‖g s‖ ^ 2 / deriv φ s) S := by
    have hmeas : AEStronglyMeasurable (fun s => ‖g s‖ ^ 2 / deriv φ s) (volume.restrict S) := by
      have := hg2.aestronglyMeasurable.mul (measurable_deriv φ).inv.aestronglyMeasurable
      refine this.congr (Filter.Eventually.of_forall fun s => ?_)
      simp [div_eq_mul_inv]
    refine (hg2.const_mul (1 / m)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [(hφ s hs).deriv, Real.norm_eq_abs, abs_of_nonneg (by have := hpos s hs; positivity)]
    calc ‖g s‖ ^ 2 / φ' s ≤ ‖g s‖ ^ 2 / m :=
          div_le_div_of_nonneg_left (by positivity) hm (hm' s hs)
      _ = 1 / m * ‖g s‖ ^ 2 := by ring
  have hG0sq : IntegrableOn (fun θ => ‖G0 θ‖ ^ 2) (φ '' S) := by
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hφW hinj]
    exact hgd.congr_fun (fun s hs => (hsqpull s hs).symm) measurableSet_Ioo
  have hGsq_eq : (fun θ => ‖G θ‖ ^ 2) = (φ '' S).indicator (fun θ => ‖G0 θ‖ ^ 2) := by
    funext θ
    by_cases h : θ ∈ φ '' S
    · simp [G, indicator_of_mem h]
    · simp [G, indicator_of_notMem h]
  have hGmem : MemLp G 2 := by
    rw [memLp_two_iff_integrable_sq_norm hGint.aestronglyMeasurable, hGsq_eq]
    exact (integrable_indicator_iff hSm).2 hG0sq
  have hpl := Plancherel.integral_norm_sq_fourier hGint hGmem
  -- the oscillatory integral as a Fourier transform
  have hosc : ∀ k : ℝ, ∫ s in S, g s * Complex.exp (Complex.I * k * φ s) =
      𝓕 G (-(2 * π)⁻¹ * k) := by
    intro k
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h1 : ∫ s in S, g s * Complex.exp (Complex.I * k * φ s) =
        ∫ θ in φ '' S, G0 θ * Complex.exp (Complex.I * k * θ) := by
      rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφW hinj]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      rw [← hpull s hs]
      simp only [Complex.real_smul]
      ring
    rw [h1, ← integral_indicator hSm]
    congr 1; funext θ
    by_cases h : θ ∈ φ '' S
    · rw [indicator_of_mem h]
      simp only [G, indicator_of_mem h, smul_eq_mul]
      rw [mul_comm]; congr 1; congr 1
      push_cast; field_simp
    · rw [indicator_of_notMem h]; simp [G, indicator_of_notMem h]
  simp_rw [hosc]
  rw [Measure.integral_comp_mul_left (fun ξ => ‖𝓕 G ξ‖ ^ 2) (-(2 * π)⁻¹), hpl]
  have hGval : ∫ θ, ‖G θ‖ ^ 2 = ∫ s in S, ‖g s‖ ^ 2 / deriv φ s := by
    rw [hGsq_eq, integral_indicator hSm,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφW hinj]
    exact setIntegral_congr_fun measurableSet_Ioo hsqpull
  rw [hGval]
  have hle : ∫ s in S, ‖g s‖ ^ 2 / deriv φ s ≤ ∫ s in S, (1 / m) * ‖g s‖ ^ 2 := by
    refine setIntegral_mono_on hgd (hg2.const_mul _) measurableSet_Ioo fun s hs => ?_
    rw [(hφ s hs).deriv]
    calc ‖g s‖ ^ 2 / φ' s ≤ ‖g s‖ ^ 2 / m :=
          div_le_div_of_nonneg_left (by positivity) hm (hm' s hs)
      _ = 1 / m * ‖g s‖ ^ 2 := by ring
  rw [integral_const_mul] at hle
  have h2pi : |(-(2 * π)⁻¹)⁻¹| = 2 * π := by
    rw [inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity)]
  rw [h2pi, smul_eq_mul]
  calc 2 * π * ∫ s in S, ‖g s‖ ^ 2 / deriv φ s ≤ 2 * π * (1 / m * ∫ s in S, ‖g s‖ ^ 2) := by
        gcongr
    _ = _ := by ring

end InverseProblemsLean.PlanchVar
