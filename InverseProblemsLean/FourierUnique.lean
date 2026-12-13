import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Fourier uniqueness for integrable functions on ℝ

An integrable `f : ℝ → ℂ` whose Fourier transform vanishes identically is zero a.e.
In particular, a compactly supported `G` with `Ĝ ≡ 0` vanishes. -/

open MeasureTheory FourierTransform SchwartzMap
open scoped ContDiff

namespace InverseProblemsLean.FourierUnique

theorem ae_zero_of_fourier_zero {f : ℝ → ℂ} (hf : Integrable f)
    (h0 : ∀ ξ, 𝓕 f ξ = 0) : ∀ᵐ x, f x = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg hgc
  let gc : ℝ → ℂ := fun x => (g x : ℂ)
  have hgc' : HasCompactSupport gc := hgc.comp_left Complex.ofReal_zero
  have hgd : ContDiff ℝ ∞ gc := Complex.ofRealCLM.contDiff.comp hg
  let φ : 𝓢(ℝ, ℂ) := hgc'.toSchwartzMap hgd
  let ψ : 𝓢(ℝ, ℂ) := 𝓕⁻ φ
  have hψ : 𝓕 (ψ : ℝ → ℂ) = gc := by
    rw [← fourier_coe]
    have : 𝓕 (𝓕⁻ φ : 𝓢(ℝ, ℂ)) = φ := FourierTransform.fourier_fourierInv_eq φ
    rw [this]; rfl
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      (μ := volume) (ν := volume) Real.continuous_fourierChar continuous_inner
      ψ.integrable hf
  have e1 : (∫ x, g x • f x) = ∫ ξ, (VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ)
      (ψ : ℝ → ℂ) ξ) • f ξ := by
    have : VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) (ψ : ℝ → ℂ) = gc := hψ
    rw [this]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      show (g x : ℂ) * f x = (g x : ℂ) • f x
      rfl)
  rw [e1, key]
  have hz : ∀ x, VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) f x = 0 := h0
  simp [hz]

end InverseProblemsLean.FourierUnique
