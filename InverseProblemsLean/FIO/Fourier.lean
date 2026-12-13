import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.Inversion

/-!
# Fourier transform with the convention `f̂(ξ) = ∫ e^{-i⟨y,ξ⟩} f(y) dy`

`fhat_eq`: relation to Mathlib's `𝓕` (with `e^{-2πi⟨y,w⟩}`); `fhat_decay`: rapid decay for
`f ∈ C_c^∞`; `fhat_inversion`: `f(x) = (2π)^{-m} ∫ e^{i⟨x,ξ⟩} f̂(ξ) dξ`.
-/

open MeasureTheory Complex SchwartzMap FourierTransform
open scoped Real InnerProductSpace ContDiff

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `f̂(ξ) = ∫ e^{-i⟨y,ξ⟩} f(y) dy` -/
noncomputable def fhat (f : E → ℂ) (ξ : E) : ℂ := ∫ y, cexp (-(I * ⟪y, ξ⟫_ℝ)) * f y

lemma fourierChar_inner (y w : E) (s : ℝ) :
    ((𝐞 (s * ⟪y, w⟫_ℝ) : Circle) : ℂ) = cexp (I * ((2 * π * s) * ⟪y, w⟫_ℝ)) := by
  rw [Real.fourierChar_apply]; congr 1; push_cast; ring

lemma fhat_eq (f : E → ℂ) (ξ : E) : fhat f ξ = 𝓕 f ((2 * π)⁻¹ • ξ) := by
  rw [Real.fourier_eq, fhat]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  rw [inner_smul_right, show -((2 * π)⁻¹ * ⟪y, ξ⟫_ℝ) = (-(2 * π)⁻¹) * ⟪y, ξ⟫_ℝ by ring,
    fourierChar_inner]
  congr 1; congr 1
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast; field_simp

/-- the Schwartz function of a `C_c^∞` function -/
noncomputable def toS {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : 𝓢(E, ℂ) :=
  hs.toSchwartzMap hf

/-- **rapid decay of `f̂`** for `f ∈ C_c^∞` -/
theorem fhat_decay {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ξ, ‖fhat f ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-(N : ℝ)) := by
  set g : 𝓢(E, ℂ) := 𝓕 (toS hf hs)
  have hg : ∀ w, g w = 𝓕 f w := fun w => by
    simp only [g, fourier_coe]; rfl
  obtain ⟨C, hC⟩ : ∃ C, ∀ w, (1 + ‖w‖) ^ N * ‖g w‖ ≤ C := by
    refine ⟨2 ^ N * ((Finset.Iic (N, 0)).sup fun m => SchwartzMap.seminorm ℂ m.1 m.2) g, fun w => ?_⟩
    have := one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0)) (k := N) (n := 0) le_rfl le_rfl g w
    rwa [norm_iteratedFDeriv_zero] at this
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  set c := max 1 (2 * π)
  refine ⟨C * c ^ N, by positivity, fun ξ => ?_⟩
  rw [fhat_eq, ← hg]
  set w := (2 * π)⁻¹ • ξ
  have hw : ‖ξ‖ = 2 * π * ‖w‖ := by
    simp only [w, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
    field_simp
  have h1 : 1 + ‖ξ‖ ≤ c * (1 + ‖w‖) := by
    rw [hw]; have := norm_nonneg w
    nlinarith [le_max_left 1 (2 * π), le_max_right 1 (2 * π)]
  have hpos : 0 < 1 + ‖w‖ := by positivity
  have hp : (1 + ‖ξ‖) ^ (-(N : ℝ)) * c ^ N ≥ (1 + ‖w‖) ^ (-(N : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hpos.le, Real.rpow_natCast, Real.rpow_natCast]
    rw [ge_iff_le, inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) = (1 + ‖ξ‖) ^ N * ((1 + ‖ξ‖) ^ N)⁻¹ := by field_simp
      _ ≤ (c * (1 + ‖w‖)) ^ N * ((1 + ‖ξ‖) ^ N)⁻¹ := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have hgw : ‖g w‖ ≤ C * (1 + ‖w‖) ^ (-(N : ℝ)) := by
    rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith [hC w]
  calc ‖g w‖ ≤ C * (1 + ‖w‖) ^ (-(N : ℝ)) := hgw
    _ ≤ C * ((1 + ‖ξ‖) ^ (-(N : ℝ)) * c ^ N) := mul_le_mul_of_nonneg_left hp hC0
    _ = _ := by ring

lemma fourier_integrable {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Integrable (𝓕 f) := by
  have : (𝓕 f) = ⇑((𝓕 (toS hf hs)) : 𝓢(E, ℂ)) := by rw [fourier_coe]; rfl
  rw [this]; exact SchwartzMap.integrable _

/-- **Fourier inversion**: `∫ e^{i⟨x,ξ⟩} f̂(ξ) dξ = (2π)^m f(x)` -/
theorem fhat_inversion {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (x : E) :
    ∫ ξ, cexp (I * ⟪x, ξ⟫_ℝ) * fhat f ξ = (2 * π) ^ Module.finrank ℝ E * f x := by
  have hinv := Continuous.fourierInv_fourier_eq hf.continuous (hf.continuous.integrable_of_hasCompactSupport hs)
    (fourier_integrable hf hs)
  have hx := congrFun hinv x
  rw [Real.fourierInv_eq] at hx
  set h : E → ℂ := fun ξ => cexp (I * ⟪x, ξ⟫_ℝ) * fhat f ξ
  have hsub := MeasureTheory.Measure.integral_comp_smul (μ := volume) h (2 * π)
  have hR : (2 * π : ℝ) ≠ 0 := by positivity
  have hpt : ∀ w : E, h ((2 * π) • w) = 𝐞 ⟪w, x⟫_ℝ • 𝓕 f w := fun w => by
    simp only [h, fhat_eq, smul_smul, inv_mul_cancel₀ hR, one_smul, Circle.smul_def, smul_eq_mul]
    congr 1
    rw [Real.fourierChar_apply, inner_smul_right, real_inner_comm]
    congr 1; push_cast; ring
  simp_rw [hpt] at hsub
  rw [hx] at hsub
  have hpow : |((2 * π) ^ Module.finrank ℝ E)⁻¹| = ((2 * π) ^ Module.finrank ℝ E)⁻¹ :=
    abs_of_pos (by positivity)
  rw [hpow] at hsub
  have hne : ((2 * π : ℝ) ^ Module.finrank ℝ E) ≠ 0 := by positivity
  have : ∫ ξ, h ξ = ((2 * π : ℝ) ^ Module.finrank ℝ E : ℝ) • f x := by
    rw [hsub, smul_smul, mul_inv_cancel₀ hne, one_smul]
  simp only [h] at this
  rw [this, Complex.real_smul]; push_cast; ring

end InverseProblemsLean.FIO
