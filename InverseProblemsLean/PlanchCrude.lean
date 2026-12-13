import InverseProblemsLean.PlanchVar

/-! # Plancherel in `e^{ikθ}` form and the crude terms `J₂–J₄`

`∫_ℝ |∫ e^{ikθ} G(θ) dθ|² dk = 2π ∫|G|²` for `G ∈ L¹∩L²`; if `G` vanishes outside an interval of
length `ℓ` and `|G| ≤ B`, this is `≤ 2π ℓ B²`. -/

open MeasureTheory Set FourierTransform
open scoped Real

namespace InverseProblemsLean.PlanchVar

theorem plancherel_exp {G : ℝ → ℂ} (h1 : Integrable G) (h2 : MemLp G 2) :
    ∫ k : ℝ, ‖∫ θ : ℝ, Complex.exp (Complex.I * k * θ) * G θ‖ ^ 2 = 2 * π * ∫ θ, ‖G θ‖ ^ 2 := by
  have hosc : ∀ k : ℝ, ∫ θ : ℝ, Complex.exp (Complex.I * k * θ) * G θ = 𝓕 G (-(2 * π)⁻¹ * k) := by
    intro k
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; funext θ
    rw [smul_eq_mul]; congr 2
    push_cast; field_simp
  simp_rw [hosc]
  rw [Measure.integral_comp_mul_left (fun ξ => ‖𝓕 G ξ‖ ^ 2) (-(2 * π)⁻¹),
    Plancherel.integral_norm_sq_fourier h1 h2, inv_neg, inv_inv, abs_neg,
    abs_of_pos (by positivity), smul_eq_mul]

theorem plancherel_exp_crude {G : ℝ → ℂ} {a ℓ B : ℝ} (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B)
    (hm : AEStronglyMeasurable G) (hsupp : ∀ θ, θ ∉ Icc a (a + ℓ) → G θ = 0)
    (hbd : ∀ θ, ‖G θ‖ ≤ B) :
    ∫ k : ℝ, ‖∫ θ : ℝ, Complex.exp (Complex.I * k * θ) * G θ‖ ^ 2 ≤ 2 * π * (ℓ * B ^ 2) := by
  have hind : G = (Icc a (a + ℓ)).indicator G := by
    funext θ; by_cases h : θ ∈ Icc a (a + ℓ)
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hsupp θ h]
  have hI : IntegrableOn G (Icc a (a + ℓ)) :=
    Measure.integrableOn_of_bounded (M := B) measure_Icc_lt_top.ne hm
      (Filter.Eventually.of_forall hbd)
  have h1 : Integrable G := by rw [hind]; exact (integrable_indicator_iff measurableSet_Icc).2 hI
  have h2 : MemLp G 2 := by
    rw [hind]
    exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2
      (MemLp.of_bound hm.restrict B (Filter.Eventually.of_forall hbd))
  rw [plancherel_exp h1 h2]
  gcongr
  rw [hind]
  have e : (fun θ => ‖(Icc a (a + ℓ)).indicator G θ‖ ^ 2) =
      (Icc a (a + ℓ)).indicator (fun θ => ‖G θ‖ ^ 2) := by
    funext θ; by_cases h : θ ∈ Icc a (a + ℓ) <;> simp [h]
  rw [e, integral_indicator measurableSet_Icc]
  calc ∫ θ in Icc a (a + ℓ), ‖G θ‖ ^ 2 ≤ ∫ θ in Icc a (a + ℓ), B ^ 2 := by
        refine setIntegral_mono_on ?_ (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
          fun θ _ => by gcongr; exact hbd θ
        exact (memLp_two_iff_integrable_sq_norm hm.restrict).1
          (MemLp.of_bound hm.restrict B (Filter.Eventually.of_forall hbd))
    _ = ℓ * B ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring_nf

end InverseProblemsLean.PlanchVar
