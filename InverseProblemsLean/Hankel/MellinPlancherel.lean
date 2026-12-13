import InverseProblemsLean.PlanchCrude
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Generic Mellin–Plancherel tools

* `integrable_tsum_of_summable` : a series of integrable functions with summable `L¹` norms
  has an integrable sum.
* `mellin_plancherel` : `∫_{(0,∞)} |H|² = (2π)⁻¹ ∫_ℝ |∫ e^{(1/2+iy)x} H(e^x) dx|² dy`.
* `integral_weight_rpow` : `∫_0^∞ |H(t^α)|² t^{α-1} dt = α⁻¹ ∫_0^∞ |H(v)|² dv`.
-/

open Complex MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Hankel

theorem integrable_tsum_of_summable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℂ} (hF : ∀ i, Integrable (F i) μ)
    (hs : Summable fun i => ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a => ∑' i, F i a) μ := by
  have hlin : ∀ i, ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := fun i =>
    (ofReal_integral_norm_eq_lintegral_eNorm (hF i)).symm
  have htot : ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (fun i => (hF i).1.aemeasurable.enorm)]
    simp_rw [hlin]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun a => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ a ∂μ, ∑' i, ‖F i a‖ₑ < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun i => (hF i).1.enorm) htot
  have hsum : ∀ᵐ a ∂μ, Summable fun i => ‖F i a‖ := by
    filter_upwards [hae] with a ha
    have : Summable fun i => ‖F i a‖₊ := ENNReal.tsum_coe_ne_top_iff_summable.1 ha.ne
    exact NNReal.summable_coe.2 this
  refine ⟨?_, ?_⟩
  · refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n a => ∑ i ∈ Finset.range n, F i a)
      (fun n => Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hF i).1) ?_
    filter_upwards [hsum] with a ha
    exact (ha.of_norm).hasSum.tendsto_sum_nat
  · rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.2 htot)
    filter_upwards [hsum] with a ha
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖∑' i, F i a‖ ≤ ENNReal.ofReal (∑' i, ‖F i a‖) :=
          ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm ha)
      _ = ∑' i, ‖F i a‖ₑ := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg _) ha]
          simp_rw [ofReal_norm]

theorem mellin_plancherel {H : ℝ → ℂ}
    (h1 : Integrable fun x : ℝ => cexp ((x : ℂ) / 2) * H (Real.exp x))
    (h2 : MemLp (fun x : ℝ => cexp ((x : ℂ) / 2) * H (Real.exp x)) 2) :
    ∫ v in Ioi (0 : ℝ), ‖H v‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖∫ x : ℝ, cexp ((1 / 2 + y * I) * x) * H (Real.exp x)‖ ^ 2 := by
  have hp := InverseProblemsLean.PlanchVar.plancherel_exp h1 h2
  have e1 : ∀ k : ℝ, ∫ θ : ℝ, cexp (I * k * θ) * (cexp ((θ : ℂ) / 2) * H (Real.exp θ)) =
      ∫ x : ℝ, cexp ((1 / 2 + k * I) * x) * H (Real.exp x) := by
    intro k
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  have e2 : ∀ θ : ℝ, ‖cexp ((θ : ℂ) / 2) * H (Real.exp θ)‖ ^ 2 =
      Real.exp θ • ‖H (Real.exp θ)‖ ^ 2 := by
    intro θ
    rw [norm_mul, mul_pow, smul_eq_mul]
    congr 1
    have : ((θ : ℂ) / 2) = ((θ / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hA : ∫ k : ℝ, ‖∫ θ : ℝ, cexp (I * k * θ) * (cexp ((θ : ℂ) / 2) * H (Real.exp θ))‖ ^ 2 =
      ∫ y : ℝ, ‖∫ x : ℝ, cexp ((1 / 2 + y * I) * x) * H (Real.exp x)‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun k => by simp only; rw [e1 k])
  have hB : ∫ θ : ℝ, ‖cexp ((θ : ℂ) / 2) * H (Real.exp θ)‖ ^ 2 = ∫ v in Ioi (0 : ℝ), ‖H v‖ ^ 2 := by
    rw [← integral_comp_exp (fun v => ‖H v‖ ^ 2)]
    exact integral_congr_ae (Eventually.of_forall fun θ => e2 θ)
  rw [hA, hB] at hp
  rw [hp, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem integral_weight_rpow {α : ℝ} (hα : 0 < α) (g : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), g (t ^ α) * t ^ (α - 1) = α⁻¹ * ∫ v in Ioi (0 : ℝ), g v := by
  rw [← integral_comp_rpow_Ioi_of_pos (g := g) hα]
  simp_rw [smul_eq_mul]
  rw [← integral_const_mul]
  congr 1; ext t
  field_simp
