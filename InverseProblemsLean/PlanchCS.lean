import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Weighted Cauchy–Schwarz + Tonelli for oscillatory integrals (generic)

`∫_k |∫_S f(s) F(s,k) ds|² dk ≤ (∫_S |f|)² · sup_s ∫_k |F(s,k)|² dk`.
 -/

open MeasureTheory Set
open scoped ENNReal

namespace InverseProblemsLean.PlanchCS

/-- Cauchy–Schwarz with weight: `(∫ w h)² ≤ (∫ w)(∫ w h²)`. -/
lemma lintegral_cs {α : Type*} [MeasurableSpace α] (μ : Measure α) {w h : α → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hh : AEMeasurable h μ) :
    (∫⁻ a, w a * h a ∂μ) ^ 2 ≤ (∫⁻ a, w a ∂μ) * ∫⁻ a, w a * h a ^ 2 ∂μ := by
  set u : α → ℝ≥0∞ := fun a => w a ^ (1 / 2 : ℝ)
  have hu2 : ∀ a, u a ^ (2 : ℝ) = w a := fun a => by
    simp only [u, ← ENNReal.rpow_mul]; norm_num
  have huu : ∀ a, u a * u a = w a := fun a => by
    calc u a * u a = u a ^ 2 := (sq _).symm
      _ = u a ^ ((2 : ℕ) : ℝ) := (ENNReal.rpow_natCast _ _).symm
      _ = w a := by rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hu2]
  have hum : AEMeasurable u μ := hw.pow_const _
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hum (hum.mul hh)
  have e1 : ∫⁻ a, (u * (u * h)) a ∂μ = ∫⁻ a, w a * h a ∂μ :=
    lintegral_congr fun a => by simp only [Pi.mul_apply]; rw [← mul_assoc, huu]
  have e2 : ∫⁻ a, (u * h) a ^ (2 : ℝ) ∂μ = ∫⁻ a, w a * h a ^ 2 ∂μ := lintegral_congr fun a => by
    rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hu2, ← ENNReal.rpow_natCast]; norm_num
  have e3 : ∫⁻ a, u a ^ (2 : ℝ) ∂μ = ∫⁻ a, w a ∂μ := lintegral_congr fun a => hu2 a
  rw [e1, e3, e2] at h1
  calc (∫⁻ a, w a * h a ∂μ) ^ 2
      ≤ ((∫⁻ a, w a ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, w a * h a ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = (∫⁻ a, w a ∂μ) * ∫⁻ a, w a * h a ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- **Generic bound**: `∫⁻_k |∫_S f(s) F(s,k) ds|² ≤ (∫_S |f|)² B` when `∫⁻_k |F(s,k)|² ≤ B` on `S`. -/
theorem cs_planch {S : Set ℝ} {f : ℝ → ℂ} (hf : IntegrableOn f S) {F : ℝ → ℝ → ℂ}
    (hF : Measurable (Function.uncurry F)) {B : ℝ}
    (hB : ∀ s ∈ S, ∫⁻ k, ‖F s k‖ₑ ^ 2 ≤ ENNReal.ofReal B) (hS : MeasurableSet S) :
    ∫⁻ k, ‖∫ s in S, f s * F s k‖ₑ ^ 2 ≤ ENNReal.ofReal ((∫ s in S, ‖f s‖) ^ 2 * B) := by
  set μ := volume.restrict S
  set w : ℝ → ℝ≥0∞ := fun s => ‖f s‖ₑ
  have hw : AEMeasurable w μ := hf.aemeasurable.enorm
  have hFk : ∀ k, Measurable fun s => ‖F s k‖ₑ := fun k =>
    (hF.comp (measurable_id.prodMk measurable_const)).enorm
  have hW : ∫⁻ s, w s ∂μ ≠ ∞ := hf.2.ne
  -- pointwise in `k`
  have hpt : ∀ k, ‖∫ s in S, f s * F s k‖ₑ ^ 2 ≤ (∫⁻ s, w s ∂μ) * ∫⁻ s, w s * ‖F s k‖ₑ ^ 2 ∂μ := by
    intro k
    have h1 : ‖∫ s in S, f s * F s k‖ₑ ≤ ∫⁻ s, w s * ‖F s k‖ₑ ∂μ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
      exact lintegral_congr fun s => enorm_mul _ _
    calc ‖∫ s in S, f s * F s k‖ₑ ^ 2 ≤ (∫⁻ s, w s * ‖F s k‖ₑ ∂μ) ^ 2 := by gcongr
      _ ≤ _ := lintegral_cs μ hw (hFk k).aemeasurable
  -- swap
  have hmeas : AEMeasurable (Function.uncurry fun k s => w s * ‖F s k‖ₑ ^ 2) (volume.prod μ) := by
    have h1 : AEMeasurable (fun z : ℝ × ℝ => w z.2) (volume.prod μ) := hw.comp_snd
    have h2 : Measurable (fun z : ℝ × ℝ => ‖F z.2 z.1‖ₑ ^ 2) :=
      ((hF.comp measurable_swap).enorm).pow_const 2
    exact h1.mul h2.aemeasurable
  calc ∫⁻ k, ‖∫ s in S, f s * F s k‖ₑ ^ 2
      ≤ ∫⁻ k, (∫⁻ s, w s ∂μ) * ∫⁻ s, w s * ‖F s k‖ₑ ^ 2 ∂μ := lintegral_mono hpt
    _ = (∫⁻ s, w s ∂μ) * ∫⁻ k, ∫⁻ s, w s * ‖F s k‖ₑ ^ 2 ∂μ := lintegral_const_mul' _ _ hW
    _ = (∫⁻ s, w s ∂μ) * ∫⁻ s, (∫⁻ k, w s * ‖F s k‖ₑ ^ 2) ∂μ := by
        rw [lintegral_lintegral_swap hmeas]
    _ ≤ (∫⁻ s, w s ∂μ) * ∫⁻ s, w s * ENNReal.ofReal B ∂μ := by
        refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) zero_le
        filter_upwards [ae_restrict_mem hS] with s hs
        rw [lintegral_const_mul' _ _ enorm_ne_top]
        exact mul_le_mul_of_nonneg_left (hB s hs) zero_le
    _ = (∫⁻ s, w s ∂μ) * ((∫⁻ s, w s ∂μ) * ENNReal.ofReal B) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal ((∫ s in S, ‖f s‖) ^ 2 * B) := by
        have hI : ∫⁻ s, w s ∂μ = ENNReal.ofReal (∫ s in S, ‖f s‖) :=
          (ofReal_integral_norm_eq_lintegral_eNorm hf).symm
        rw [hI, ← mul_assoc, ← ENNReal.ofReal_mul (integral_nonneg fun _ => norm_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Bochner form of `cs_planch` (also gives integrability). -/
theorem cs_planch' {S : Set ℝ} {f : ℝ → ℂ} (hf : IntegrableOn f S) {F : ℝ → ℝ → ℂ}
    (hF : Measurable (Function.uncurry F)) {B : ℝ}
    (hB : ∀ s ∈ S, ∫⁻ k, ‖F s k‖ₑ ^ 2 ≤ ENNReal.ofReal B) (hS : MeasurableSet S) (hB0 : 0 ≤ B) :
    Integrable (fun k => ‖∫ s in S, f s * F s k‖ ^ 2) ∧
      ∫ k, ‖∫ s in S, f s * F s k‖ ^ 2 ≤ (∫ s in S, ‖f s‖) ^ 2 * B := by
  have hL := cs_planch hf hF hB hS
  have hJm : AEStronglyMeasurable (fun k => ∫ s in S, f s * F s k) volume := by
    have : AEStronglyMeasurable (fun z : ℝ × ℝ => f z.2 * F z.2 z.1) (volume.prod (volume.restrict S)) :=
      hf.aestronglyMeasurable.comp_snd.mul (hF.comp measurable_swap).aestronglyMeasurable
    exact this.integral_prod_right'
  have hm2 : AEStronglyMeasurable (fun k => ‖∫ s in S, f s * F s k‖ ^ 2) volume := hJm.norm.pow 2
  have hfin : ∫⁻ k, ‖‖∫ s in S, f s * F s k‖ ^ 2‖ₑ < ∞ := by
    refine lt_of_le_of_lt (le_of_eq ?_) (hL.trans_lt ENNReal.ofReal_lt_top)
    refine lintegral_congr fun k => ?_
    rw [eNorm_pow, eNorm_norm]
  refine ⟨⟨hm2, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun k => by positivity) hm2]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine le_trans (le_of_eq (lintegral_congr fun k => ?_)) hL
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]

end InverseProblemsLean.PlanchCS
