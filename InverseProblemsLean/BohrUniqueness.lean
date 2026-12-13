/-
  Bohr 系数与半直线唯一性：
  若 ∑|c_n| < ∞、频率 μ_n 两两不同，则
    c_m = lim_{Y→∞} (1/Y) ∫_0^Y D(y) e^{iμ_m y} dy,   D(y) = ∑ c_n e^{-iμ_n y}，
  从而 D 在 [0,∞) 上恒为零 ⇒ 所有 c_n = 0。
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery

open Complex MeasureTheory Filter Topology

namespace InverseProblemsLean.Bohr

/-- `mode ω y = e^{iωy}` -/
noncomputable def mode (ω y : ℝ) : ℂ := Complex.exp (((ω * y : ℝ) : ℂ) * I)

lemma norm_mode (ω y : ℝ) : ‖mode ω y‖ = 1 := by
  unfold mode; exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_mode (ω : ℝ) : Continuous (mode ω) := by unfold mode; fun_prop

lemma mode_mul (a b y : ℝ) : mode a y * mode b y = mode (a + b) y := by
  unfold mode; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma mode_zero (y : ℝ) : mode 0 y = 1 := by simp [mode]

lemma mode_eq (ω y : ℝ) : mode ω y = Complex.exp ((ω * I) * (y : ℂ)) := by
  unfold mode; congr 1; push_cast; ring

/-- 平均值 `(1/Y) ∫_0^Y e^{iωy} dy` -/
noncomputable def mean (ω Y : ℝ) : ℂ := (1 / (Y : ℂ)) * ∫ y in (0:ℝ)..Y, mode ω y

lemma norm_integral_mode_le (ω : ℝ) {Y : ℝ} (hY : 0 < Y) :
    ‖∫ y in (0:ℝ)..Y, mode ω y‖ ≤ Y := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Y) (C := 1)
    (f := mode ω) (fun y _ => (norm_mode ω y).le)
  simpa [abs_of_pos hY] using h

lemma norm_mean_le (ω : ℝ) {Y : ℝ} (hY : 0 < Y) : ‖mean ω Y‖ ≤ 1 := by
  unfold mean
  rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hY.le]
  calc 1 / Y * ‖∫ y in (0:ℝ)..Y, mode ω y‖ ≤ 1 / Y * Y := by
        gcongr; exact norm_integral_mode_le ω hY
    _ = 1 := by field_simp

lemma mean_zero {Y : ℝ} (hY : 0 < Y) : mean 0 Y = 1 := by
  unfold mean
  simp only [mode_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
  have : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  field_simp

lemma norm_integral_mode_le' {ω : ℝ} (hω : ω ≠ 0) (Y : ℝ) :
    ‖∫ y in (0:ℝ)..Y, mode ω y‖ ≤ 2 / |ω| := by
  have hc : (ω : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hω) I_ne_zero
  simp_rw [mode_eq]
  rw [integral_exp_mul_complex hc, norm_div, norm_mul, Complex.norm_real, norm_I, mul_one,
    Real.norm_eq_abs]
  gcongr
  calc ‖Complex.exp (↑ω * I * ↑Y) - Complex.exp (↑ω * I * ↑(0:ℝ))‖
      ≤ ‖Complex.exp (↑ω * I * ↑Y)‖ + ‖Complex.exp (↑ω * I * ↑(0:ℝ))‖ := norm_sub_le _ _
    _ = 2 := by
      rw [← mode_eq, ← mode_eq, norm_mode, norm_mode]; norm_num

lemma tendsto_mean {ω : ℝ} (hω : ω ≠ 0) : Tendsto (mean ω) atTop (𝓝 0) := by
  have hlim : Tendsto (fun Y : ℝ => 2 / |ω| * Y⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (2 / |ω|)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with Y hY
  unfold mean
  rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hY.le]
  calc 1 / Y * ‖∫ y in (0:ℝ)..Y, mode ω y‖ ≤ 1 / Y * (2 / |ω|) := by
        gcongr; exact norm_integral_mode_le' hω Y
    _ = 2 / |ω| * Y⁻¹ := by ring

variable {c : ℕ → ℂ} (hc : Summable (fun n => ‖c n‖)) {μ : ℕ → ℝ}
include hc

/-- 积分与级数交换：`(1/Y)∫_0^Y D(y) e^{iμ_m y} dy = ∑ c_n · mean(μ_m − μ_n, Y)` -/
lemma mean_series_eq (m : ℕ) {Y : ℝ} (hY : 0 < Y) :
    (1 / (Y : ℂ)) * ∫ y in (0:ℝ)..Y, (∑' n, c n * mode (-μ n) y) * mode (μ m) y
      = ∑' n, c n * mean (μ m - μ n) Y := by
  have hpt : ∀ y, (∑' n, c n * mode (-μ n) y) * mode (μ m) y
      = ∑' n, c n * mode (μ m - μ n) y := by
    intro y
    rw [← tsum_mul_right]
    congr 1; funext n
    rw [mul_assoc, mode_mul]; congr 2; ring
  simp_rw [hpt]
  have hsum : HasSum (fun n => ∫ y in (0:ℝ)..Y, c n * mode (μ m - μ n) y)
      (∫ y in (0:ℝ)..Y, ∑' n, c n * mode (μ m - μ n) y) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => ‖c n‖) (fun n => ((continuous_mode _).const_smul (c n)).aestronglyMeasurable)
      ?_ ?_ intervalIntegrable_const ?_
    · intro n; refine ae_of_all _ fun t _ => ?_
      rw [norm_mul, norm_mode, mul_one]
    · exact ae_of_all _ fun t _ => hc
    · refine ae_of_all _ fun t _ => ?_
      refine Summable.hasSum ?_
      refine Summable.of_norm_bounded hc fun n => ?_
      rw [norm_mul, norm_mode, mul_one]
  rw [← hsum.tsum_eq, ← tsum_mul_left]
  congr 1; funext n
  rw [intervalIntegral.integral_const_mul]
  unfold mean; ring

/-- **Bohr 系数公式** -/
theorem tendsto_bohr_coeff (hμ : Function.Injective μ) (m : ℕ) :
    Tendsto (fun Y : ℝ => (1 / (Y : ℂ)) *
        ∫ y in (0:ℝ)..Y, (∑' n, c n * mode (-μ n) y) * mode (μ m) y) atTop (𝓝 (c m)) := by
  have key : Tendsto (fun Y : ℝ => ∑' n, c n * mean (μ m - μ n) Y) atTop
      (𝓝 (∑' n, if n = m then c m else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hc (fun n => ?_) ?_
    · by_cases hn : n = m
      · subst hn
        simp only [sub_self, if_true]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with Y hY
        rw [mean_zero hY, mul_one]
      · rw [if_neg hn]
        have hω : μ m - μ n ≠ 0 := sub_ne_zero.mpr (fun h => hn (hμ h).symm)
        simpa using (tendsto_mean hω).const_mul (c n)
    · filter_upwards [eventually_gt_atTop 0] with Y hY n
      rw [norm_mul]
      calc ‖c n‖ * ‖mean (μ m - μ n) Y‖ ≤ ‖c n‖ * 1 := by
            gcongr; exact norm_mean_le _ hY
        _ = ‖c n‖ := mul_one _
  rw [tsum_ite_eq] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Y hY
  exact (mean_series_eq hc m hY).symm

/-- **半直线唯一性**：`D(y) = ∑ c_n e^{-iμ_n y}` 在 `y ≥ 0` 上恒为零，则所有 `c_n = 0`。 -/
theorem coeff_eq_zero_of_vanish (hμ : Function.Injective μ)
    (hD : ∀ y ≥ 0, ∑' n, c n * mode (-μ n) y = 0) (m : ℕ) : c m = 0 := by
  refine tendsto_nhds_unique (tendsto_bohr_coeff hc hμ m) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with Y hY
  have : ∫ y in (0:ℝ)..Y, (∑' n, c n * mode (-μ n) y) * mode (μ m) y = 0 := by
    rw [← intervalIntegral.integral_zero (E := ℂ) (a := (0:ℝ)) (b := Y) (μ := volume)]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hY.le] at hy
    simp [hD y hy.1]
  rw [this, mul_zero]

end InverseProblemsLean.Bohr
