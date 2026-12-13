/-
  分数阶微积分基础设施 · Mittag-Leffler 函数（第一层）

  两参数 Mittag-Leffler 函数
      E_{α,β}(z) = Σ_{n ≥ 0} z^n / Γ(αn + β)，   α > 0，β > 0，z ∈ ℂ。

  本文件内容：
    * 定义 `mittagLeffler α β z`（用 Mathlib 的 `FormalMultilinearSeries.ofScalars` 构造幂级数）；
    * Γ 函数比值估计 Γ(x)/Γ(x+α) ≤ (x-1)^{-α}（x > 1，α > 0），由 log Γ 的凸性得到；
    * 收敛半径为 ∞，因此 E_{α,β} 是 ℂ 上的整函数（解析）；
    * 级数表示、逐项可和性；
    * 特殊值：E_{α,β}(0) = 1/Γ(β)，E_{1,1}(z) = e^z；
    * 递推：E_{α,β}(z) = 1/Γ(β) + z·E_{α,α+β}(z)。
-/
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Slope

open Real Filter Topology

namespace InverseProblemsLean.Fractional

/-! ## Γ 函数比值估计 -/

/-- 由 log Γ 的凸性：对 `x > 1`、`α > 0`，`(x-1)^α ≤ Γ(x+α)/Γ(x)`。 -/
lemma rpow_le_Gamma_add_div_Gamma {x α : ℝ} (hx : 1 < x) (hα : 0 < α) :
    (x - 1) ^ α ≤ Real.Gamma (x + α) / Real.Gamma x := by
  have hx1 : 0 < x - 1 := by linarith
  have hG1 : 0 < Real.Gamma (x - 1) := Real.Gamma_pos_of_pos hx1
  have hG : 0 < Real.Gamma x := Real.Gamma_pos_of_pos (by linarith)
  have hGα : 0 < Real.Gamma (x + α) := Real.Gamma_pos_of_pos (by linarith)
  have hconv := Real.convexOn_log_Gamma
  have h := hconv.slope_mono_adjacent (x := x - 1) (y := x) (z := x + α)
    (Set.mem_Ioi.mpr hx1) (Set.mem_Ioi.mpr (by linarith)) (by linarith) (by linarith)
  simp only [Function.comp] at h
  have hrec : Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
    have := Real.Gamma_add_one (s := x - 1) hx1.ne'
    rwa [sub_add_cancel] at this
  have hlog : Real.log (Real.Gamma x) - Real.log (Real.Gamma (x - 1)) = Real.log (x - 1) := by
    rw [hrec, Real.log_mul hx1.ne' hG1.ne']; ring
  rw [hlog, show x - (x - 1) = (1:ℝ) by ring, div_one, show x + α - x = α by ring] at h
  -- h : log(x-1) ≤ (log Γ(x+α) - log Γ x) / α
  have key : α * Real.log (x - 1) ≤ Real.log (Real.Gamma (x + α) / Real.Gamma x) := by
    rw [Real.log_div hGα.ne' hG.ne']
    rw [le_div_iff₀ hα] at h
    linarith
  calc (x - 1) ^ α = Real.exp (Real.log (x - 1) * α) := Real.rpow_def_of_pos hx1 α
    _ = Real.exp (α * Real.log (x - 1)) := by ring_nf
    _ ≤ Real.exp (Real.log (Real.Gamma (x + α) / Real.Gamma x)) := Real.exp_le_exp.mpr key
    _ = Real.Gamma (x + α) / Real.Gamma x := Real.exp_log (div_pos hGα hG)

/-- `Γ(x)/Γ(x+α) ≤ (x-1)^{-α}`（`x > 1`，`α > 0`）。 -/
lemma Gamma_div_Gamma_add_le {x α : ℝ} (hx : 1 < x) (hα : 0 < α) :
    Real.Gamma x / Real.Gamma (x + α) ≤ (x - 1) ^ (-α) := by
  have hx1 : 0 < x - 1 := by linarith
  have hG : 0 < Real.Gamma x := Real.Gamma_pos_of_pos (by linarith)
  have hGα : 0 < Real.Gamma (x + α) := Real.Gamma_pos_of_pos (by linarith)
  have h := rpow_le_Gamma_add_div_Gamma hx hα
  have hp : 0 < (x - 1) ^ α := Real.rpow_pos_of_pos hx1 α
  rw [Real.rpow_neg hx1.le, div_le_iff₀ hGα]
  rw [le_div_iff₀ hG] at h
  calc Real.Gamma x = ((x - 1) ^ α)⁻¹ * ((x - 1) ^ α * Real.Gamma x) := by
        field_simp
    _ ≤ ((x - 1) ^ α)⁻¹ * Real.Gamma (x + α) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)

/-- 系数比值 `Γ(αn+β)/Γ(α(n+1)+β) → 0`。 -/
lemma tendsto_Gamma_ratio {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun n : ℕ => Real.Gamma (α * n + β) / Real.Gamma (α * (n + 1 : ℕ) + β))
      atTop (𝓝 0) := by
  -- 上界 (αn+β-1)^{-α} → 0
  have hlin : Tendsto (fun n : ℕ => α * (n : ℝ) + β - 1) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h2 := (h1.const_mul_atTop hα).atTop_add (tendsto_const_nhds (x := β - 1))
    refine h2.congr (fun n => ?_)
    ring
  have hup : Tendsto (fun n : ℕ => (α * (n : ℝ) + β - 1) ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp hlin
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · exact Eventually.of_forall fun n => by
      have h1 : 0 < Real.Gamma (α * n + β) := Real.Gamma_pos_of_pos (by positivity)
      have h2 : 0 < Real.Gamma (α * (n + 1 : ℕ) + β) := Real.Gamma_pos_of_pos (by positivity)
      exact (div_pos h1 h2).le
  · have hev : ∀ᶠ n : ℕ in atTop, 1 < α * (n : ℝ) + β := by
      have := hlin.eventually_gt_atTop 0
      filter_upwards [this] with n hn
      linarith
    filter_upwards [hev] with n hn
    have e : α * ((n + 1 : ℕ) : ℝ) + β = (α * n + β) + α := by push_cast; ring
    rw [e]
    have := Gamma_div_Gamma_add_le hn hα
    simpa using this

/-! ## 定义与收敛性 -/

/-- 系数 `1/Γ(αn+β)`。 -/
noncomputable def mlCoeff (α β : ℝ) (n : ℕ) : ℂ := ((Real.Gamma (α * n + β))⁻¹ : ℝ)

/-- 幂级数 `Σ zⁿ/Γ(αn+β)`。 -/
noncomputable def mlSeries (α β : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (mlCoeff α β)

/-- **两参数 Mittag-Leffler 函数** `E_{α,β}(z) = Σ zⁿ/Γ(αn+β)`。 -/
noncomputable def mittagLeffler (α β : ℝ) (z : ℂ) : ℂ :=
  FormalMultilinearSeries.ofScalarsSum (mlCoeff α β) z

lemma mlCoeff_ne_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) : mlCoeff α β n ≠ 0 := by
  have : 0 < Real.Gamma (α * n + β) := Real.Gamma_pos_of_pos (by positivity)
  unfold mlCoeff
  exact_mod_cast (inv_pos.mpr this).ne'

lemma norm_mlCoeff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    ‖mlCoeff α β n‖ = (Real.Gamma (α * n + β))⁻¹ := by
  have : 0 < Real.Gamma (α * n + β) := Real.Gamma_pos_of_pos (by positivity)
  unfold mlCoeff
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr this)]

/-- **收敛半径为 ∞。** -/
theorem mlSeries_radius {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : (mlSeries α β).radius = ⊤ := by
  apply FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto
  · exact Eventually.of_forall fun n => mlCoeff_ne_zero hα hβ n
  · refine (tendsto_Gamma_ratio hα hβ).congr (fun n => ?_)
    rw [norm_mlCoeff hα hβ, norm_mlCoeff hα hβ, Nat.succ_eq_add_one]
    have h1 : 0 < Real.Gamma (α * n + β) := Real.Gamma_pos_of_pos (by positivity)
    have h2 : 0 < Real.Gamma (α * (n + 1 : ℕ) + β) := Real.Gamma_pos_of_pos (by positivity)
    field_simp

/-- 级数表示。 -/
theorem mittagLeffler_eq_tsum (α β : ℝ) (z : ℂ) :
    mittagLeffler α β z = ∑' n : ℕ, mlCoeff α β n * z ^ n := by
  unfold mittagLeffler
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  simp only [smul_eq_mul]

/-- 级数对每个 `z` 绝对可和。 -/
theorem summable_mlCoeff_mul_pow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : ℂ) :
    Summable fun n : ℕ => mlCoeff α β n * z ^ n := by
  have h := (mlSeries α β).summable (x := z) (by rw [mlSeries_radius hα hβ]; exact ENNReal.coe_lt_top)
  simpa [mlSeries, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using h

/-- **E_{α,β} 是整函数。** -/
theorem analyticOnNhd_mittagLeffler {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    AnalyticOnNhd ℂ (mittagLeffler α β) Set.univ := by
  have h := (mlSeries α β).analyticOnNhd
  rw [mlSeries_radius hα hβ] at h
  intro z _
  exact h z (by simp)

theorem differentiable_mittagLeffler {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Differentiable ℂ (mittagLeffler α β) :=
  fun z => (analyticOnNhd_mittagLeffler hα hβ z (Set.mem_univ z)).differentiableAt

theorem continuous_mittagLeffler {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Continuous (mittagLeffler α β) :=
  (differentiable_mittagLeffler hα hβ).continuous

/-! ## 特殊值与递推 -/

/-- `E_{α,β}(0) = 1/Γ(β)`。 -/
@[simp] theorem mittagLeffler_zero (α β : ℝ) :
    mittagLeffler α β 0 = ((Real.Gamma β)⁻¹ : ℝ) := by
  unfold mittagLeffler
  rw [FormalMultilinearSeries.ofScalarsSum_zero]
  simp [mlCoeff]

/-- **递推关系** `E_{α,β}(z) = 1/Γ(β) + z·E_{α,α+β}(z)`。 -/
theorem mittagLeffler_succ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : ℂ) :
    mittagLeffler α β z = ((Real.Gamma β)⁻¹ : ℝ) + z * mittagLeffler α (α + β) z := by
  rw [mittagLeffler_eq_tsum, mittagLeffler_eq_tsum,
    (summable_mlCoeff_mul_pow hα hβ z).tsum_eq_zero_add]
  congr 1
  · simp [mlCoeff]
  · rw [← tsum_mul_left]
    congr 1
    funext n
    have : α * ((n + 1 : ℕ) : ℝ) + β = α * n + (α + β) := by push_cast; ring
    simp only [mlCoeff, this]
    ring

/-- **E_{1,1}(z) = e^z。** -/
theorem mittagLeffler_one_one (z : ℂ) : mittagLeffler 1 1 z = Complex.exp z := by
  rw [mittagLeffler_eq_tsum, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  congr 1
  funext n
  have h : Real.Gamma (1 * (n : ℝ) + 1) = (n.factorial : ℝ) := by
    rw [one_mul]; exact_mod_cast Real.Gamma_nat_eq_factorial n
  simp only [mlCoeff, h]
  push_cast
  field_simp

end InverseProblemsLean.Fractional
