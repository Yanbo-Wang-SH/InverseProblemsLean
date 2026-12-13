/-
  分数阶微积分基础设施 · E_{α,β}(-iu) 在 u = 0 附近的行为

  由两次递推 E_{α,β}(z) = 1/Γ(β) + z E_{α,α+β}(z)：
      E_{α,β}(-iu) = 1/Γ(β) - iu/Γ(α+β) - u² E_{α,2α+β}(-iu)。
  于是对小的 u > 0：Re > 0、Im < 0，且 Im/Re → 0（u → 0）。
  对所有 α > 0 成立。
-/
import InverseProblemsLean.Fractional.MLSpecial

open Real Filter Topology Set

namespace InverseProblemsLean.Fractional

/-- `E_{α,β}(-iu) = 1/Γ(β) - iu/Γ(α+β) - u² E_{α,2α+β}(-iu)`。 -/
lemma ml_neg_I_expand {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (u : ℝ) :
    mittagLeffler α β (-(Complex.I * u))
      = (((Real.Gamma β)⁻¹ : ℝ) : ℂ) - Complex.I * u * (((Real.Gamma (α + β))⁻¹ : ℝ) : ℂ)
        - (u : ℂ) ^ 2 * mittagLeffler α (α + (α + β)) (-(Complex.I * u)) := by
  rw [mittagLeffler_succ hα hβ, mittagLeffler_succ hα (by linarith : 0 < α + β)]
  have hz : (-(Complex.I * u)) * (-(Complex.I * u)) = -((u : ℂ) ^ 2) := by
    ring_nf; rw [Complex.I_sq]; ring
  linear_combination (mittagLeffler α (α + (α + β)) (-(Complex.I * u))) * hz

lemma continuous_ml_neg_I {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Continuous (fun u : ℝ => mittagLeffler α β (-(Complex.I * u))) :=
  (continuous_mittagLeffler hα hβ).comp (continuous_const.mul Complex.continuous_ofReal).neg

/-- 小 u > 0 时 `Re E_{α,β}(-iu) > 0`，`Im E_{α,β}(-iu) < 0`。 -/
theorem ml_neg_I_near_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ u0 > 0, ∀ u : ℝ, 0 < u → u ≤ u0 →
      0 < (mittagLeffler α β (-(Complex.I * u))).re ∧
        (mittagLeffler α β (-(Complex.I * u))).im < 0 := by
  set w : ℝ → ℂ := fun u => mittagLeffler α (α + (α + β)) (-(Complex.I * u)) with hw
  have hwc : Continuous w := continuous_ml_neg_I hα (by linarith)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hwc.continuousOn
  set B' : ℝ := max B 0 + 1 with hB'
  have hB'pos : 0 < B' := by positivity
  set a : ℝ := (Real.Gamma β)⁻¹ with ha
  set b : ℝ := (Real.Gamma (α + β))⁻¹ with hb
  have hapos : 0 < a := inv_pos.mpr (Real.Gamma_pos_of_pos hβ)
  have hbpos : 0 < b := inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
  refine ⟨min 1 (min (a / (2 * B')) (b / (2 * B'))), by positivity, fun u hu hu0 => ?_⟩
  have hu1 : u ≤ 1 := hu0.trans (min_le_left _ _)
  have hua : u ≤ a / (2 * B') := hu0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hub : u ≤ b / (2 * B') := hu0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hwu : ‖w u‖ ≤ B' := (hB u ⟨hu.le, hu1⟩).trans (by
    have := le_max_left B 0; linarith)
  have hre_b : |(w u).re| ≤ B' := (Complex.abs_re_le_norm _).trans hwu
  have him_b : |(w u).im| ≤ B' := (Complex.abs_im_le_norm _).trans hwu
  have hexp := ml_neg_I_expand hα hβ u
  have hre : (mittagLeffler α β (-(Complex.I * u))).re = a - u ^ 2 * (w u).re := by
    rw [hexp]
    simp [Complex.mul_re, Complex.mul_im, pow_two, ha, hw]
  have him : (mittagLeffler α β (-(Complex.I * u))).im = -(u * b) - u ^ 2 * (w u).im := by
    rw [hexp]
    simp [Complex.mul_re, Complex.mul_im, pow_two, hb, hw]
  have huB : u * B' ≤ a / 2 := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * B')).mp hua; linarith
  have huB' : u * B' ≤ b / 2 := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * B')).mp hub; linarith
  have hu2 : u ^ 2 ≤ u := by nlinarith
  constructor
  · rw [hre]
    have h1 : u ^ 2 * (w u).re ≤ u ^ 2 * B' :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hre_b) (by positivity)
    have h2 : u ^ 2 * B' ≤ u * B' := mul_le_mul_of_nonneg_right hu2 hB'pos.le
    linarith
  · rw [him]
    have h1 : -(u ^ 2 * (w u).im) ≤ u ^ 2 * B' := by
      have := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans him_b) (by positivity : 0 ≤ u ^ 2)
      linarith
    have h2 : u ^ 2 * B' = u * (u * B') := by ring
    have h3 : u * (u * B') ≤ u * (b / 2) := mul_le_mul_of_nonneg_left huB' hu.le
    nlinarith

/-- `Im E_{α,β}(-iu) / Re E_{α,β}(-iu) → 0`（u → 0）。 -/
theorem tendsto_ml_neg_I_im_div_re {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun u : ℝ => (mittagLeffler α β (-(Complex.I * u))).im
      / (mittagLeffler α β (-(Complex.I * u))).re) (𝓝 0) (𝓝 0) := by
  have hc := continuous_ml_neg_I hα hβ
  have h0 : mittagLeffler α β (-(Complex.I * ((0:ℝ) : ℂ))) = (((Real.Gamma β)⁻¹ : ℝ) : ℂ) := by
    rw [ml_neg_I_expand hα hβ 0]; simp
  have him := (Complex.continuous_im.comp hc).tendsto 0
  have hre := (Complex.continuous_re.comp hc).tendsto 0
  simp only [Function.comp_def, h0, Complex.ofReal_im, Complex.ofReal_re] at him hre
  have := him.div hre (inv_pos.mpr (Real.Gamma_pos_of_pos hβ)).ne'
  rw [zero_div] at this
  exact this

/-- **小 u 时的符号**：Φ(u) = E_{α,α}(-iu)。存在 u₀ > 0，使 0 < u ≤ u₀ 时 Re Φ > 0、Im Φ < 0；
  且 u → 0⁺ 时 Im Φ / Re Φ → 0。 -/
theorem Eaa_near_zero {α : ℝ} (hα : 0 < α) :
    (∃ u0 > 0, ∀ u : ℝ, 0 < u → u ≤ u0 →
      0 < (mittagLeffler α α (-(Complex.I * u))).re ∧
        (mittagLeffler α α (-(Complex.I * u))).im < 0) ∧
    Tendsto (fun u : ℝ => (mittagLeffler α α (-(Complex.I * u))).im
      / (mittagLeffler α α (-(Complex.I * u))).re) (𝓝[>] 0) (𝓝 0) :=
  ⟨ml_neg_I_near_zero hα hα, (tendsto_ml_neg_I_im_div_re hα hα).mono_left nhdsWithin_le_nhds⟩

end InverseProblemsLean.Fractional
