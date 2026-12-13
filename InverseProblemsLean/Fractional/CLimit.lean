/-
  Mittag-Leffler 乘子 c(λ) 的改写、有界性与 λ → ∞ 的极限

      c(λ) = ρ(0) g_λ(T) + ∫₀ᵀ ρ'(T-s) g_λ(s) ds,   g_λ(s) = 1 - E_α(-iλ s^α)

  (i)  c(λ) = ρ(T) - ρ(0) E_α(-iλT^α) - ∫₀ᵀ ρ'(T-s) E_α(-iλ s^α) ds
  (ii) |c(λ)| ≤ 2|ρ(0)| + 2∫₀ᵀ |ρ'|                       （需 M-Wright 密度 (★)）
  (iii) c(λ) → ρ(T)（λ → +∞）                              （需 (★)）
-/
import InverseProblemsLean.Fractional.FracIBP
import InverseProblemsLean.Fractional.MWright

open Real MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Fractional

/-- 乘子 `c(λ)`。 -/
noncomputable def cMult (α T lam : ℝ) (ρ0 : ℂ) (ρ' : ℝ → ℂ) : ℂ :=
  ρ0 * gML α lam T + ∫ s in (0:ℝ)..T, ρ' (T - s) * gML α lam s

lemma continuous_ml_imag {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    Continuous (fun s : ℝ => mittagLeffler α 1 (-Complex.I * lam * ((s ^ α : ℝ) : ℂ))) :=
  (continuous_mittagLeffler hα one_pos).comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_rpow_const hα.le)))

lemma ml_arg (lam s α : ℝ) :
    -Complex.I * lam * ((s ^ α : ℝ) : ℂ) = -(Complex.I * ((lam * s ^ α : ℝ) : ℂ)) := by
  push_cast; ring

lemma intervalIntegrable_reflect {T : ℝ} (hT : 0 ≤ T) {ρ' : ℝ → ℂ}
    (hρ' : IntegrableOn ρ' (Ioc 0 T)) :
    IntervalIntegrable (fun s => ρ' (T - s)) volume 0 T := by
  have h := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hρ').comp_sub_left T
  simp only [sub_self, sub_zero] at h
  exact h.symm

/-- **改写式**。 -/
theorem cMult_eq {α T lam : ℝ} (hα : 0 < α) (hT : 0 ≤ T) {ρ ρ' : ℝ → ℂ}
    (hρ' : IntegrableOn ρ' (Ioc 0 T)) (hρT : ρ T = ρ 0 + ∫ r in (0:ℝ)..T, ρ' r) :
    cMult α T lam (ρ 0) ρ'
      = ρ T - ρ 0 * mittagLeffler α 1 (-Complex.I * lam * ((T ^ α : ℝ) : ℂ))
        - ∫ s in (0:ℝ)..T, ρ' (T - s) * mittagLeffler α 1 (-Complex.I * lam * ((s ^ α : ℝ) : ℂ)) := by
  have hi := intervalIntegrable_reflect hT hρ'
  have hiE := hi.mul_continuousOn (continuous_ml_imag hα lam).continuousOn
  have hsplit : ∫ s in (0:ℝ)..T, ρ' (T - s) * gML α lam s
      = (∫ s in (0:ℝ)..T, ρ' (T - s))
        - ∫ s in (0:ℝ)..T, ρ' (T - s) * mittagLeffler α 1 (-Complex.I * lam * ((s ^ α : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_sub hi hiE]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [gML]; ring
  have hsub := intervalIntegral.integral_comp_sub_left ρ' (a := 0) (b := T) T
  simp only [sub_self, sub_zero] at hsub
  unfold cMult
  rw [hsplit, hsub, hρT]
  unfold gML
  ring

/-- **有界性**：`|c(λ)| ≤ 2|ρ(0)| + 2∫₀ᵀ|ρ'|`。 -/
theorem norm_cMult_le {α T lam : ℝ} {Mw : ℝ → ℝ} (hα : 0 < α) (hM : IsMWrightDensity α Mw)
    (hT : 0 ≤ T) (ρ0 : ℂ) {ρ' : ℝ → ℂ} (hρ' : IntegrableOn ρ' (Ioc 0 T)) :
    ‖cMult α T lam ρ0 ρ'‖ ≤ 2 * ‖ρ0‖ + 2 * ∫ s in (0:ℝ)..T, ‖ρ' s‖ := by
  have hg : ∀ s, ‖gML α lam s‖ ≤ 2 := by
    intro s
    unfold gML
    rw [ml_arg]
    calc ‖1 - mittagLeffler α 1 (-(Complex.I * ((lam * s ^ α : ℝ) : ℂ)))‖
        ≤ ‖(1:ℂ)‖ + ‖mittagLeffler α 1 (-(Complex.I * ((lam * s ^ α : ℝ) : ℂ)))‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; gcongr; exact norm_mittagLeffler_neg_I_mul_le hα hM _
      _ = 2 := by norm_num
  have hi := intervalIntegrable_reflect hT hρ'
  have hint : ‖∫ s in (0:ℝ)..T, ρ' (T - s) * gML α lam s‖
      ≤ ∫ s in (0:ℝ)..T, 2 * ‖ρ' (T - s)‖ := by
    apply intervalIntegral.norm_integral_le_of_norm_le hT
    · refine Eventually.of_forall fun s _ => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hg s) (norm_nonneg _)
    · exact hi.norm.const_mul 2
  have hsub := intervalIntegral.integral_comp_sub_left (fun r => ‖ρ' r‖) (a := 0) (b := T) T
  simp only [sub_self, sub_zero] at hsub
  rw [intervalIntegral.integral_const_mul, hsub] at hint
  unfold cMult
  calc ‖ρ0 * gML α lam T + ∫ s in (0:ℝ)..T, ρ' (T - s) * gML α lam s‖
      ≤ ‖ρ0 * gML α lam T‖ + ‖∫ s in (0:ℝ)..T, ρ' (T - s) * gML α lam s‖ := norm_add_le _ _
    _ ≤ 2 * ‖ρ0‖ + 2 * ∫ s in (0:ℝ)..T, ‖ρ' s‖ := by
        gcongr
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hg T) (norm_nonneg _)

/-- **极限**：`c(λ) → ρ(T)`（λ → +∞）。 -/
theorem tendsto_cMult {α T : ℝ} {Mw : ℝ → ℝ} (hα : 0 < α) (hM : IsMWrightDensity α Mw)
    (hT : 0 < T) {ρ ρ' : ℝ → ℂ} (hρ'm : Measurable ρ') (hρ' : IntegrableOn ρ' (Ioc 0 T))
    (hρT : ρ T = ρ 0 + ∫ r in (0:ℝ)..T, ρ' r) :
    Tendsto (fun lam => cMult α T lam (ρ 0) ρ') atTop (𝓝 (ρ T)) := by
  -- E_α(-iλ s^α) → 0 对每个 s > 0
  have hE : ∀ s : ℝ, 0 < s →
      Tendsto (fun lam : ℝ => mittagLeffler α 1 (-Complex.I * lam * ((s ^ α : ℝ) : ℂ)))
        atTop (𝓝 0) := by
    intro s hs
    have hx : Tendsto (fun lam : ℝ => lam * s ^ α) atTop atTop :=
      tendsto_id.atTop_mul_const (Real.rpow_pos_of_pos hs α)
    have h := (tendsto_mittagLeffler_neg_I_mul hα hM).comp hx
    refine h.congr (fun lam => ?_)
    simp only [Function.comp_apply]
    rw [ml_arg]
  have hi := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (l := (atTop : Filter ℝ)) (μ := volume) (a := 0) (b := T)
    (F := fun (lam : ℝ) (s : ℝ) => ρ' (T - s) * mittagLeffler α 1 (-Complex.I * lam * ((s ^ α : ℝ) : ℂ)))
    (f := fun _ => 0) (fun s => ‖ρ' (T - s)‖)
    (Eventually.of_forall fun lam =>
      ((hρ'm.comp (measurable_const.sub measurable_id)).mul
        (continuous_ml_imag hα lam).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun lam => Eventually.of_forall fun s _ => by
      rw [norm_mul]
      have h1 := norm_mittagLeffler_neg_I_mul_le hα hM (lam * s ^ α)
      rw [← ml_arg] at h1
      calc ‖ρ' (T - s)‖ * ‖mittagLeffler α 1 (-Complex.I * lam * ((s ^ α : ℝ) : ℂ))‖
          ≤ ‖ρ' (T - s)‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖ρ' (T - s)‖ := mul_one _)
    (intervalIntegrable_reflect hT.le hρ').norm
    (Eventually.of_forall fun s hs => by
      rw [uIoc_of_le hT.le] at hs
      simpa using (hE s hs.1).const_mul (ρ' (T - s)))
  simp only [intervalIntegral.integral_zero] at hi
  have hlim := (tendsto_const_nhds (x := ρ T)).sub ((hE T hT).const_mul (ρ 0)) |>.sub hi
  simp only [mul_zero, sub_zero] at hlim
  refine hlim.congr (fun lam => ?_)
  exact (cMult_eq hα hT.le hρ' hρT).symm

end InverseProblemsLean.Fractional
