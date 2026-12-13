/-
  分数阶微积分基础设施 · Mittag-Leffler 函数的导数

    * `hasDerivAt_mittagLeffler_one`：E_α'(z) = E_{α,α}(z)/α（E_α = E_{α,1}）；
    * `hasDerivAt_mittagLeffler_rpow`：对 t > 0，
          d/dt E_α(μ t^α) = μ t^{α-1} E_{α,α}(μ t^α)。
-/
import InverseProblemsLean.Fractional.MittagLeffler
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv

open Real Filter Topology

namespace InverseProblemsLean.Fractional

/-- 系数恒等式：`(m+1)/Γ(α(m+1)+1) = 1/(α Γ(αm+α))`。 -/
lemma mlCoeff_succ_mul {α : ℝ} (hα : 0 < α) (m : ℕ) :
    mlCoeff α 1 (m + 1) * ((m + 1 : ℕ) : ℂ) = mlCoeff α α m / α := by
  have hpos : 0 < α * ((m + 1 : ℕ) : ℝ) := by positivity
  have hΓ : Real.Gamma (α * ((m + 1 : ℕ) : ℝ) + 1)
      = α * ((m + 1 : ℕ) : ℝ) * Real.Gamma (α * (m : ℝ) + α) := by
    rw [Real.Gamma_add_one hpos.ne']
    congr 2
    push_cast; ring
  have hG : 0 < Real.Gamma (α * (m : ℝ) + α) := Real.Gamma_pos_of_pos (by positivity)
  unfold mlCoeff
  rw [hΓ]
  have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  have hG0 : ((Real.Gamma (α * (m : ℝ) + α) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  push_cast
  field_simp

/-- **E_α'(z) = E_{α,α}(z)/α。** -/
theorem hasDerivAt_mittagLeffler_one {α : ℝ} (hα : 0 < α) (z : ℂ) :
    HasDerivAt (mittagLeffler α 1) (mittagLeffler α α z / α) z := by
  set R : ℝ := ‖z‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  have hfun : mittagLeffler α 1 = fun y => ∑' n : ℕ, mlCoeff α 1 n * y ^ n :=
    funext (mittagLeffler_eq_tsum α 1)
  rw [hfun]
  -- 导数级数的控制
  set u : ℕ → ℝ := fun n => ‖mlCoeff α 1 n‖ * (2 * R) ^ n / R with hu_def
  have hu : Summable u := by
    have h := (mlSeries α 1).summable_norm_mul_pow (r := Real.toNNReal (2 * R))
      (by rw [mlSeries_radius hα one_pos]; exact ENNReal.coe_lt_top)
    simp only [mlSeries, FormalMultilinearSeries.ofScalars_norm,
      Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ 2 * R)] at h
    exact h.div_const R
  have hderiv : ∀ n (y : ℂ), y ∈ Metric.ball (0:ℂ) R →
      HasDerivAt (fun y => mlCoeff α 1 n * y ^ n)
        (mlCoeff α 1 n * ((n : ℂ) * y ^ (n - 1))) y := by
    intro n y _
    exact (hasDerivAt_pow n y).const_mul _
  have hbound : ∀ n (y : ℂ), y ∈ Metric.ball (0:ℂ) R →
      ‖mlCoeff α 1 n * ((n : ℂ) * y ^ (n - 1))‖ ≤ u n := by
    intro n y hy
    have hy' : ‖y‖ < R := by simpa using hy
    have hc := norm_nonneg (mlCoeff α 1 n)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    simp only [hu_def]
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; simp; positivity
    · have hpow : ‖y‖ ^ (n - 1) ≤ R ^ (n - 1) :=
        pow_le_pow_left₀ (norm_nonneg _) hy'.le _
      have hn2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
      have hRn : R ^ (n - 1) = R ^ n / R := by
        rw [eq_div_iff hR0.ne', ← pow_succ, Nat.sub_add_cancel hn]
      calc ‖mlCoeff α 1 n‖ * ((n : ℝ) * ‖y‖ ^ (n - 1))
          ≤ ‖mlCoeff α 1 n‖ * (2 ^ n * R ^ (n - 1)) := by
            apply mul_le_mul_of_nonneg_left _ hc
            exact mul_le_mul hn2 hpow (by positivity) (by positivity)
        _ = ‖mlCoeff α 1 n‖ * (2 * R) ^ n / R := by
            rw [hRn, mul_pow]; ring
  have h0 : (0:ℂ) ∈ Metric.ball (0:ℂ) R := Metric.mem_ball_self hR0
  have hz : z ∈ Metric.ball (0:ℂ) R := by simp [hR]
  have hsum0 : Summable fun n => mlCoeff α 1 n * (0:ℂ) ^ n :=
    summable_mlCoeff_mul_pow hα one_pos 0
  have key := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0:ℂ) R).isPreconnected hderiv hbound h0 hsum0 hz
  convert key using 1
  -- 计算导数级数的和
  have hs : Summable fun n => mlCoeff α 1 n * ((n : ℂ) * z ^ (n - 1)) :=
    Summable.of_norm_bounded hu (fun n => hbound n z hz)
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  rw [mittagLeffler_eq_tsum, div_eq_mul_inv, ← tsum_mul_right]
  congr 1
  funext m
  have h := mlCoeff_succ_mul hα m
  rw [Nat.add_sub_cancel]
  have e : mlCoeff α 1 (m + 1) * (((m + 1 : ℕ) : ℂ) * z ^ m)
      = (mlCoeff α 1 (m + 1) * ((m + 1 : ℕ) : ℂ)) * z ^ m := by ring
  push_cast at e ⊢
  rw [e]
  push_cast at h
  rw [h]
  ring

/-- **E_α(μ t^α) 的导数.** 对 `t > 0`、`μ ∈ ℂ`：
`d/dt E_α(μ t^α) = μ t^{α-1} E_{α,α}(μ t^α)`。 -/
theorem hasDerivAt_mittagLeffler_rpow {α : ℝ} (hα : 0 < α) (μ : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => mittagLeffler α 1 (μ * ((s ^ α : ℝ) : ℂ)))
      (μ * ((t ^ (α - 1) : ℝ) : ℂ) * mittagLeffler α α (μ * ((t ^ α : ℝ) : ℂ))) t := by
  have hg : HasDerivAt (fun s : ℝ => μ * ((s ^ α : ℝ) : ℂ))
      (μ * ((α * t ^ (α - 1) : ℝ) : ℂ)) t :=
    ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).ofReal_comp).const_mul μ
  have hf := hasDerivAt_mittagLeffler_one hα (μ * ((t ^ α : ℝ) : ℂ))
  have hcomp := hf.comp t hg
  have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  refine hcomp.congr_deriv ?_
  rw [div_mul_eq_mul_div, div_eq_iff hα0]
  push_cast
  ring

end InverseProblemsLean.Fractional
