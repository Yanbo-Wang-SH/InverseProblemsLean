/-
  分数阶微积分基础设施 · Mittag-Leffler 函数与分数阶积分

    * `intervalIntegrable_rl_kernel`：(t-s)^{γ-1} s^p 在 [0,t] 上可积（γ > 0，p > -1）；
    * `rlIntegral_mittagLeffler`：逐项积分公式
          I^γ[ s^{β-1} E_{α,β}(μ s^α) ](t) = t^{β+γ-1} E_{α,β+γ}(μ t^α)；
    * `caputo_mittagLeffler`：分数阶松弛方程
          u(t) = E_α(μ t^α) 满足 ∂^α u = μ u（0 < α < 1，t > 0），
      其中 u' 由 `hasDerivAt_mittagLeffler_rpow` 给出。
      这是 Caputo 型分数阶方程解公式的齐次部分。
-/
import InverseProblemsLean.Fractional.MittagLefflerDeriv
import InverseProblemsLean.Fractional.RiemannLiouville
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Real MeasureTheory Set

namespace InverseProblemsLean.Fractional

/-- `(t-s)^{γ-1} s^p` 在 `[0,t]` 上可积（`γ > 0`，`p > -1`，`t > 0`）。 -/
lemma intervalIntegrable_rl_kernel {γ p t : ℝ} (hγ : 0 < γ) (hp : -1 < p) (ht : 0 < t) :
    IntervalIntegrable (fun s => (t - s) ^ (γ - 1) * s ^ p) volume 0 t := by
  have hmid : (0:ℝ) ≤ t / 2 := by positivity
  have hmid2 : t / 2 ≤ t := by linarith
  apply IntervalIntegrable.trans (b := t / 2)
  · have h1 : IntervalIntegrable (fun s : ℝ => s ^ p) volume 0 (t / 2) :=
      intervalIntegral.intervalIntegrable_rpow' hp
    have h2 : ContinuousOn (fun s : ℝ => (t - s) ^ (γ - 1)) (uIcc 0 (t / 2)) := by
      intro s hs
      rw [uIcc_of_le hmid] at hs
      apply ContinuousAt.continuousWithinAt
      exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (by linarith [hs.2]))
    exact h1.continuousOn_mul h2
  · have h1 : IntervalIntegrable (fun u : ℝ => u ^ (γ - 1)) volume (t - t / 2) (t - t) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1' : IntervalIntegrable (fun s : ℝ => (t - s) ^ (γ - 1)) volume (t / 2) t := by
      have := h1.comp_sub_left t
      simp only [sub_sub_cancel, sub_self, sub_zero] at this
      exact this
    have h2 : ContinuousOn (fun s : ℝ => s ^ p) (uIcc (t / 2) t) := by
      intro s hs
      rw [uIcc_of_le hmid2] at hs
      apply ContinuousAt.continuousWithinAt
      exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (by linarith [hs.1]))
    exact h1'.mul_continuousOn h2

/-- `(t-s)^{γ-1} s^p ≥ 0` 于 `(0, t]`。 -/
lemma rl_kernel_nonneg {γ p t s : ℝ} (hs : s ∈ Ioc 0 t) :
    0 ≤ (t - s) ^ (γ - 1) * s ^ p :=
  mul_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _) (Real.rpow_nonneg hs.1.le _)

/-- **逐项积分公式** `I^γ[s^{β-1} E_{α,β}(μ s^α)](t) = t^{β+γ-1} E_{α,β+γ}(μ t^α)`。 -/
theorem rlIntegral_mittagLeffler {α β γ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (ht : 0 < t) (μ : ℂ) :
    rlIntegral γ (fun s => ((s ^ (β - 1) : ℝ) : ℂ) * mittagLeffler α β (μ * ((s ^ α : ℝ) : ℂ))) t
      = ((t ^ (β + γ - 1) : ℝ) : ℂ) * mittagLeffler α (β + γ) (μ * ((t ^ α : ℝ) : ℂ)) := by
  -- 第 n 项的实核与复系数
  set k : ℕ → ℝ → ℝ := fun n s => (t - s) ^ (γ - 1) * s ^ (α * n + β - 1) with hk
  set a : ℕ → ℂ := fun n => mlCoeff α β n * μ ^ n with ha
  set F : ℕ → ℝ → ℂ := fun n s => a n * ((k n s : ℝ) : ℂ) with hF
  have hp : ∀ n : ℕ, -1 < α * (n : ℝ) + β - 1 := fun n => by
    have : 0 ≤ α * (n : ℝ) := by positivity
    linarith
  have hkint : ∀ n, IntervalIntegrable (k n) volume 0 t := fun n =>
    intervalIntegrable_rl_kernel hγ (hp n) ht
  have hkval : ∀ n, ∫ s in Ioc 0 t, k n s
      = Real.Gamma γ * Real.Gamma (α * n + β) / Real.Gamma (α * n + β + γ)
        * t ^ (α * n + β + γ - 1) := by
    intro n
    rw [← intervalIntegral.integral_of_le ht.le]
    have h := integral_rl_rpow (α := γ) (γ := α * n + β - 1) hγ (hp n) ht
    rw [show α * (n : ℝ) + β - 1 + 1 = α * n + β by ring,
      show α * (n : ℝ) + β - 1 + γ + 1 = α * n + β + γ by ring,
      show α * (n : ℝ) + β - 1 + γ = α * n + β + γ - 1 by ring] at h
    rw [← h]
  -- 每项在 Ioc 0 t 上可积
  have hFint : ∀ n, Integrable (F n) (volume.restrict (Ioc 0 t)) := fun n => by
    have := ((hkint n).1).ofReal (𝕜 := ℂ)
    exact this.const_mul (a n)
  -- 被积函数逐点等于级数
  have hpt : ∀ s ∈ Ioc (0:ℝ) t,
      (((t - s) ^ (γ - 1) : ℝ) : ℂ) * (((s ^ (β - 1) : ℝ) : ℂ)
        * mittagLeffler α β (μ * ((s ^ α : ℝ) : ℂ))) = ∑' n, F n s := by
    intro s hs
    rw [mittagLeffler_eq_tsum, ← tsum_mul_left, ← tsum_mul_left]
    congr 1
    funext n
    have hs0 := hs.1
    have hpow : ((s ^ α : ℝ) ^ n : ℝ) = s ^ (α * n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    have hcomb : s ^ (β - 1) * s ^ (α * (n : ℝ)) = s ^ (α * n + β - 1) := by
      rw [← Real.rpow_add hs0]; ring_nf
    simp only [hF, ha, hk]
    rw [mul_pow, ← Complex.ofReal_pow, hpow]
    push_cast
    rw [← hcomb]
    push_cast
    ring
  -- 范数积分可和
  have hnorm : ∀ n, ∫ s in Ioc 0 t, ‖F n s‖ = ‖a n‖ * ∫ s in Ioc 0 t, k n s := by
    intro n
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    simp only [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact congrArg (‖a n‖ * ·) (abs_of_nonneg (rl_kernel_nonneg hs))
  have hsumN : Summable fun n => ∫ s in Ioc 0 t, ‖F n s‖ := by
    simp_rw [hnorm, hkval]
    -- ‖a n‖ · Γ(γ)Γ(αn+β)/Γ(αn+β+γ) t^{αn+β+γ-1} = Γ(γ) t^{β+γ-1} ‖c'_n‖ (|μ| t^α)^n
    have hbase := (mlSeries α (β + γ)).summable_norm_mul_pow
      (r := Real.toNNReal (‖μ‖ * t ^ α))
      (by rw [mlSeries_radius hα (by linarith)]; exact ENNReal.coe_lt_top)
    simp only [mlSeries, FormalMultilinearSeries.ofScalars_norm,
      Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ ‖μ‖ * t ^ α)] at hbase
    refine (hbase.mul_left (Real.Gamma γ * t ^ (β + γ - 1))).congr (fun n => ?_)
    have hG : 0 < Real.Gamma (α * n + β) := Real.Gamma_pos_of_pos (by positivity)
    have hG' : 0 < Real.Gamma (α * n + (β + γ)) := Real.Gamma_pos_of_pos (by positivity)
    simp only [ha, norm_mul, norm_pow, norm_mlCoeff hα hβ, norm_mlCoeff hα (by linarith : 0 < β + γ)]
    rw [mul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.le,
      show α * n + β + γ = α * n + (β + γ) by ring]
    have htt : t ^ (α * (n : ℝ) + (β + γ) - 1) = t ^ (β + γ - 1) * t ^ (α * (n : ℝ)) := by
      rw [← Real.rpow_add ht]; ring_nf
    rw [htt]
    field_simp
  -- 交换积分与求和
  have hHas := hasSum_integral_of_summable_integral_norm hFint hsumN
  have hint : ∫ s in (0:ℝ)..t, (((t - s) ^ (γ - 1) : ℝ) : ℂ) * (((s ^ (β - 1) : ℝ) : ℂ)
        * mittagLeffler α β (μ * ((s ^ α : ℝ) : ℂ)))
      = ∑' n, ∫ s in Ioc 0 t, F n s := by
    rw [intervalIntegral.integral_of_le ht.le, setIntegral_congr_fun measurableSet_Ioc hpt]
    exact hHas.tsum_eq.symm
  -- 逐项积分值
  have hterm : ∀ n, ∫ s in Ioc 0 t, F n s
      = a n * ((Real.Gamma γ * Real.Gamma (α * n + β) / Real.Gamma (α * n + β + γ)
          * t ^ (α * n + β + γ - 1) : ℝ) : ℂ) := by
    intro n
    simp only [hF]
    rw [integral_const_mul, integral_complex_ofReal, hkval]
  unfold rlIntegral
  rw [hint]
  simp_rw [hterm]
  rw [mittagLeffler_eq_tsum, ← tsum_mul_left, ← tsum_mul_left]
  congr 1
  funext n
  have hG : 0 < Real.Gamma (α * n + β) := Real.Gamma_pos_of_pos (by positivity)
  have hG' : 0 < Real.Gamma (α * n + (β + γ)) := Real.Gamma_pos_of_pos (by positivity)
  have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  have htt : t ^ (α * (n : ℝ) + β + γ - 1) = t ^ (β + γ - 1) * (t ^ α) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]; ring_nf
  simp only [ha, mlCoeff]
  rw [show α * (n : ℝ) + β + γ = α * n + (β + γ) by ring, htt] at *
  push_cast
  field_simp
  ring

/-- **分数阶松弛方程**：`u(t) = E_α(μ t^α)` 的 Caputo 导数等于 `μ u(t)`
（`0 < α < 1`，`t > 0`；`u'(s) = μ s^{α-1} E_{α,α}(μ s^α)` 见 `hasDerivAt_mittagLeffler_rpow`）。 -/
theorem caputo_mittagLeffler {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (μ : ℂ) :
    caputo α (fun s => μ * ((s ^ (α - 1) : ℝ) : ℂ) * mittagLeffler α α (μ * ((s ^ α : ℝ) : ℂ))) t
      = μ * mittagLeffler α 1 (μ * ((t ^ α : ℝ) : ℂ)) := by
  unfold caputo
  have e : (fun s : ℝ => μ * ((s ^ (α - 1) : ℝ) : ℂ) * mittagLeffler α α (μ * ((s ^ α : ℝ) : ℂ)))
      = fun s => μ * (((s ^ (α - 1) : ℝ) : ℂ) * mittagLeffler α α (μ * ((s ^ α : ℝ) : ℂ))) := by
    funext s; ring
  rw [e, rlIntegral_const_mul, rlIntegral_mittagLeffler hα0 hα0 (by linarith) ht μ]
  rw [show α + (1 - α) - 1 = (0:ℝ) by ring, show α + (1 - α) = (1:ℝ) by ring, Real.rpow_zero]
  push_cast
  ring

end InverseProblemsLean.Fractional
