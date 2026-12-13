/-
  分数阶微积分基础设施 · Mittag-Leffler 函数的 Laplace 变换

      ∫₀^∞ e^{-st} t^{β-1} E_{α,β}(λ t^α) dt = s^{α-β} / (s^α - λ)      （s > 0，|λ| < s^α）

  证明：逐项积分。第 n 项是 λⁿ/Γ(αn+β) · ∫ t^{αn+β-1} e^{-st} dt = λⁿ s^{-(αn+β)}，
  其范数之和是几何级数（比 |λ|/s^α < 1），所以可以交换求和与积分。
  特例 β = 1、λ = -μ：L[E_α(-μ t^α)](s) = s^{α-1}/(s^α + μ)（分数阶松弛方程的解）。
-/
import InverseProblemsLean.Fractional.MittagLeffler
import Mathlib.MeasureTheory.Integral.Gamma

open Real MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Fractional

/-- `∫₀^∞ t^q e^{-st} dt = s^{-(q+1)} Γ(q+1)`。 -/
lemma integral_rpow_mul_exp_neg {q s : ℝ} (hq : -1 < q) (hs : 0 < s) :
    ∫ t in Ioi (0:ℝ), t ^ q * Real.exp (-(s * t)) = s ^ (-(q + 1)) * Real.Gamma (q + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) one_pos hq hs
  simp only [Real.rpow_one, div_one, mul_one] at h
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [neg_mul]

lemma integrableOn_rpow_mul_exp_neg {q s : ℝ} (hq : -1 < q) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => t ^ q * Real.exp (-(s * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hq one_pos hs
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

/-- **Mittag-Leffler 函数的 Laplace 变换**。 -/
theorem laplace_mittagLeffler {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s)
    {lam : ℂ} (hlam : ‖lam‖ < s ^ α) :
    ∫ t in Ioi (0:ℝ), ((t ^ (β - 1) * Real.exp (-(s * t)) : ℝ) : ℂ)
        * mittagLeffler α β (lam * ((t ^ α : ℝ) : ℂ))
      = ((s ^ (α - β) : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) - lam) := by
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  -- 第 n 项
  set F : ℕ → ℝ → ℂ := fun n t =>
    ((t ^ (α * n + β - 1) * Real.exp (-(s * t)) : ℝ) : ℂ) * (mlCoeff α β n * lam ^ n) with hF
  have hq : ∀ n : ℕ, -1 < α * n + β - 1 := fun n => by
    have : 0 ≤ α * (n : ℝ) := by positivity
    linarith
  have hΓ : ∀ n : ℕ, 0 < Real.Gamma (α * n + β) := fun n =>
    Real.Gamma_pos_of_pos (by linarith [hq n])
  have hFint : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n =>
    ((integrableOn_rpow_mul_exp_neg (hq n) hs).ofReal).mul_const _
  have hFval : ∀ n, ∫ t in Ioi (0:ℝ), F n t = ((s ^ (-(α * n + β)) : ℝ) : ℂ) * lam ^ n := by
    intro n
    simp only [hF]
    rw [integral_mul_const, integral_complex_ofReal, integral_rpow_mul_exp_neg (hq n) hs,
      show α * (n : ℝ) + β - 1 + 1 = α * n + β by ring]
    unfold mlCoeff
    have := (hΓ n).ne'
    push_cast
    field_simp
  have hFnorm : ∀ n, ∫ t in Ioi (0:ℝ), ‖F n t‖ = s ^ (-(α * n + β)) * ‖lam‖ ^ n := by
    intro n
    have e : ∀ t ∈ Ioi (0:ℝ), ‖F n t‖
        = t ^ (α * n + β - 1) * Real.exp (-(s * t)) * ((Real.Gamma (α * n + β))⁻¹ * ‖lam‖ ^ n) := by
      intro t ht
      simp only [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      rw [abs_of_nonneg (Real.rpow_nonneg (le_of_lt ht) _), abs_of_pos (Real.exp_pos _),
        norm_mlCoeff hα hβ]
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_mul_const,
      integral_rpow_mul_exp_neg (hq n) hs, show α * (n : ℝ) + β - 1 + 1 = α * n + β by ring]
    have := (hΓ n).ne'
    field_simp
  -- 几何级数
  set r : ℝ := ‖lam‖ / s ^ α with hr
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg _) hsα.le
  have hr1 : r < 1 := (div_lt_one hsα).mpr hlam
  have hpow : ∀ n : ℕ, s ^ (-(α * n + β)) = s ^ (-β) * ((s ^ α)⁻¹) ^ n := by
    intro n
    rw [show -(α * (n : ℝ) + β) = -β + (-α) * n by ring, Real.rpow_add hs,
      Real.rpow_mul hs.le, Real.rpow_natCast, Real.rpow_neg hs.le α]
  have hsum : Summable fun n => ∫ t in Ioi (0:ℝ), ‖F n t‖ := by
    simp only [hFnorm, hpow]
    have := (summable_geometric_of_lt_one hr0 hr1).mul_left (s ^ (-β))
    refine this.congr (fun n => ?_)
    rw [hr, div_eq_mul_inv, mul_pow]; ring
  -- 逐点展开
  have hpt : ∀ t ∈ Ioi (0:ℝ), ((t ^ (β - 1) * Real.exp (-(s * t)) : ℝ) : ℂ)
      * mittagLeffler α β (lam * ((t ^ α : ℝ) : ℂ)) = ∑' n, F n t := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [mittagLeffler_eq_tsum, ← tsum_mul_left]
    congr 1; funext n
    simp only [hF]
    have e : t ^ (β - 1) * (t ^ α) ^ n = t ^ (α * n + β - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]; ring_nf
    have e' : ((t ^ (β - 1) * Real.exp (-(s * t)) : ℝ) : ℂ) * ((t ^ α : ℝ) : ℂ) ^ n
        = ((t ^ (α * n + β - 1) * Real.exp (-(s * t)) : ℝ) : ℂ) := by
      rw [← e]; push_cast; ring
    rw [mul_pow, ← e']; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    ← integral_tsum_of_summable_integral_norm hFint hsum]
  simp only [hFval, hpow]
  -- Σ s^{-β} (s^{-α})ⁿ λⁿ = s^{-β}/(1 - λ/s^α)
  have hξ : ‖lam / ((s ^ α : ℝ) : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsα]
    exact (div_lt_one hsα).mpr hlam
  have hgeo := tsum_geometric_of_norm_lt_one hξ
  have e1 : (fun n : ℕ => ((s ^ (-β) * ((s ^ α)⁻¹) ^ n : ℝ) : ℂ) * lam ^ n)
      = fun n => ((s ^ (-β) : ℝ) : ℂ) * (lam / ((s ^ α : ℝ) : ℂ)) ^ n := by
    funext n; push_cast; rw [div_pow, div_eq_mul_inv, ← inv_pow]; ring
  rw [e1, tsum_mul_left, hgeo]
  have hne : ((s ^ α : ℝ) : ℂ) - lam ≠ 0 := by
    intro h
    have : lam = ((s ^ α : ℝ) : ℂ) := by linear_combination -h
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsα] at hlam
    exact lt_irrefl _ hlam
  have hsα' : ((s ^ α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsα.ne'
  have hsplit : ((s ^ (α - β) : ℝ) : ℂ) = ((s ^ α : ℝ) : ℂ) * ((s ^ (-β) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hs]; ring_nf
  rw [hsplit]
  field_simp

/-- 特例：`L[E_α(-μ t^α)](s) = s^{α-1}/(s^α + μ)`（μ ∈ ℂ，|μ| < s^α）。 -/
theorem laplace_mittagLeffler_relax {α s : ℝ} (hα : 0 < α) (hs : 0 < s)
    {μ : ℂ} (hμ : ‖μ‖ < s ^ α) :
    ∫ t in Ioi (0:ℝ), ((Real.exp (-(s * t)) : ℝ) : ℂ) * mittagLeffler α 1 (-μ * ((t ^ α : ℝ) : ℂ))
      = ((s ^ (α - 1) : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) + μ) := by
  have h := laplace_mittagLeffler hα one_pos hs (lam := -μ) (by rwa [norm_neg])
  rw [sub_neg_eq_add] at h
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp

end InverseProblemsLean.Fractional
