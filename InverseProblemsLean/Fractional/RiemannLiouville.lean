/-
  分数阶微积分基础设施 · Riemann–Liouville 分数阶积分与 Caputo 导数（第一层）

    I^α f(t) = (1/Γ(α)) ∫_0^t (t - s)^{α-1} f(s) ds，   α > 0，f : ℝ → ℂ。

  本文件内容：
    * 实数版 Beta 积分：∫_0^1 x^{a-1}(1-x)^{b-1} dx = Γ(a)Γ(b)/Γ(a+b)；
    * 定义 `rlIntegral α f t`，以及线性性；
    * 幂函数公式：I^α(s^γ)(t) = Γ(γ+1)/Γ(γ+α+1) · t^{γ+α}（γ > -1，t > 0）；
    * Caputo 导数（0 < α < 1，对已知导数 f' 定义为 I^{1-α} f'）及幂函数公式
          ∂^α(s^γ)(t) = Γ(γ+1)/Γ(γ+1-α) · t^{γ-α}（γ > 0）。
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Real MeasureTheory

namespace InverseProblemsLean.Fractional

/-! ## 实数版 Beta 积分 -/

/-- `∫_0^1 x^{a-1}(1-x)^{b-1} dx = Γ(a)Γ(b)/Γ(a+b)`（a, b > 0）。 -/
theorem integral_beta_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in (0:ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1)
      = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have h : ∫ x in (0:ℝ)..1, ((x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ)
      = Complex.betaIntegral a b := by
    unfold Complex.betaIntegral
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have h1x : (0:ℝ) ≤ 1 - x := by linarith [hx.2]
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow hx.1, Complex.ofReal_cpow h1x,
      Complex.ofReal_sub, Complex.ofReal_one]
  rw [h, Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using ha) (by simpa using hb),
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  push_cast
  rfl

/-! ## Riemann–Liouville 积分 -/

/-- **Riemann–Liouville 分数阶积分** `I^α f(t) = (1/Γ(α)) ∫_0^t (t-s)^{α-1} f(s) ds`。 -/
noncomputable def rlIntegral (α : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((Real.Gamma α)⁻¹ : ℝ) * ∫ s in (0:ℝ)..t, (((t - s) ^ (α - 1) : ℝ) : ℂ) * f s

/-- 线性：数乘。 -/
theorem rlIntegral_const_mul (α : ℝ) (c : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    rlIntegral α (fun s => c * f s) t = c * rlIntegral α f t := by
  unfold rlIntegral
  rw [show (fun s => (((t - s) ^ (α - 1) : ℝ) : ℂ) * (c * f s))
      = (fun s => c * ((((t - s) ^ (α - 1) : ℝ) : ℂ) * f s)) by funext s; ring,
    intervalIntegral.integral_const_mul]
  ring

/-- 线性：加法（两个被积函数都可积时）。 -/
theorem rlIntegral_add (α : ℝ) (f g : ℝ → ℂ) (t : ℝ)
    (hf : IntervalIntegrable (fun s => (((t - s) ^ (α - 1) : ℝ) : ℂ) * f s) volume 0 t)
    (hg : IntervalIntegrable (fun s => (((t - s) ^ (α - 1) : ℝ) : ℂ) * g s) volume 0 t) :
    rlIntegral α (fun s => f s + g s) t = rlIntegral α f t + rlIntegral α g t := by
  unfold rlIntegral
  rw [show (fun s => (((t - s) ^ (α - 1) : ℝ) : ℂ) * (f s + g s))
      = (fun s => (((t - s) ^ (α - 1) : ℝ) : ℂ) * f s + (((t - s) ^ (α - 1) : ℝ) : ℂ) * g s) by
        funext s; ring,
    intervalIntegral.integral_add hf hg]
  ring

/-- 实值核心积分：`∫_0^t (t-s)^{α-1} s^γ ds = Γ(α)Γ(γ+1)/Γ(γ+α+1) · t^{γ+α}`。 -/
theorem integral_rl_rpow {α γ t : ℝ} (hα : 0 < α) (hγ : -1 < γ) (ht : 0 < t) :
    ∫ s in (0:ℝ)..t, (t - s) ^ (α - 1) * s ^ γ
      = Real.Gamma α * Real.Gamma (γ + 1) / Real.Gamma (γ + α + 1) * t ^ (γ + α) := by
  set F : ℝ → ℝ := fun s => (t - s) ^ (α - 1) * s ^ γ with hF
  -- 换元 s = t u
  have hsub : ∫ s in (0:ℝ)..t, F s = t * ∫ u in (0:ℝ)..1, F (t * u) := by
    have h := intervalIntegral.integral_comp_mul_left F (a := 0) (b := 1) ht.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at h
    rw [h]; field_simp
  have hcongr : ∫ u in (0:ℝ)..1, F (t * u)
      = t ^ (α - 1) * t ^ γ * ∫ u in (0:ℝ)..1, u ^ (γ + 1 - 1) * (1 - u) ^ (α - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have h1u : (0:ℝ) ≤ 1 - u := by linarith [hu.2]
    simp only [hF]
    rw [show t - t * u = t * (1 - u) by ring, Real.mul_rpow ht.le h1u, Real.mul_rpow ht.le hu.1,
      show γ + 1 - 1 = γ by ring]
    ring
  have hbeta := integral_beta_real (a := γ + 1) (b := α) (by linarith) hα
  have htpow : t * (t ^ (α - 1) * t ^ γ) = t ^ (γ + α) := by
    rw [Real.rpow_add ht, Real.rpow_sub_one ht.ne']
    field_simp
  have hGs : Real.Gamma (γ + 1 + α) = Real.Gamma (γ + α + 1) := by ring_nf
  show ∫ s in (0:ℝ)..t, F s = _
  rw [hsub, hcongr, hbeta, hGs]
  calc t * (t ^ (α - 1) * t ^ γ * (Real.Gamma (γ + 1) * Real.Gamma α / Real.Gamma (γ + α + 1)))
      = Real.Gamma α * Real.Gamma (γ + 1) / Real.Gamma (γ + α + 1)
          * (t * (t ^ (α - 1) * t ^ γ)) := by ring
    _ = _ := by rw [htpow]

/-- **幂函数公式** `I^α(s^γ)(t) = Γ(γ+1)/Γ(γ+α+1) · t^{γ+α}`（α > 0，γ > -1，t > 0）。 -/
theorem rlIntegral_rpow {α γ t : ℝ} (hα : 0 < α) (hγ : -1 < γ) (ht : 0 < t) :
    rlIntegral α (fun s => ((s ^ γ : ℝ) : ℂ)) t
      = ((Real.Gamma (γ + 1) / Real.Gamma (γ + α + 1) * t ^ (γ + α) : ℝ) : ℂ) := by
  unfold rlIntegral
  have h : ∫ s in (0:ℝ)..t, (((t - s) ^ (α - 1) : ℝ) : ℂ) * ((s ^ γ : ℝ) : ℂ)
      = ((∫ s in (0:ℝ)..t, (t - s) ^ (α - 1) * s ^ γ : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    congr 1; funext s; push_cast; ring
  rw [h, integral_rl_rpow hα hγ ht]
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  push_cast
  field_simp

/-- 常数函数：`I^α 1 (t) = t^α / Γ(α+1)`。 -/
theorem rlIntegral_one {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    rlIntegral α (fun _ => (1 : ℂ)) t = ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ) := by
  have h := rlIntegral_rpow (γ := 0) hα (by norm_num) ht
  have e : (fun s : ℝ => ((s ^ (0:ℝ) : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by
    funext s; simp
  rw [e] at h
  rw [h]
  congr 1
  rw [zero_add, zero_add, Real.Gamma_one]
  ring

/-! ## Caputo 导数 -/

/-- **Caputo 导数**（0 < α < 1）：对已知导数 `f'` 的函数，`∂^α f = I^{1-α} f'`。
这里把导数作为参数给出，适用于绝对连续函数（W^{1,1} 的情形）。 -/
noncomputable def caputo (α : ℝ) (f' : ℝ → ℂ) (t : ℝ) : ℂ := rlIntegral (1 - α) f' t

/-- 常数的 Caputo 导数为 0（导数为 0）。 -/
theorem caputo_const (α t : ℝ) : caputo α (fun _ => 0) t = 0 := by
  simp [caputo, rlIntegral]

/-- **Caputo 导数的幂函数公式**：`f(s) = s^γ`（γ > 0）时，`f'(s) = γ s^{γ-1}`，
`∂^α f(t) = Γ(γ+1)/Γ(γ+1-α) · t^{γ-α}`。 -/
theorem caputo_rpow {α γ t : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (ht : 0 < t) :
    caputo α (fun s => ((γ * s ^ (γ - 1) : ℝ) : ℂ)) t
      = ((Real.Gamma (γ + 1) / Real.Gamma (γ + 1 - α) * t ^ (γ - α) : ℝ) : ℂ) := by
  unfold caputo
  have e : (fun s : ℝ => ((γ * s ^ (γ - 1) : ℝ) : ℂ))
      = fun s => (γ : ℂ) * ((s ^ (γ - 1) : ℝ) : ℂ) := by funext s; push_cast; ring
  rw [e, rlIntegral_const_mul, rlIntegral_rpow (by linarith) (by linarith) ht]
  have hΓ : Real.Gamma (γ - 1 + 1) * γ = Real.Gamma (γ + 1) := by
    rw [sub_add_cancel, Real.Gamma_add_one hγ.ne']; ring
  have h2 : γ - 1 + (1 - α) + 1 = γ + 1 - α := by ring
  have h3 : γ - 1 + (1 - α) = γ - α := by ring
  rw [h2, h3]
  push_cast
  rw [← hΓ]
  push_cast
  ring

end InverseProblemsLean.Fractional
