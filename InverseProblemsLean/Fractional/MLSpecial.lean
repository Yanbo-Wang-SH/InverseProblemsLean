/-
  分数阶微积分基础设施 · Mittag-Leffler 函数的奇偶分解与特殊值；digamma 的符号

    * `mittagLeffler_even_odd`：E_{α,β}(z) = E_{2α,β}(z²) + z E_{2α,α+β}(z²)；
    * `mittagLeffler_neg_I_mul`：E_α(-ix) = E_{2α}(-x²) - ix E_{2α,1+α}(-x²)；
    * `mittagLeffler_ofReal`：实变量处取实值；由此 Re E_α(-ix) = E_{2α}(-x²)；
    * `mittagLeffler_two_one`：E_2(-z²) = cos z；
    * `deriv_logGamma_neg`：对 0 < x ≤ 1，(log Γ)'(x) = ψ(x) ≤ -γ < 0。
-/
import InverseProblemsLean.Fractional.MittagLeffler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

open Real Filter

namespace InverseProblemsLean.Fractional

/-! ## 奇偶分解 -/

lemma mlCoeff_two_mul (α β : ℝ) (k : ℕ) : mlCoeff α β (2 * k) = mlCoeff (2 * α) β k := by
  unfold mlCoeff; push_cast; ring_nf

lemma mlCoeff_two_mul_add_one (α β : ℝ) (k : ℕ) :
    mlCoeff α β (2 * k + 1) = mlCoeff (2 * α) (α + β) k := by
  unfold mlCoeff; push_cast; ring_nf

/-- **奇偶分解** `E_{α,β}(z) = E_{2α,β}(z²) + z·E_{2α,α+β}(z²)`。 -/
theorem mittagLeffler_even_odd {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : ℂ) :
    mittagLeffler α β z = mittagLeffler (2 * α) β (z ^ 2) + z * mittagLeffler (2 * α) (α + β) (z ^ 2) := by
  have he : Summable fun k : ℕ => mlCoeff α β (2 * k) * z ^ (2 * k) := by
    have := summable_mlCoeff_mul_pow (by linarith : 0 < 2 * α) hβ (z ^ 2)
    refine this.congr (fun k => ?_)
    rw [mlCoeff_two_mul, pow_mul]
  have ho : Summable fun k : ℕ => mlCoeff α β (2 * k + 1) * z ^ (2 * k + 1) := by
    have := (summable_mlCoeff_mul_pow (by linarith : 0 < 2 * α) (by linarith : 0 < α + β)
      (z ^ 2)).mul_left z
    refine this.congr (fun k => ?_)
    rw [mlCoeff_two_mul_add_one]; ring
  have h1 : ∑' k : ℕ, mlCoeff α β (2 * k) * z ^ (2 * k)
      = ∑' k : ℕ, mlCoeff (2 * α) β k * (z ^ 2) ^ k :=
    tsum_congr fun k => by rw [mlCoeff_two_mul, pow_mul]
  have h2 : ∑' k : ℕ, mlCoeff α β (2 * k + 1) * z ^ (2 * k + 1)
      = ∑' k : ℕ, z * (mlCoeff (2 * α) (α + β) k * (z ^ 2) ^ k) :=
    tsum_congr fun k => by rw [mlCoeff_two_mul_add_one]; ring
  rw [mittagLeffler_eq_tsum α β z, ← tsum_even_add_odd (f := fun n => mlCoeff α β n * z ^ n) he ho, h1, h2, tsum_mul_left,
    mittagLeffler_eq_tsum (2 * α) β (z ^ 2), mittagLeffler_eq_tsum (2 * α) (α + β) (z ^ 2)]

/-- **奇偶分解** `E_α(-ix) = E_{2α}(-x²) - i x E_{2α,1+α}(-x²)`（x 实数）。 -/
theorem mittagLeffler_neg_I_mul {α : ℝ} (hα : 0 < α) (x : ℝ) :
    mittagLeffler α 1 (-(Complex.I * x)) =
      mittagLeffler (2 * α) 1 (-((x : ℂ) ^ 2))
        - Complex.I * x * mittagLeffler (2 * α) (α + 1) (-((x : ℂ) ^ 2)) := by
  rw [mittagLeffler_even_odd hα one_pos]
  have hsq : (-(Complex.I * x)) ^ 2 = -((x : ℂ) ^ 2) := by
    rw [neg_sq, mul_pow, Complex.I_sq]; ring
  rw [hsq]
  ring

/-- 实变量处 `E_{α,β}` 取实值：`E_{α,β}(r) = Σ rⁿ/Γ(αn+β)`（实级数）。 -/
theorem mittagLeffler_ofReal (α β r : ℝ) :
    mittagLeffler α β (r : ℂ) = ((∑' n : ℕ, r ^ n / Real.Gamma (α * n + β) : ℝ) : ℂ) := by
  rw [mittagLeffler_eq_tsum, Complex.ofReal_tsum]
  congr 1; funext n
  unfold mlCoeff
  push_cast
  ring

/-- `Re E_α(-ix) = E_{2α}(-x²)`（等号右边是实数），`Im E_α(-ix) = -x E_{2α,1+α}(-x²)`。 -/
theorem re_mittagLeffler_neg_I_mul {α : ℝ} (hα : 0 < α) (x : ℝ) :
    (mittagLeffler α 1 (-(Complex.I * x))).re =
      ∑' n : ℕ, (-(x ^ 2)) ^ n / Real.Gamma (2 * α * n + 1) := by
  rw [mittagLeffler_neg_I_mul hα]
  have h1 : -((x : ℂ) ^ 2) = ((-(x ^ 2) : ℝ) : ℂ) := by push_cast; ring
  rw [h1, mittagLeffler_ofReal, mittagLeffler_ofReal]
  simp [Complex.sub_re, Complex.mul_re]

/-- **E_2(-z²) = cos z。** -/
theorem mittagLeffler_two_one (z : ℂ) : mittagLeffler 2 1 (-(z ^ 2)) = Complex.cos z := by
  rw [mittagLeffler_eq_tsum, ← (Complex.hasSum_cos z).tsum_eq]
  congr 1; funext n
  have h : Real.Gamma (2 * (n : ℝ) + 1) = ((2 * n).factorial : ℝ) := by
    have := Real.Gamma_nat_eq_factorial (2 * n)
    push_cast at this; exact this
  unfold mlCoeff
  rw [h, neg_pow, ← pow_mul]
  push_cast
  field_simp

/-! ## digamma 在 (0,1] 上为负 -/

/-- 对 `0 < x ≤ 1`：`(log Γ)'(x) ≤ -γ < 0`，其中 γ 为 Euler–Mascheroni 常数。
（`(log Γ)' = Γ'/Γ` 即 digamma 函数 ψ。） -/
theorem deriv_logGamma_neg {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    deriv (fun y => Real.log (Real.Gamma y)) x ≤ -eulerMascheroniConstant ∧
    deriv (fun y => Real.log (Real.Gamma y)) x < 0 := by
  have hdiff : ∀ y ∈ Set.Ioi (0:ℝ), DifferentiableAt ℝ (fun y => Real.log (Real.Gamma y)) y := by
    intro y hy
    exact ((Real.hasDerivAt_Gamma_of_pos hy).differentiableAt).log
      (Real.Gamma_pos_of_pos hy).ne'
  have hmono := Real.convexOn_log_Gamma.monotoneOn_deriv hdiff
  have hle := hmono (Set.mem_Ioi.mpr hx0) (Set.mem_Ioi.mpr one_pos) hx1
  have h1 : deriv (fun y => Real.log (Real.Gamma y)) 1 = -eulerMascheroniConstant := by
    have h := (Real.hasDerivAt_Gamma_one).log (by rw [Real.Gamma_one]; norm_num)
    rw [h.deriv, Real.Gamma_one]; ring
  have hγ := Real.one_half_lt_eulerMascheroniConstant
  constructor
  · simpa [Function.comp_def, h1] using hle
  · have : deriv (fun y => Real.log (Real.Gamma y)) x ≤ -eulerMascheroniConstant := by
      simpa [Function.comp_def, h1] using hle
    linarith

end InverseProblemsLean.Fractional
