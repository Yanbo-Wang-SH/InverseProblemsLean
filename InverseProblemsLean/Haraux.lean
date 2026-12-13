/-
  Haraux 引理（Ingham–Haraux 不等式的“添加一个频率”步骤）：
  若频率集 S 在 [0, T₀] 上满足 Ingham 上下界，ω₀ 与 S 中各频率距离 ≥ γ₀，
  则对任意 0 < δ ≤ π/γ₀，S ∪ {ω₀} 在 [0, T₀ + δ] 上满足 Ingham 下界，常数显式。
  证明用平均算子 g(t) = f(t) - δ⁻¹∫₀^δ e^{-iω₀s} f(t+s) ds 消去 ω₀ 项。
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Complex MeasureTheory Set intervalIntegral Finset
open Real (pi)
open scoped Real

namespace InverseProblemsLean.Haraux

/-- `(∫_a^b φ)² ≤ (b - a) ∫_a^b φ²`。 -/
lemma sq_integral_le {φ : ℝ → ℝ} (hφ : Continuous φ) {a b : ℝ} (hab : a < b) :
    (∫ s in a..b, φ s) ^ 2 ≤ (b - a) * ∫ s in a..b, φ s ^ 2 := by
  set I := ∫ s in a..b, φ s
  set m := I / (b - a)
  have hba : 0 < b - a := by linarith
  have h0 : 0 ≤ ∫ s in a..b, (φ s - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  have hexp : ∫ s in a..b, (φ s - m) ^ 2
      = (∫ s in a..b, φ s ^ 2) - 2 * m * I + m ^ 2 * (b - a) := by
    have e : (fun s => (φ s - m) ^ 2) = fun s => (φ s ^ 2 - 2 * m * φ s) + m ^ 2 := by
      funext s; ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    · simp [smul_eq_mul]; ring
    · exact (hφ.pow 2).intervalIntegrable _ _
    · exact (continuous_const.mul hφ).intervalIntegrable _ _
    · exact ((hφ.pow 2).sub (continuous_const.mul hφ)).intervalIntegrable _ _
    · exact intervalIntegrable_const
  rw [hexp] at h0
  have : m * (b - a) = I := by simp only [m]; field_simp
  nlinarith

/-- 连续函数在矩形上的 Fubini。 -/
lemma swap {H : ℝ → ℝ → ℝ} (hH : Continuous (Function.uncurry H)) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ t in a..b, ∫ s in c..d, H t s = ∫ s in c..d, ∫ t in a..b, H t s := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply MeasureTheory.integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hH.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)


/-- **平均算子的 L² 界**：`∫₀^{T₀} |δ⁻¹∫₀^δ c(s)F(t+s)ds|² dt ≤ ∫₀^{T₀+δ} |F|²`（|c| = 1）。 -/
lemma avg_bound {F c : ℝ → ℂ} (hF : Continuous F) (hc : Continuous c) (hc1 : ∀ s, ‖c s‖ = 1)
    {δ T0 : ℝ} (hδ : 0 < δ) (hT0 : 0 ≤ T0) :
    ∫ t in (0:ℝ)..T0, ‖(δ⁻¹ : ℂ) * ∫ s in (0:ℝ)..δ, c s * F (t + s)‖ ^ 2
      ≤ ∫ t in (0:ℝ)..(T0 + δ), ‖F t‖ ^ 2 := by
  have hH : Continuous (Function.uncurry fun t s : ℝ => ‖F (t + s)‖ ^ 2) := by
    exact ((hF.comp (continuous_fst.add continuous_snd)).norm.pow 2)
  have hG : Continuous (Function.uncurry fun t s : ℝ => c s * F (t + s)) :=
    (hc.comp continuous_snd).mul (hF.comp (continuous_fst.add continuous_snd))
  -- 逐点 Cauchy–Schwarz
  have hpt : ∀ t, ‖(δ⁻¹ : ℂ) * ∫ s in (0:ℝ)..δ, c s * F (t + s)‖ ^ 2
      ≤ δ⁻¹ * ∫ s in (0:ℝ)..δ, ‖F (t + s)‖ ^ 2 := by
    intro t
    have h1 : ‖∫ s in (0:ℝ)..δ, c s * F (t + s)‖ ≤ ∫ s in (0:ℝ)..δ, ‖F (t + s)‖ := by
      refine (intervalIntegral.norm_integral_le_integral_norm hδ.le).trans (le_of_eq ?_)
      congr 1; funext s; rw [norm_mul, hc1, one_mul]
    have h2 := sq_integral_le (φ := fun s => ‖F (t + s)‖)
      ((hF.comp (continuous_const.add continuous_id)).norm) hδ
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ.le, mul_pow]
    have h3 : ‖∫ s in (0:ℝ)..δ, c s * F (t + s)‖ ^ 2 ≤ (∫ s in (0:ℝ)..δ, ‖F (t + s)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hd : (δ⁻¹) ^ 2 * (δ - 0) = δ⁻¹ := by rw [sub_zero]; field_simp
    calc δ⁻¹ ^ 2 * ‖∫ s in (0:ℝ)..δ, c s * F (t + s)‖ ^ 2
        ≤ δ⁻¹ ^ 2 * ((δ - 0) * ∫ s in (0:ℝ)..δ, ‖F (t + s)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (h3.trans h2) (by positivity)
      _ = δ⁻¹ * ∫ s in (0:ℝ)..δ, ‖F (t + s)‖ ^ 2 := by rw [← mul_assoc, hd]
  have hLc : Continuous fun t => ‖(δ⁻¹ : ℂ) * ∫ s in (0:ℝ)..δ, c s * F (t + s)‖ ^ 2 :=
    ((continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hG 0 δ)).norm.pow 2)
  have hRc : Continuous fun t => δ⁻¹ * ∫ s in (0:ℝ)..δ, ‖F (t + s)‖ ^ 2 :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hH 0 δ)
  have step1 := intervalIntegral.integral_mono_on hT0 (hLc.intervalIntegrable (μ := volume) _ _)
    (hRc.intervalIntegrable (μ := volume) _ _) (fun t _ => hpt t)
  refine step1.trans ?_
  rw [intervalIntegral.integral_const_mul, swap hH hT0 hδ.le]
  -- 内层积分 ≤ 总积分
  set M := ∫ t in (0:ℝ)..(T0 + δ), ‖F t‖ ^ 2
  have hinner : ∀ s ∈ Icc (0:ℝ) δ, ∫ t in (0:ℝ)..T0, ‖F (t + s)‖ ^ 2 ≤ M := by
    intro s hs
    rw [intervalIntegral.integral_comp_add_right (fun t => ‖F t‖ ^ 2) s]
    refine intervalIntegral.integral_mono_interval (by linarith [hs.1]) (by linarith)
      (by linarith [hs.2]) (Filter.Eventually.of_forall (fun _ => by positivity))
      ((hF.norm.pow 2).intervalIntegrable _ _)
  have hIc : Continuous fun s => ∫ t in (0:ℝ)..T0, ‖F (t + s)‖ ^ 2 := by
    have hH' : Continuous (Function.uncurry fun s t : ℝ => ‖F (t + s)‖ ^ 2) :=
      ((hF.comp (continuous_snd.add continuous_fst)).norm.pow 2)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hH' 0 T0
  have step2 := intervalIntegral.integral_mono_on hδ.le (hIc.intervalIntegrable (μ := volume) _ _)
    (intervalIntegrable_const (c := M)) hinner
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at step2
  calc δ⁻¹ * ∫ s in (0:ℝ)..δ, ∫ t in (0:ℝ)..T0, ‖F (t + s)‖ ^ 2 ≤ δ⁻¹ * (δ * M) :=
        mul_le_mul_of_nonneg_left step2 (by positivity)
    _ = M := by field_simp


/-- `e^{iωt}` -/
noncomputable def ex (ω t : ℝ) : ℂ := Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)

lemma norm_ex (ω t : ℝ) : ‖ex ω t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma continuous_ex (ω : ℝ) : Continuous (ex ω) := by unfold ex; fun_prop

lemma ex_add (ω t s : ℝ) : ex ω (t + s) = ex ω t * ex ω s := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ex_mul (a b t : ℝ) : ex a t * ex b t = ex (a + b) t := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- 乘子 `μ(u) = δ⁻¹ ∫₀^δ e^{ius} ds`。 -/
noncomputable def mult (δ u : ℝ) : ℂ :=
  if u = 0 then 1 else (Complex.exp (((u * δ : ℝ) : ℂ) * Complex.I) - 1) / (((u * δ : ℝ) : ℂ) * Complex.I)

lemma avg_ex {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    (δ⁻¹ : ℂ) * ∫ s in (0:ℝ)..δ, ex u s = mult δ u := by
  unfold mult ex
  by_cases hu : u = 0
  · subst hu; simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, if_true,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    have : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    field_simp
  · rw [if_neg hu]
    have hc : (u : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hu) Complex.I_ne_zero
    have e : (fun s : ℝ => Complex.exp (((u * s : ℝ) : ℂ) * Complex.I))
        = fun s : ℝ => Complex.exp ((u * Complex.I) * (s : ℂ)) := by
      funext s; congr 1; push_cast; ring
    rw [e, integral_exp_mul_complex hc]
    have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    have e2 : (u : ℂ) * Complex.I * (δ : ℂ) = ((u * δ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e2]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    push_cast
    field_simp

lemma re_mult {δ u : ℝ} (hδ : 0 < δ) (hu : u ≠ 0) :
    (mult δ u).re = Real.sin (u * δ) / (u * δ) := by
  unfold mult; rw [if_neg hu]
  set x := u * δ with hx
  have hx0 : x ≠ 0 := mul_ne_zero hu hδ.ne'
  have hxc : ((x : ℝ) : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hx0) Complex.I_ne_zero
  have e : (Complex.exp ((x : ℂ) * Complex.I) - 1) / ((x : ℂ) * Complex.I)
      = ⟨Real.sin x / x, (1 - Real.cos x) / x⟩ := by
    rw [div_eq_iff hxc]
    apply Complex.ext
    · simp [Complex.exp_re, Complex.mul_re]; field_simp; ring
    · simp [Complex.exp_im, Complex.mul_im]; field_simp
  rw [e]

/-- sinc 的上界：`|x| ≥ u₀`（0 < u₀ ≤ π）⇒ `sin x / x ≤ max (cos(u₀/2)) (1/π)`。 -/
lemma sinc_le {u0 x : ℝ} (hu0 : 0 < u0) (hu0π : u0 ≤ π) (hx : u0 ≤ |x|) :
    Real.sin x / x ≤ max (Real.cos (u0 / 2)) (1 / π) := by
  have hπ := Real.pi_pos
  -- 化为 x > 0
  have key : ∀ y : ℝ, u0 ≤ y → Real.sin y / y ≤ max (Real.cos (u0 / 2)) (1 / π) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hu0 hy
    by_cases hyπ : π ≤ y
    · have : Real.sin y / y ≤ 1 / π := by
        rw [div_le_iff₀ hy0]
        have h1 := Real.sin_le_one y
        have h2 : 1 ≤ 1 / π * y := by
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hπ]; linarith
        linarith
      exact this.trans (le_max_right _ _)
    · have hyπ' : y < π := lt_of_not_ge hyπ
      have hs : Real.sin y = 2 * Real.sin (y / 2) * Real.cos (y / 2) := by
        rw [← Real.sin_two_mul]; congr 1; ring
      have h1 : Real.sin (y / 2) ≤ y / 2 := Real.sin_le (by linarith)
      have h2 : 0 ≤ Real.cos (y / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [hyπ']⟩
      have h3 : Real.cos (y / 2) ≤ Real.cos (u0 / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [hyπ']) (by linarith)
      have : Real.sin y / y ≤ Real.cos (y / 2) := by
        rw [div_le_iff₀ hy0, hs]; nlinarith
      exact (this.trans h3).trans (le_max_left _ _)
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h] at hx; exact key x hx
  · rw [abs_of_neg h] at hx
    have := key (-x) hx
    rwa [Real.sin_neg, neg_div_neg_eq] at this

lemma m0_pos {u0 : ℝ} (hu0 : 0 < u0) (hu0π : u0 ≤ π) : 0 < 1 - max (Real.cos (u0 / 2)) (1 / π) := by
  have hπ := Real.pi_gt_three
  have h1 : Real.cos (u0 / 2) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl 0) (by linarith) (by linarith : (0:ℝ) < u0 / 2)
    rwa [Real.cos_zero] at this
  have h2 : 1 / π < 1 := by rw [div_lt_one (by linarith)]; linarith
  have := max_lt h1 h2
  linarith

/-- `|1 - μ(u)| ≥ 1 - max(cos(u₀/2), 1/π)`，当 `|u|δ ≥ u₀`。 -/
lemma norm_one_sub_mult_ge {δ u u0 : ℝ} (hδ : 0 < δ) (hu0 : 0 < u0) (hu0π : u0 ≤ π)
    (hu : u0 ≤ |u| * δ) : 1 - max (Real.cos (u0 / 2)) (1 / π) ≤ ‖1 - mult δ u‖ := by
  have hu' : u ≠ 0 := by
    rintro rfl; simp at hu; linarith
  have hre := re_mult hδ hu'
  have hs := sinc_le hu0 hu0π (show u0 ≤ |u * δ| by rw [abs_mul, abs_of_pos hδ]; exact hu)
  have h := Complex.re_le_norm (1 - mult δ u)
  rw [Complex.sub_re, Complex.one_re, hre] at h
  linarith


lemma ex_zero_freq (s : ℝ) : ex 0 s = 1 := by simp [ex]

/-- 消去 ω₀ 项的恒等式。 -/
lemma removal {δ : ℝ} (hδ : 0 < δ) (S : Finset ℕ) (a : ℕ → ℂ) (ω : ℕ → ℝ) (a0 : ℂ) (ω0 t : ℝ) :
    (a0 * ex ω0 t + ∑ k ∈ S, a k * ex (ω k) t)
      - (δ⁻¹ : ℂ) * ∫ s in (0:ℝ)..δ, ex (-ω0) s * (a0 * ex ω0 (t + s) + ∑ k ∈ S, a k * ex (ω k) (t + s))
      = ∑ k ∈ S, (a k * (1 - mult δ (ω k - ω0))) * ex (ω k) t := by
  have hpt : ∀ s, ex (-ω0) s * (a0 * ex ω0 (t + s) + ∑ k ∈ S, a k * ex (ω k) (t + s))
      = a0 * ex ω0 t + ∑ k ∈ S, (a k * ex (ω k) t) * ex (ω k - ω0) s := by
    intro s
    rw [mul_add, Finset.mul_sum]
    congr 1
    · rw [ex_add]
      have := ex_mul (-ω0) ω0 s
      rw [neg_add_cancel, ex_zero_freq] at this
      linear_combination a0 * ex ω0 t * this
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [ex_add, sub_eq_add_neg, ← ex_mul]; ring
  simp_rw [hpt]
  have hint : ∀ k ∈ S, IntervalIntegrable (fun s => (a k * ex (ω k) t) * ex (ω k - ω0) s) volume 0 δ :=
    fun k _ => (continuous_const.mul (continuous_ex _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (by
        have : Continuous fun s => ∑ k ∈ S, (a k * ex (ω k) t) * ex (ω k - ω0) s :=
          continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_ex _))
        exact this.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum hint, intervalIntegral.integral_const]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [mul_add, Finset.mul_sum]
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hk : ∀ k, (δ⁻¹ : ℂ) * ((a k * ex (ω k) t) * ∫ s in (0:ℝ)..δ, ex (ω k - ω0) s)
      = (a k * ex (ω k) t) * mult δ (ω k - ω0) := by
    intro k; rw [← avg_ex hδ]; ring
  simp_rw [hk]
  rw [sub_zero, Complex.real_smul]
  field_simp
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **Haraux 引理**。 -/
theorem haraux {S : Finset ℕ} {ω : ℕ → ℝ} {ω0 δ T0 u0 cI CB : ℝ} (hδ : 0 < δ) (hT0 : 0 < T0)
    (hu0 : 0 < u0) (hu0π : u0 ≤ π) (hcI : 0 < cI) (hCB : 0 ≤ CB)
    (hsep : ∀ k ∈ S, u0 ≤ |ω k - ω0| * δ)
    (hlow : ∀ b : ℕ → ℂ, cI * ∑ k ∈ S, ‖b k‖ ^ 2
      ≤ ∫ t in (0:ℝ)..T0, ‖∑ k ∈ S, b k * ex (ω k) t‖ ^ 2)
    (hup : ∀ b : ℕ → ℂ, ∫ t in (0:ℝ)..T0, ‖∑ k ∈ S, b k * ex (ω k) t‖ ^ 2
      ≤ CB * ∑ k ∈ S, ‖b k‖ ^ 2)
    (a0 : ℂ) (a : ℕ → ℂ) :
    let m0 := 1 - max (Real.cos (u0 / 2)) (1 / π)
    ‖a0‖ ^ 2 + ∑ k ∈ S, ‖a k‖ ^ 2
      ≤ (4 / (cI * m0 ^ 2) * (1 + 2 * CB / T0) + 2 / T0) *
        ∫ t in (0:ℝ)..(T0 + δ), ‖a0 * ex ω0 t + ∑ k ∈ S, a k * ex (ω k) t‖ ^ 2 := by
  intro m0
  have hm0 : 0 < m0 := m0_pos hu0 hu0π
  set f : ℝ → ℂ := fun t => a0 * ex ω0 t + ∑ k ∈ S, a k * ex (ω k) t with hf
  have hfc : Continuous f :=
    (continuous_const.mul (continuous_ex _)).add
      (continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_ex _)))
  set M := ∫ t in (0:ℝ)..(T0 + δ), ‖f t‖ ^ 2 with hM
  have hM0 : 0 ≤ M := intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity)
  have hfT0 : ∫ t in (0:ℝ)..T0, ‖f t‖ ^ 2 ≤ M :=
    intervalIntegral.integral_mono_interval le_rfl hT0.le (by linarith)
      (Filter.Eventually.of_forall (fun _ => by positivity)) ((hfc.norm.pow 2).intervalIntegrable _ _)
  -- 平均项
  set A : ℝ → ℂ := fun t => (δ⁻¹ : ℂ) * ∫ s in (0:ℝ)..δ, ex (-ω0) s * f (t + s) with hA
  have hAc : Continuous A := by
    have hG : Continuous (Function.uncurry fun t s : ℝ => ex (-ω0) s * f (t + s)) :=
      ((continuous_ex _).comp continuous_snd).mul (hfc.comp (continuous_fst.add continuous_snd))
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hG 0 δ)
  have hAb : ∫ t in (0:ℝ)..T0, ‖A t‖ ^ 2 ≤ M :=
    avg_bound hfc (continuous_ex _) (norm_ex _) hδ hT0.le
  -- g = f - A
  set b : ℕ → ℂ := fun k => a k * (1 - mult δ (ω k - ω0)) with hb
  have hg : ∀ t, f t - A t = ∑ k ∈ S, b k * ex (ω k) t := fun t => removal hδ S a ω a0 ω0 t
  have hgb : ∫ t in (0:ℝ)..T0, ‖∑ k ∈ S, b k * ex (ω k) t‖ ^ 2 ≤ 4 * M := by
    have hpt : ∀ t, ‖∑ k ∈ S, b k * ex (ω k) t‖ ^ 2 ≤ 2 * ‖f t‖ ^ 2 + 2 * ‖A t‖ ^ 2 := by
      intro t
      rw [← hg]
      have h1 := norm_sub_le (f t) (A t)
      have h2 := mul_self_le_mul_self (norm_nonneg _) h1
      nlinarith [sq_nonneg (‖f t‖ - ‖A t‖)]
    have hc1 : Continuous fun t => ‖∑ k ∈ S, b k * ex (ω k) t‖ ^ 2 :=
      ((continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_ex _))).norm.pow 2)
    have : ∫ t in (0:ℝ)..T0, ‖∑ k ∈ S, b k * ex (ω k) t‖ ^ 2
        ≤ ∫ t in (0:ℝ)..T0, (2 * ‖f t‖ ^ 2 + 2 * ‖A t‖ ^ 2) :=
      intervalIntegral.integral_mono_on hT0.le (hc1.intervalIntegrable (μ := volume) _ _)
      (((continuous_const.mul (hfc.norm.pow 2)).add (continuous_const.mul (hAc.norm.pow 2))).intervalIntegrable
        (μ := volume) _ _) (fun t _ => hpt t)
    have hsplit : ∫ t in (0:ℝ)..T0, (2 * ‖f t‖ ^ 2 + 2 * ‖A t‖ ^ 2)
        = 2 * (∫ t in (0:ℝ)..T0, ‖f t‖ ^ 2) + 2 * ∫ t in (0:ℝ)..T0, ‖A t‖ ^ 2 := by
      have i1 : IntervalIntegrable (fun t => 2 * ‖f t‖ ^ 2) volume 0 T0 :=
        (continuous_const.mul (hfc.norm.pow 2)).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun t => 2 * ‖A t‖ ^ 2) volume 0 T0 :=
        (continuous_const.mul (hAc.norm.pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [hsplit] at this
    linarith
  -- Σ|a_k|² ≤ 4M/(cI m0²)
  have hbk : ∀ k ∈ S, m0 ^ 2 * ‖a k‖ ^ 2 ≤ ‖b k‖ ^ 2 := by
    intro k hk
    have h1 := norm_one_sub_mult_ge hδ hu0 hu0π (hsep k hk)
    simp only [hb, norm_mul]
    have : m0 * ‖a k‖ ≤ ‖a k‖ * ‖1 - mult δ (ω k - ω0)‖ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    have h0 : 0 ≤ m0 * ‖a k‖ := mul_nonneg hm0.le (norm_nonneg _)
    nlinarith
  have hsumA : m0 ^ 2 * ∑ k ∈ S, ‖a k‖ ^ 2 ≤ ∑ k ∈ S, ‖b k‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hbk
  have hSum : ∑ k ∈ S, ‖a k‖ ^ 2 ≤ 4 / (cI * m0 ^ 2) * M := by
    have h1 := (hlow b).trans hgb
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  -- a0
  have ha0 : T0 * ‖a0‖ ^ 2 ≤ 2 * M + 2 * CB * ∑ k ∈ S, ‖a k‖ ^ 2 := by
    have hpt : ∀ t, ‖a0‖ ^ 2 ≤ 2 * ‖f t‖ ^ 2 + 2 * ‖∑ k ∈ S, a k * ex (ω k) t‖ ^ 2 := by
      intro t
      have e : a0 * ex ω0 t = f t - ∑ k ∈ S, a k * ex (ω k) t := by simp only [hf]; ring
      have h1 : ‖a0‖ = ‖f t - ∑ k ∈ S, a k * ex (ω k) t‖ := by
        rw [← e, norm_mul, norm_ex, mul_one]
      have := norm_sub_le (f t) (∑ k ∈ S, a k * ex (ω k) t)
      rw [h1]
      have h2 := mul_self_le_mul_self (norm_nonneg _) this
      nlinarith [sq_nonneg (‖f t‖ - ‖∑ k ∈ S, a k * ex (ω k) t‖)]
    have hc2 : Continuous fun t => ‖∑ k ∈ S, a k * ex (ω k) t‖ ^ 2 :=
      ((continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_ex _))).norm.pow 2)
    have : ∫ t in (0:ℝ)..T0, ‖a0‖ ^ 2
        ≤ ∫ t in (0:ℝ)..T0, (2 * ‖f t‖ ^ 2 + 2 * ‖∑ k ∈ S, a k * ex (ω k) t‖ ^ 2) :=
      intervalIntegral.integral_mono_on hT0.le intervalIntegrable_const
      (((continuous_const.mul (hfc.norm.pow 2)).add (continuous_const.mul hc2)).intervalIntegrable
        (μ := volume) _ _) (fun t _ => hpt t)
    have hsplit : ∫ t in (0:ℝ)..T0, (2 * ‖f t‖ ^ 2 + 2 * ‖∑ k ∈ S, a k * ex (ω k) t‖ ^ 2)
        = 2 * (∫ t in (0:ℝ)..T0, ‖f t‖ ^ 2) + 2 * ∫ t in (0:ℝ)..T0, ‖∑ k ∈ S, a k * ex (ω k) t‖ ^ 2 := by
      have i1 : IntervalIntegrable (fun t => 2 * ‖f t‖ ^ 2) volume 0 T0 :=
        (continuous_const.mul (hfc.norm.pow 2)).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun t => 2 * ‖∑ k ∈ S, a k * ex (ω k) t‖ ^ 2) volume 0 T0 :=
        (continuous_const.mul hc2).intervalIntegrable _ _
      rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [hsplit, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    have h3 := hup a
    nlinarith
  have hfin : ‖a0‖ ^ 2 ≤ (2 * M + 2 * CB * (4 / (cI * m0 ^ 2) * M)) / T0 := by
    rw [le_div_iff₀ hT0]
    have : 2 * CB * ∑ k ∈ S, ‖a k‖ ^ 2 ≤ 2 * CB * (4 / (cI * m0 ^ 2) * M) :=
      mul_le_mul_of_nonneg_left hSum (by positivity)
    linarith
  have e : (4 / (cI * m0 ^ 2) * (1 + 2 * CB / T0) + 2 / T0) * M
      = 4 / (cI * m0 ^ 2) * M + (2 * M + 2 * CB * (4 / (cI * m0 ^ 2) * M)) / T0 := by
    field_simp; ring
  rw [e]
  linarith

end InverseProblemsLean.Haraux
