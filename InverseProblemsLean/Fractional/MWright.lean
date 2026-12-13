/-
  分数阶微积分基础设施 · M-Wright 表示的归约

  E_α(-ix) 是 M-Wright 分布的特征函数。其中真正深的事实是
      (★) 存在 [0,∞) 上的概率密度 M，使 ∫_0^∞ e^{-sr} M(r) dr = E_α(-s)（s > 0）
  （等价于 Pollard 定理：E_α(-s) 完全单调）。本文件把 (★) 作为结构 `IsMWrightDensity`
  的假设，严格推出其余全部内容：
    * `mittagLeffler_neg_I_mul_eq_integral`：E_α(-ix) = ∫ e^{-ixr} M(r) dr
      （右半平面上的全纯性 + 恒等定理 + 到虚轴的连续延拓）；
    * `norm_mittagLeffler_neg_I_mul_le`：|E_α(-ix)| ≤ 1；
    * `re_one_sub_mittagLeffler_pos`：Re(1 - E_α(-ix)) > 0，x ≠ 0；
    * `tendsto_mittagLeffler_neg_I_mul`：E_α(-ix) → 0（x → ∞，Riemann–Lebesgue）；
    * `exists_lower_bound`：inf_{x ≥ x₀} |1 - E_α(-ix)| > 0。
-/
import InverseProblemsLean.Fractional.MLSpecial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Complex.Convex

open Real MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Fractional

/-- **(★) M-Wright 型密度**：[0,∞) 上的概率密度，其 Laplace 变换为 `E_α(-s)`。 -/
structure IsMWrightDensity (α : ℝ) (Mw : ℝ → ℝ) : Prop where
  meas : Measurable Mw
  nonneg : ∀ r, 0 ≤ Mw r
  zero_neg : ∀ r, r < 0 → Mw r = 0
  integrable : Integrable Mw
  total : ∫ r, Mw r = 1
  laplace : ∀ s : ℝ, 0 < s →
    ∫ r : ℝ, Complex.exp (-((s : ℂ) * (r : ℂ))) * (Mw r : ℂ) = mittagLeffler α 1 (-(s : ℂ))

variable {α : ℝ} {Mw : ℝ → ℝ}

/-- Laplace 变换 `Φ(z) = ∫ e^{-zr} M(r) dr`。 -/
noncomputable def laplaceM (Mw : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ r : ℝ, Complex.exp (-(z * (r : ℂ))) * (Mw r : ℂ)

lemma measurable_laplace_kernel (hM : IsMWrightDensity α Mw) (z : ℂ) :
    Measurable fun r : ℝ => Complex.exp (-(z * r)) * (Mw r : ℂ) :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg).measurable.mul
    (Complex.measurable_ofReal.comp hM.meas)

lemma norm_laplace_kernel_le (hM : IsMWrightDensity α Mw) {z : ℂ} (hz : 0 ≤ z.re) (r : ℝ) :
    ‖Complex.exp (-(z * r)) * (Mw r : ℂ)‖ ≤ Mw r := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [hM.zero_neg r hr]; simp
  · rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hM.nonneg r)]
    have h1 : (-(z * (r : ℂ))).re = -(z.re * r) := by simp [Complex.mul_re]
    rw [h1]
    have h2 : Real.exp (-(z.re * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [hM.nonneg r]

lemma integrable_laplace_kernel (hM : IsMWrightDensity α Mw) {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable fun r : ℝ => Complex.exp (-(z * r)) * (Mw r : ℂ) :=
  hM.integrable.mono' (measurable_laplace_kernel hM z).aestronglyMeasurable
    (Eventually.of_forall (norm_laplace_kernel_le hM hz))

/-- Φ 在右半平面上全纯。 -/
lemma differentiableOn_laplaceM (hM : IsMWrightDensity α Mw) :
    DifferentiableOn ℂ (laplaceM Mw) {z : ℂ | 0 < z.re} := by
  unfold laplaceM
  intro z0 hz0
  have hz0 : 0 < z0.re := hz0
  set ε := z0.re / 2 with hε_def
  have hε : 0 < ε := by positivity
  have hbound : ∀ r : ℝ, ∀ z ∈ Metric.ball z0 ε,
      ‖Complex.exp (-(z * r)) * (-(r : ℂ)) * (Mw r : ℂ)‖ ≤ Mw r / ε := by
    intro r z hz
    rcases lt_or_ge r 0 with hr | hr
    · rw [hM.zero_neg r hr]; simp
    have hre : ε < z.re := by
      have h1 := Complex.abs_re_le_norm (z - z0)
      rw [Metric.mem_ball, dist_eq_norm] at hz
      rw [Complex.sub_re] at h1
      have := abs_lt.mp (lt_of_le_of_lt h1 hz)
      linarith [this.1]
    rw [norm_mul, norm_mul, Complex.norm_exp, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg (hM.nonneg r)]
    have h1 : (-(z * (r : ℂ))).re = -(z.re * r) := by simp [Complex.mul_re]
    rw [h1]
    have e1 : Real.exp (-(z.re * r)) ≤ Real.exp (-(ε * r)) := Real.exp_le_exp.mpr (by nlinarith)
    have e2 : ε * r ≤ Real.exp (ε * r) := by linarith [Real.add_one_le_exp (ε * r)]
    have e3 : Real.exp (-(ε * r)) * Real.exp (ε * r) = 1 := by rw [← Real.exp_add]; simp
    have e4 : Real.exp (-(ε * r)) * (ε * r) ≤ 1 := by
      rw [← e3]; exact mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le
    have e5 : Real.exp (-(z.re * r)) * r ≤ 1 / ε := by
      rw [le_div_iff₀ hε]
      nlinarith [Real.exp_pos (-(z.re * r)), Real.exp_pos (-(ε * r))]
    calc Real.exp (-(z.re * r)) * r * Mw r ≤ 1 / ε * Mw r :=
          mul_le_mul_of_nonneg_right e5 (hM.nonneg r)
      _ = Mw r / ε := by ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z (r : ℝ) => Complex.exp (-(z * r)) * (Mw r : ℂ))
    (F' := fun z (r : ℝ) => Complex.exp (-(z * r)) * (-(r : ℂ)) * (Mw r : ℂ))
    (x₀ := z0) (bound := fun r => Mw r / ε) (s := Metric.ball z0 ε)
    (Metric.ball_mem_nhds z0 hε)
    (Eventually.of_forall fun z => (measurable_laplace_kernel hM z).aestronglyMeasurable)
    (integrable_laplace_kernel hM hz0.le)
    (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg).mul
      (Complex.continuous_ofReal.neg)).measurable.mul
      (Complex.measurable_ofReal.comp hM.meas)).aestronglyMeasurable
    (Eventually.of_forall fun r z hz => hbound r z hz)
    (hM.integrable.div_const ε)
    (Eventually.of_forall fun r z _ => by
      have hd : HasDerivAt (fun x : ℂ => x * -(r : ℂ)) (-(r : ℂ)) z := hasDerivAt_mul_const _
      have hfun : (fun x : ℂ => x * -(r : ℂ)) = fun x => -(x * (r : ℂ)) := by funext x; ring
      rw [hfun] at hd
      exact hd.cexp.mul_const (Mw r : ℂ))
  exact key.2.differentiableAt.differentiableWithinAt

/-- 在右半平面上 `Φ(z) = E_α(-z)`（恒等定理）。 -/
lemma laplaceM_eq (hα : 0 < α) (hM : IsMWrightDensity α Mw) :
    ∀ z : ℂ, 0 < z.re → laplaceM Mw z = mittagLeffler α 1 (-z) := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf := (differentiableOn_laplaceM hM).analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => mittagLeffler α 1 (-z)) {z : ℂ | 0 < z.re} :=
    fun z _ => (analyticOnNhd_mittagLeffler hα one_pos (-z) (mem_univ _)).comp analyticAt_id.neg
  -- 实轴上的点列 1 + 1/(n+1) → 1
  set u : ℕ → ℂ := fun n => (((1 + 1 / ((n : ℝ) + 1)) : ℝ) : ℂ) with hu
  have hut : Tendsto u atTop (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h := (tendsto_const_nhds (x := (1:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ => (((1 + 1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop
          (𝓝 (((1:ℝ) + 0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp h
      rw [add_zero, Complex.ofReal_one] at h2
      exact h2
    · simp only [hu, mem_compl_iff, mem_singleton_iff]
      intro h
      have h' : (1 + 1 / ((n : ℝ) + 1)) = 1 := by exact_mod_cast h
      have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), laplaceM Mw z = mittagLeffler α 1 (-z) := by
    refine hut.frequently (Frequently.of_forall fun n => ?_)
    have hs : (0:ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
    exact hM.laplace _ hs
  have heq := hf.eqOn_of_preconnected_of_frequently_eq hg
    (convex_halfSpace_re_gt (0:ℝ)).isPreconnected (by simp : (1:ℂ) ∈ {z : ℂ | 0 < z.re}) hfreq
  exact fun z hz => heq hz

/-- **E_α(-ix) = ∫ e^{-ixr} M(r) dr**（由 (★) 推出）。 -/
theorem mittagLeffler_neg_I_mul_eq_integral (hα : 0 < α) (hM : IsMWrightDensity α Mw) (x : ℝ) :
    mittagLeffler α 1 (-(Complex.I * x))
      = ∫ r : ℝ, Complex.exp (-((Complex.I * x) * (r : ℂ))) * (Mw r : ℂ) := by
  set z0 : ℂ := Complex.I * x with hz0
  set u : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + z0 with hu
  have hut : Tendsto u atTop (𝓝 z0) := by
    have h := ((Complex.continuous_ofReal.tendsto 0).comp
      tendsto_one_div_add_atTop_nhds_zero_nat).add_const z0
    simpa [hu] using h
  have hure : ∀ n, 0 < (u n).re := by
    intro n; simp only [hu, hz0, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]
    have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hcont : ContinuousWithinAt (laplaceM Mw) {z : ℂ | 0 ≤ z.re} z0 := by
    unfold laplaceM
    apply continuousWithinAt_of_dominated (bound := Mw)
    · exact Eventually.of_forall fun z => (measurable_laplace_kernel hM z).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact Eventually.of_forall (norm_laplace_kernel_le hM hz)
    · exact hM.integrable
    · exact Eventually.of_forall fun r =>
        ((Complex.continuous_exp.comp (continuous_id.mul continuous_const).neg).mul
          continuous_const).continuousWithinAt
  have h1 : Tendsto (fun n => laplaceM Mw (u n)) atTop (𝓝 (laplaceM Mw z0)) :=
    hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hut, Eventually.of_forall fun n => (hure n).le⟩)
  have h2 : Tendsto (fun n => mittagLeffler α 1 (-(u n))) atTop (𝓝 (mittagLeffler α 1 (-z0))) :=
    ((continuous_mittagLeffler hα one_pos).tendsto _).comp hut.neg
  have heq : (fun n => laplaceM Mw (u n)) = fun n => mittagLeffler α 1 (-(u n)) :=
    funext fun n => laplaceM_eq hα hM (u n) (hure n)
  rw [heq] at h1
  exact tendsto_nhds_unique h2 h1

/-- `|E_α(-ix)| ≤ 1`。 -/
theorem norm_mittagLeffler_neg_I_mul_le (hα : 0 < α) (hM : IsMWrightDensity α Mw) (x : ℝ) :
    ‖mittagLeffler α 1 (-(Complex.I * x))‖ ≤ 1 := by
  rw [mittagLeffler_neg_I_mul_eq_integral hα hM x, ← hM.total]
  apply norm_integral_le_of_norm_le hM.integrable
  exact Eventually.of_forall (norm_laplace_kernel_le hM (by simp))

/-- `Re(1 - E_α(-ix)) = ∫ (1 - cos(xr)) M(r) dr > 0`（x ≠ 0）。 -/
theorem re_one_sub_mittagLeffler_pos (hα : 0 < α) (hM : IsMWrightDensity α Mw) {x : ℝ}
    (hx : x ≠ 0) : 0 < (1 - mittagLeffler α 1 (-(Complex.I * x))).re := by
  -- 实部的积分表示
  have hre : ∀ r : ℝ, (Complex.exp (-((Complex.I * x) * r)) * (Mw r : ℂ)).re
      = Real.cos (x * r) * Mw r := by
    intro r
    have e : -((Complex.I * x) * (r : ℂ)) = ((-(x * r) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Real.cos_neg]
  have hint := integrable_laplace_kernel hM (z := Complex.I * x) (by simp)
  have hval : (1 - mittagLeffler α 1 (-(Complex.I * x))).re
      = ∫ r, (1 - Real.cos (x * r)) * Mw r := by
    rw [mittagLeffler_neg_I_mul_eq_integral hα hM x, Complex.sub_re, Complex.one_re]
    conv_lhs => rw [← hM.total]
    have h1 := integral_re hint
    simp only [RCLike.re_to_complex] at h1
    rw [← h1]
    simp_rw [hre]
    rw [← integral_sub hM.integrable]
    · congr 1; funext r; ring
    · exact (hM.integrable.mono' ((Real.continuous_cos.comp (continuous_const.mul
        continuous_id)).measurable.mul hM.meas).aestronglyMeasurable
        (Eventually.of_forall fun r => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hM.nonneg r)]
          exact mul_le_of_le_one_left (hM.nonneg r) (Real.abs_cos_le_one _)))
  rw [hval]
  -- 正性
  set f : ℝ → ℝ := fun r => (1 - Real.cos (x * r)) * Mw r with hf
  have hfm : Measurable f :=
    ((measurable_const.sub (Real.continuous_cos.comp (continuous_const.mul
      continuous_id)).measurable)).mul hM.meas
  have hfnn : 0 ≤ᵐ[volume] f := Eventually.of_forall fun r => by
    simp only [Pi.zero_apply, hf]
    exact mul_nonneg (by linarith [Real.cos_le_one (x * r)]) (hM.nonneg r)
  have hfint : Integrable f := by
    refine (hM.integrable.const_mul 2).mono' hfm.aestronglyMeasurable
      (Eventually.of_forall fun r => ?_)
    simp only [hf, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hM.nonneg r)]
    have : |1 - Real.cos (x * r)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [Real.cos_le_one (x * r), Real.neg_one_le_cos (x * r)]
    exact mul_le_mul_of_nonneg_right this (hM.nonneg r)
  rw [integral_pos_iff_support_of_nonneg_ae hfnn hfint]
  -- support M ⊆ support f ∪ Z，Z = {r : cos(xr) = 1} 可数
  set Z : Set ℝ := Set.range (fun n : ℤ => (n : ℝ) * (2 * π) / x) with hZ
  have hZ0 : volume Z = 0 := (Set.countable_range _).measure_zero volume
  have hsub : Function.support Mw ⊆ Function.support f ∪ Z := by
    intro r hr
    by_cases hc : Real.cos (x * r) = 1
    · right
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hc
      exact ⟨n, by show (n : ℝ) * (2 * π) / x = r; rw [hn]; field_simp⟩
    · left
      simp only [Function.mem_support, hf] at hr ⊢
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hc)) hr
  have hMpos : 0 < volume (Function.support Mw) := by
    rw [pos_iff_ne_zero]
    intro h0
    have hae : Mw =ᵐ[volume] 0 := by
      have := measure_eq_zero_iff_ae_notMem.mp h0
      filter_upwards [this] with r hr
      simpa [Function.mem_support] using hr
    have := hM.total
    rw [integral_congr_ae hae] at this
    simp at this
  by_contra hcon
  push Not at hcon
  have h0 : volume (Function.support f) = 0 := le_antisymm hcon bot_le
  have : volume (Function.support Mw) ≤ 0 :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [h0, hZ0, add_zero]))
  exact absurd hMpos (not_lt.mpr this)

/-- **E_α(-ix) → 0**（x → ∞；Riemann–Lebesgue 引理）。 -/
theorem tendsto_mittagLeffler_neg_I_mul (hα : 0 < α) (hM : IsMWrightDensity α Mw) :
    Tendsto (fun x : ℝ => mittagLeffler α 1 (-(Complex.I * x))) atTop (𝓝 0) := by
  have h := Real.tendsto_integral_exp_smul_cocompact (fun r : ℝ => (Mw r : ℂ))
  have h2 : Tendsto (fun x : ℝ => x / (2 * π)) atTop (cocompact ℝ) :=
    (tendsto_id.atTop_div_const (by positivity)).mono_right atTop_le_cocompact
  refine (h.comp h2).congr (fun x => ?_)
  simp only [Function.comp]
  rw [mittagLeffler_neg_I_mul_eq_integral hα hM x]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 1
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have e : (2 * π * -(r * (x / (2 * π))) : ℝ) = -(x * r) := by field_simp
  rw [e]; push_cast; ring_nf

/-- 对 `x₀ > 0`，`inf_{x ≥ x₀} |1 - E_α(-ix)| > 0`。 -/
theorem exists_lower_bound (hα : 0 < α) (hM : IsMWrightDensity α Mw) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ m > 0, ∀ x, x₀ ≤ x → m ≤ ‖1 - mittagLeffler α 1 (-(Complex.I * x))‖ := by
  set h : ℝ → ℝ := fun x => ‖1 - mittagLeffler α 1 (-(Complex.I * x))‖ with hh
  have hc : Continuous h := continuous_norm.comp (continuous_const.sub
    ((continuous_mittagLeffler hα one_pos).comp
      (continuous_const.mul Complex.continuous_ofReal).neg))
  have hpos : ∀ x, x ≠ 0 → 0 < h x := fun x hx =>
    lt_of_lt_of_le (re_one_sub_mittagLeffler_pos hα hM hx) (Complex.re_le_norm _)
  have hlim : Tendsto h atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1:ℂ))).sub (tendsto_mittagLeffler_neg_I_mul hα hM)).norm
    simpa [hh] using this
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ) < 1)))
  set X' := max X x₀ with hX'
  obtain ⟨xm, hxm, hmin⟩ := (isCompact_Icc (a := x₀) (b := X')).exists_isMinOn
    (nonempty_Icc.mpr (le_max_right _ _)) hc.continuousOn
  refine ⟨min (h xm) (1/2), lt_min (hpos xm (by linarith [hxm.1])) (by norm_num), fun x hx => ?_⟩
  by_cases hxX : x ≤ X'
  · exact (min_le_left _ _).trans (isMinOn_iff.mp hmin x ⟨hx, hxX⟩)
  · have hxX2 : X ≤ x := le_of_lt (lt_of_le_of_lt (le_max_left _ _) (not_le.mp hxX))
    exact (min_le_right _ _).trans (le_of_lt (hX x hxX2))

end InverseProblemsLean.Fractional
