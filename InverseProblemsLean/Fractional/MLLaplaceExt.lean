/-
  分数阶微积分基础设施：Mittag-Leffler 松弛函数的 Laplace 变换（全左半平面）
      ∫₀^∞ e^{-st} E_α(λ t^α) dt = s^{α-1}/(s^α - λ),   Re λ < 0，0 < α < 1，s > 0。
  MLLaplace.lean 只对 |λ| < s^α 给出（逐项积分）。这里用：
    * 能量估计 |E_α(λt^α)| ≤ 1（Re λ ≤ 0，EnergyML.lean）给出积分的一致控制；
    * 截断积分 ∫₀ⁿ 关于 λ 是整函数，且在左半平面上一致收敛 ⇒ 极限在左半平面全纯；
    * 恒等定理从小圆盘延拓到整个左半平面。
  特别地 L[E_α(-a t^α)](ζ) = ζ^{α-1}/(ζ^α + a)（含 Re a > 0 的情形）。
-/
import InverseProblemsLean.Fractional.EnergyML
import InverseProblemsLean.Fractional.MLLaplace
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay

open Real MeasureTheory Set Filter Topology Metric

namespace InverseProblemsLean.Fractional

variable {α s : ℝ}

/-- 被积函数 `e^{-st} E_α(λ t^α)`。 -/
noncomputable def lapF (α s : ℝ) (lam : ℂ) (t : ℝ) : ℂ :=
  ((Real.exp (-(s * t)) : ℝ) : ℂ) * mittagLeffler α 1 (lam * ((t ^ α : ℝ) : ℂ))

lemma continuous_lapF (hα : 0 < α) (s : ℝ) (lam : ℂ) : Continuous (lapF α s lam) := by
  unfold lapF
  refine (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
    continuous_id).neg)).mul ((continuous_mittagLeffler hα one_pos).comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_rpow_const hα.le))))

lemma norm_lapF_le (hα0 : 0 < α) (hα1 : α < 1) (s : ℝ) {lam : ℂ} (hlam : lam.re ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) : ‖lapF α s lam t‖ ≤ Real.exp (-(s * t)) := by
  unfold lapF
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have := norm_mittagLeffler_le_one hα0 hα1 hlam ht
  calc Real.exp (-(s * t)) * ‖mittagLeffler α 1 (lam * ((t ^ α : ℝ) : ℂ))‖
      ≤ Real.exp (-(s * t)) * 1 := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    _ = _ := mul_one _

lemma integrableOn_exp_Ioi (hs : 0 < s) (a : ℝ) :
    IntegrableOn (fun t => Real.exp (-(s * t))) (Ioi a) := by
  have := exp_neg_integrableOn_Ioi a hs
  simpa [neg_mul] using this

lemma integrableOn_lapF (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) {lam : ℂ} (hlam : lam.re ≤ 0)
    {a : ℝ} (ha : 0 ≤ a) : IntegrableOn (lapF α s lam) (Ioi a) := by
  refine (integrableOn_exp_Ioi hs a).mono' (continuous_lapF hα0 s lam).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  exact norm_lapF_le hα0 hα1 s hlam (ha.trans (le_of_lt ht))

/-- 截断积分关于 λ 是整函数。 -/
lemma differentiable_truncLap (hα : 0 < α) (hs : 0 ≤ s) {n : ℝ} (hn : 0 ≤ n) :
    Differentiable ℂ (fun lam => ∫ t in (0:ℝ)..n, lapF α s lam t) := by
  have hE := differentiable_mittagLeffler hα one_pos (α := α)
  have hEd : Continuous (deriv (mittagLeffler α 1)) :=
    (hE.contDiff (n := 1)).continuous_deriv le_rfl
  intro lam0
  set r := (‖lam0‖ + 1) * n ^ α
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn hEd.continuousOn
  set F' : ℂ → ℝ → ℂ := fun lam t => ((Real.exp (-(s * t)) : ℝ) : ℂ)
      * (deriv (mittagLeffler α 1) (lam * ((t ^ α : ℝ) : ℂ)) * ((t ^ α : ℝ) : ℂ))
  have hderiv : ∀ lam t, HasDerivAt (fun lam => lapF α s lam t) (F' lam t) lam := by
    intro lam t
    have h1 : HasDerivAt (fun lam : ℂ => lam * ((t ^ α : ℝ) : ℂ)) ((t ^ α : ℝ) : ℂ) lam := by
      simpa using (hasDerivAt_id lam).mul_const ((t ^ α : ℝ) : ℂ)
    have h2 := ((hE (lam * ((t ^ α : ℝ) : ℂ))).hasDerivAt.comp lam h1).const_mul
      ((Real.exp (-(s * t)) : ℝ) : ℂ)
    exact h2
  have hcF' : Continuous (F' lam0) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      continuous_id).neg)).mul ((hEd.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (Real.continuous_rpow_const hα.le)))).mul (Complex.continuous_ofReal.comp
      (Real.continuous_rpow_const hα.le)))
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun lam t => lapF α s lam t) (F' := F') (x₀ := lam0) (s := ball lam0 1)
    (bound := fun _ => D * n ^ α) (μ := volume) (a := 0) (b := n)
    (ball_mem_nhds lam0 one_pos)
    (Eventually.of_forall fun lam => (continuous_lapF hα s lam).aestronglyMeasurable)
    ((continuous_lapF hα s lam0).intervalIntegrable _ _)
    hcF'.aestronglyMeasurable
    (Eventually.of_forall fun t ht lam hlam => by
      rw [uIoc_of_le hn] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have htα : t ^ α ≤ n ^ α := Real.rpow_le_rpow ht0 ht.2 hα.le
      have htα0 : 0 ≤ t ^ α := Real.rpow_nonneg ht0 _
      have hlam' : ‖lam‖ ≤ ‖lam0‖ + 1 := by
        have := norm_le_norm_add_norm_sub' lam lam0
        rw [mem_ball, dist_eq_norm] at hlam; linarith
      have hz : lam * ((t ^ α : ℝ) : ℂ) ∈ closedBall (0:ℂ) r := by
        rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg htα0]
        exact mul_le_mul hlam' htα htα0 (by positivity)
      have hDz := hD _ hz
      have hD0 : 0 ≤ D := (norm_nonneg _).trans hDz
      simp only [F', norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg htα0]
      have he : Real.exp (-(s * t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      calc Real.exp (-(s * t)) * (‖deriv (mittagLeffler α 1) (lam * ((t ^ α : ℝ) : ℂ))‖ * t ^ α)
          ≤ 1 * (D * n ^ α) :=
            mul_le_mul he (mul_le_mul hDz htα htα0 hD0) (by positivity) zero_le_one
        _ = D * n ^ α := one_mul _)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ lam _ => hderiv lam t)
  exact hmain.2.differentiableAt


/-- Laplace 变换 `L(λ) = ∫₀^∞ e^{-st} E_α(λ t^α) dt`。 -/
noncomputable def lapL (α s : ℝ) (lam : ℂ) : ℂ := ∫ t in Ioi (0:ℝ), lapF α s lam t

lemma integral_exp_Ioi_eq (hs : 0 < s) (n : ℝ) :
    ∫ t in Ioi n, Real.exp (-(s * t)) = Real.exp (-(s * n)) / s := by
  have := integral_exp_mul_Ioi (a := -s) (by linarith) n
  simp only [neg_mul] at this
  rw [this]; field_simp

/-- 尾部估计（关于 λ 一致）。 -/
lemma tail_bound (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) {lam : ℂ} (hlam : lam.re ≤ 0)
    {n : ℝ} (hn : 0 ≤ n) :
    ‖lapL α s lam - ∫ t in (0:ℝ)..n, lapF α s lam t‖ ≤ Real.exp (-(s * n)) / s := by
  have hI0 := integrableOn_lapF hα0 hα1 hs hlam (le_refl (0:ℝ))
  have hdisj : Disjoint (Ioc (0:ℝ) n) (Ioi n) :=
    Set.disjoint_left.mpr fun x hx hx' => absurd hx.2 (not_le.mpr hx')
  have hsplit : lapL α s lam = (∫ t in Ioc (0:ℝ) n, lapF α s lam t) + ∫ t in Ioi n, lapF α s lam t := by
    unfold lapL
    rw [← Ioc_union_Ioi_eq_Ioi hn, setIntegral_union hdisj measurableSet_Ioi
      (hI0.mono_set Ioc_subset_Ioi_self) (integrableOn_lapF hα0 hα1 hs hlam hn)]
  rw [hsplit, intervalIntegral.integral_of_le hn, add_sub_cancel_left]
  calc ‖∫ t in Ioi n, lapF α s lam t‖ ≤ ∫ t in Ioi n, Real.exp (-(s * t)) := by
        refine norm_integral_le_of_norm_le (integrableOn_exp_Ioi hs n) ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
        exact norm_lapF_le hα0 hα1 s hlam (hn.trans (le_of_lt ht))
    _ = Real.exp (-(s * n)) / s := integral_exp_Ioi_eq hs n

/-- L 在左半平面全纯。 -/
lemma differentiableOn_lapL (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    DifferentiableOn ℂ (lapL α s) {lam : ℂ | lam.re < 0} := by
  have hU : IsOpen {lam : ℂ | lam.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  have hunif : TendstoUniformlyOn (fun (n : ℕ) lam => ∫ t in (0:ℝ)..(n : ℝ), lapF α s lam t)
      (lapL α s) atTop {lam : ℂ | lam.re < 0} := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht : Tendsto (fun n : ℕ => Real.exp (-(s * (n : ℝ))) / s) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => s * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop hs
      have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).div_const s
      simpa using h2
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn lam hlam
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (tail_bound hα0 hα1 hs (le_of_lt hlam) (Nat.cast_nonneg n)) hn
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (differentiable_truncLap hα0 hs.le (Nat.cast_nonneg n)).differentiableOn) hU

/-- **Laplace 变换（全左半平面）**：Re λ < 0 ⇒ `∫₀^∞ e^{-st} E_α(λt^α) dt = s^{α-1}/(s^α - λ)`。 -/
theorem laplace_mittagLeffler_left (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) {lam : ℂ}
    (hlam : lam.re < 0) :
    lapL α s lam = ((s ^ (α - 1) : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) - lam) := by
  obtain ⟨U, hUdef⟩ : ∃ U : Set ℂ, U = {lam : ℂ | lam.re < 0} := ⟨_, rfl⟩
  have hU : IsOpen U := by rw [hUdef]; exact isOpen_lt Complex.continuous_re continuous_const
  have hUc : IsPreconnected U := by rw [hUdef]; exact (convex_halfSpace_re_lt 0).isPreconnected
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hden : ∀ lam ∈ U, ((s ^ α : ℝ) : ℂ) - lam ≠ 0 := by
    intro lam hl h
    have := congrArg Complex.re h
    simp at this
    rw [hUdef, Set.mem_setOf_eq] at hl
    linarith
  obtain ⟨f, hfdef⟩ : ∃ f : ℂ → ℂ,
      f = fun lam => lapL α s lam - ((s ^ (α - 1) : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) - lam) := ⟨_, rfl⟩
  have hf : DifferentiableOn ℂ f U := by
    rw [hfdef]
    refine (hUdef ▸ differentiableOn_lapL hα0 hα1 hs).sub ?_
    intro x hx
    have hne := hden x hx
    have h1 : DifferentiableAt ℂ (fun lam : ℂ => ((s ^ α : ℝ) : ℂ) - lam) x :=
      (differentiableAt_const _).sub differentiableAt_id
    exact ((h1.inv hne).const_mul ((s ^ (α - 1) : ℝ) : ℂ)).differentiableWithinAt.congr
      (fun y _ => div_eq_mul_inv _ _) (div_eq_mul_inv _ _)
  have hfa : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  -- 在 λ₀ = -s^α/2 附近 f = 0（由 |λ| < s^α 的公式）
  obtain ⟨lam0, hl0⟩ : ∃ lam0 : ℂ, lam0 = ((-(s ^ α) / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hlam0 : lam0 ∈ U := by
    rw [hUdef, Set.mem_setOf_eq, hl0, Complex.ofReal_re]; linarith
  have hev : f =ᶠ[𝓝 lam0] 0 := by
    have hball : ball lam0 (s ^ α / 2) ∈ 𝓝 lam0 := ball_mem_nhds _ (by linarith)
    filter_upwards [hball] with lam hl
    rw [mem_ball, dist_eq_norm] at hl
    have hnorm : ‖lam‖ < s ^ α := by
      have h1 := norm_le_norm_add_norm_sub' lam lam0
      have h2 : ‖lam0‖ = s ^ α / 2 := by
        rw [hl0, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_neg (by linarith)]; ring
      linarith
    have h := laplace_mittagLeffler hα0 one_pos hs hnorm
    rw [hfdef, Pi.zero_apply, sub_eq_zero]
    unfold lapL lapF
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [sub_self, Real.rpow_zero, one_mul]
  have := hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hlam0 hev
    (show lam ∈ U by rw [hUdef]; exact hlam)
  rw [hfdef, Pi.zero_apply] at this
  exact sub_eq_zero.mp this

end InverseProblemsLean.Fractional
