/-
  分数阶微积分基础设施 · 非齐次分数阶方程的 Duhamel 公式

  对有界可测的 q，定义
      w(t) = ∫_0^t (t-s)^{α-1} E_{α,α}(μ (t-s)^α) q(s) ds。
  本文件证明 w 满足积分方程
      w = μ I^α w + I^α q            （t > 0），
  即 ∂^α w = μ w + q、w(0) = 0 的积分形式。结合 `mittagLeffler_integral_eq`（齐次部分）
  与 `volterra_unique`（唯一性），这给出
  ∂^α w = μ w + q 的完整解公式。

  证明路线：
    1. 把核展开成级数，w(t) = Σ_n μⁿ I^{(n+1)α} q(t)（`duhamel_eq_tsum`）；
    2. 由半群性，I^α w(t) = Σ_n μⁿ I^{(n+2)α} q(t)（`rlIntegral_duhamel`）；
    3. 级数移位即得积分方程（`duhamel_integral_eq`）。
  其中用到 s ↦ I^β q(s) 的可测性（`exists_measurable_rlIntegral`）。
-/
import InverseProblemsLean.Fractional.Volterra
import Mathlib.MeasureTheory.Integral.Prod

open Real MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Fractional

/-! ## 辅助结论 -/

/-- `Σ xⁿ/Γ(αn+β)` 收敛（x ≥ 0）。 -/
lemma summable_ml_real {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 ≤ x) :
    Summable fun n : ℕ => (Real.Gamma (α * n + β))⁻¹ * x ^ n := by
  have h := (mlSeries α β).summable_norm_mul_pow (r := Real.toNNReal x)
    (by rw [mlSeries_radius hα hβ]; exact ENNReal.coe_lt_top)
  simp only [mlSeries, FormalMultilinearSeries.ofScalars_norm,
    Real.coe_toNNReal _ hx, norm_mlCoeff hα hβ] at h
  exact h

/-- `(t-s)^p` 在 `[0,t]` 上可积（p > -1）。 -/
lemma intervalIntegrable_sub_rpow {p t : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun s => (t - s) ^ p) volume 0 t := by
  have := (intervalIntegral.intervalIntegrable_rpow' (a := t - 0) (b := t - t) hp).comp_sub_left t
  simpa using this

/-- 当 `0 < s ≤ t`：`‖I^β q(s)‖ ≤ M t^β/Γ(β+1)`。 -/
lemma norm_rlIntegral_le_of_le {β s t M : ℝ} (hβ : 0 < β) (hs : 0 < s) (hst : s ≤ t)
    {q : ℝ → ℂ} (hqb : ∀ r, ‖q r‖ ≤ M) :
    ‖rlIntegral β q s‖ ≤ M * t ^ β / Real.Gamma (β + 1) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hqb 0)
  refine (norm_rlIntegral_le hβ hs hqb).trans ?_
  have hG := Real.Gamma_pos_of_pos (by linarith : 0 < β + 1)
  apply div_le_div_of_nonneg_right _ hG.le
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hst hβ.le) hM

/-- `s ↦ I^β q(s)` 在 `[0,∞)` 上与一个可测函数一致。 -/
theorem exists_measurable_rlIntegral (β : ℝ) {q : ℝ → ℂ} (hq : Measurable q) :
    ∃ g : ℝ → ℂ, Measurable g ∧ ∀ s, 0 ≤ s → rlIntegral β q s = g s := by
  set H : ℝ × ℝ → ℂ := fun p => if 0 < p.2 ∧ p.2 ≤ p.1 then
    (((p.1 - p.2) ^ (β - 1) : ℝ) : ℂ) * q p.2 else 0 with hH
  have hHm : Measurable H := by
    refine Measurable.ite (p := fun x : ℝ × ℝ => 0 < x.2 ∧ x.2 ≤ x.1) ?_ ?_ ?_
    · exact (measurableSet_lt (measurable_const : Measurable fun _ : ℝ × ℝ => (0:ℝ)) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    · exact (Complex.measurable_ofReal.comp (by fun_prop)).mul (hq.comp measurable_snd)
    · exact measurable_const
  refine ⟨fun s => (((Real.Gamma β)⁻¹ : ℝ) : ℂ) * ∫ r, H (s, r),
    (hHm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.const_mul _, ?_⟩
  intro s hs
  unfold rlIntegral
  congr 1
  rw [intervalIntegral.integral_of_le hs, ← integral_indicator measurableSet_Ioc]
  congr 1
  funext r
  by_cases h : r ∈ Ioc (0:ℝ) s
  · rw [indicator_of_mem h]; simp [hH, h.1, h.2]
  · rw [indicator_of_notMem h]
    simp only [hH]
    split_ifs with h'
    · exact absurd ⟨h'.1, h'.2⟩ h
    · rfl

/-! ## Duhamel 项 -/

/-- Duhamel 项 `w(t) = ∫_0^t (t-s)^{α-1} E_{α,α}(μ (t-s)^α) q(s) ds`。 -/
noncomputable def duhamel (α : ℝ) (μ : ℂ) (q : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in (0:ℝ)..t, (((t - s) ^ (α - 1) : ℝ) : ℂ)
    * mittagLeffler α α (μ * (((t - s) ^ α : ℝ) : ℂ)) * q s

/-- **级数表示** `w(t) = Σ_n μⁿ I^{(n+1)α} q(t)`（t > 0）。 -/
theorem duhamel_eq_tsum {α M t : ℝ} (hα : 0 < α) (ht : 0 < t) (μ : ℂ) {q : ℝ → ℂ}
    (hq : Measurable q) (hqb : ∀ r, ‖q r‖ ≤ M) :
    duhamel α μ q t = ∑' n : ℕ, μ ^ n * rlIntegral (((n + 1 : ℕ) : ℝ) * α) q t := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hqb 0)
  set p : ℕ → ℝ := fun n => α * n + α - 1 with hp
  have hp1 : ∀ n, -1 < p n := fun n => by
    simp only [hp]; have : 0 ≤ α * (n : ℝ) := by positivity
    linarith
  set F : ℕ → ℝ → ℂ := fun n s =>
    (mlCoeff α α n * μ ^ n) * ((((t - s) ^ p n : ℝ) : ℂ) * q s) with hF
  -- 逐点展开（s ∈ (0,t)）
  have hpt : ∀ᵐ s ∂(volume.restrict (Ioc (0:ℝ) t)),
      (((t - s) ^ (α - 1) : ℝ) : ℂ) * mittagLeffler α α (μ * (((t - s) ^ α : ℝ) : ℂ)) * q s
        = ∑' n, F n s := by
    have hne : ∀ᵐ s ∂(volume.restrict (Ioc (0:ℝ) t)), s ∉ ({t} : Set ℝ) :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton t))
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with s hst hs
    have hts : 0 < t - s := by
      have : s ≠ t := fun h => hst (by rw [h]; rfl)
      have := lt_of_le_of_ne hs.2 this
      linarith
    rw [mittagLeffler_eq_tsum, ← tsum_mul_left, ← tsum_mul_right]
    congr 1; funext n
    simp only [hF, hp]
    have hpow : (((t - s) ^ α : ℝ) ^ n : ℝ) = (t - s) ^ (α * n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hts.le]
    have hcomb : (t - s) ^ (α - 1) * (t - s) ^ (α * (n : ℝ)) = (t - s) ^ (α * n + α - 1) := by
      rw [← Real.rpow_add hts]; ring_nf
    rw [mul_pow, ← Complex.ofReal_pow, hpow, ← hcomb]
    push_cast
    ring
  -- 每项可积
  have hFm : ∀ n, Measurable (F n) := fun n => by
    simp only [hF]
    exact measurable_const.mul ((Complex.measurable_ofReal.comp (by fun_prop)).mul hq)
  have hbound : ∀ n, ∀ s ∈ Ioc (0:ℝ) t, ‖F n s‖ ≤ ‖mlCoeff α α n * μ ^ n‖ * ((t - s) ^ p n * M) := by
    intro n s hs
    simp only [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith [hs.2] : 0 ≤ t - s) _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left (hqb s) (Real.rpow_nonneg (by linarith [hs.2]) _)
  have hgint : ∀ n, IntegrableOn (fun s => ‖mlCoeff α α n * μ ^ n‖ * ((t - s) ^ p n * M))
      (Ioc 0 t) := fun n =>
    (((intervalIntegrable_sub_rpow (t := t) (hp1 n)).1).mul_const M).const_mul _
  have hFint : ∀ n, Integrable (F n) (volume.restrict (Ioc 0 t)) := fun n => by
    refine (hgint n).mono' (hFm n).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hbound n s hs
  -- 范数积分可和
  have hval : ∀ n, ∫ s in Ioc (0:ℝ) t, (t - s) ^ p n = t ^ (p n + 1) / (p n + 1) := by
    intro n
    rw [← intervalIntegral.integral_of_le ht.le]
    have := integral_rl_one (β := p n + 1) (by linarith [hp1 n]) ht
    simpa using this
  have hsumN : Summable fun n => ∫ s in Ioc 0 t, ‖F n s‖ := by
    have hbase := (summable_ml_real hα (by linarith : 0 < α + 1)
      (by positivity : (0:ℝ) ≤ ‖μ‖ * t ^ α)).mul_left (M * t ^ α)
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun s => norm_nonneg _) (fun n => ?_)
      hbase
    calc ∫ s in Ioc 0 t, ‖F n s‖
        ≤ ∫ s in Ioc 0 t, ‖mlCoeff α α n * μ ^ n‖ * ((t - s) ^ p n * M) :=
          setIntegral_mono_on (hFint n).norm (hgint n) measurableSet_Ioc (hbound n)
      _ = ‖mlCoeff α α n * μ ^ n‖ * M * (t ^ (p n + 1) / (p n + 1)) := by
          rw [integral_const_mul, integral_mul_const, hval]; ring
      _ = M * t ^ α * ((Real.Gamma (α * n + (α + 1)))⁻¹ * (‖μ‖ * t ^ α) ^ n) := by
          have hpos : 0 < α * (n : ℝ) + α := by positivity
          have hΓ : Real.Gamma (α * n + (α + 1)) = (α * n + α) * Real.Gamma (α * n + α) := by
            rw [show α * (n : ℝ) + (α + 1) = (α * n + α) + 1 by ring,
              Real.Gamma_add_one hpos.ne']
          have hG := Real.Gamma_pos_of_pos hpos
          have htp : t ^ (p n + 1) = t ^ α * (t ^ α) ^ n := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
            simp only [hp]; ring_nf
          rw [norm_mul, norm_pow, norm_mlCoeff hα hα, hΓ, htp,
            show p n + 1 = α * n + α by simp only [hp]; ring]
          field_simp
          ring
  -- 交换积分与求和
  have hHas := hasSum_integral_of_summable_integral_norm hFint hsumN
  unfold duhamel
  rw [intervalIntegral.integral_of_le ht.le, integral_congr_ae hpt, ← hHas.tsum_eq]
  congr 1; funext n
  simp only [hF]
  rw [integral_const_mul]
  unfold rlIntegral
  rw [intervalIntegral.integral_of_le ht.le]
  have hexp : ((n + 1 : ℕ) : ℝ) * α - 1 = p n := by simp only [hp]; push_cast; ring
  rw [hexp]
  have hG : 0 < Real.Gamma (α * n + α) := Real.Gamma_pos_of_pos (by positivity)
  have hG' : Real.Gamma (((n + 1 : ℕ) : ℝ) * α) = Real.Gamma (α * n + α) := by
    congr 1; push_cast; ring
  rw [hG']
  unfold mlCoeff
  have hG0 : ((Real.Gamma (α * n + α) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  push_cast
  field_simp

/-- **I^α 作用于 Duhamel 项**：`I^α w(t) = Σ_n μⁿ I^{(n+2)α} q(t)`（t > 0）。 -/
theorem rlIntegral_duhamel {α M t : ℝ} (hα : 0 < α) (ht : 0 < t) (μ : ℂ) {q : ℝ → ℂ}
    (hq : Measurable q) (hqb : ∀ r, ‖q r‖ ≤ M) :
    rlIntegral α (duhamel α μ q) t
      = ∑' n : ℕ, μ ^ n * rlIntegral (((n + 2 : ℕ) : ℝ) * α) q t := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hqb 0)
  -- 可测代表
  have hg : ∀ n : ℕ, ∃ g : ℝ → ℂ, Measurable g ∧
      ∀ s, 0 ≤ s → rlIntegral (((n + 1 : ℕ) : ℝ) * α) q s = g s :=
    fun n => exists_measurable_rlIntegral _ hq
  choose g hgm hgeq using hg
  set B : ℕ → ℝ := fun n => M * t ^ (((n + 1 : ℕ) : ℝ) * α)
    / Real.Gamma (((n + 1 : ℕ) : ℝ) * α + 1) with hB
  have hgb : ∀ n, ∀ s ∈ Ioc (0:ℝ) t, ‖g n s‖ ≤ B n := by
    intro n s hs
    rw [← hgeq n s hs.1.le]
    exact norm_rlIntegral_le_of_le (by positivity) hs.1 hs.2 hqb
  set G : ℕ → ℝ → ℂ := fun n s => (((t - s) ^ (α - 1) : ℝ) : ℂ) * (μ ^ n * g n s) with hG
  -- 逐点：被积函数 = Σ G n
  have hpt : ∀ s ∈ Ioc (0:ℝ) t,
      (((t - s) ^ (α - 1) : ℝ) : ℂ) * duhamel α μ q s = ∑' n, G n s := by
    intro s hs
    rw [duhamel_eq_tsum hα hs.1 μ hq hqb, ← tsum_mul_left]
    congr 1; funext n
    simp only [hG]
    rw [hgeq n s hs.1.le]
  -- 可积与控制
  have hGm : ∀ n, Measurable (G n) := fun n => by
    simp only [hG]
    exact (Complex.measurable_ofReal.comp (by fun_prop)).mul (measurable_const.mul (hgm n))
  have hkint : IntegrableOn (fun s => (t - s) ^ (α - 1)) (Ioc 0 t) :=
    (intervalIntegrable_sub_rpow (t := t) (by linarith : -1 < α - 1)).1
  have hbound : ∀ n, ∀ s ∈ Ioc (0:ℝ) t, ‖G n s‖ ≤ (t - s) ^ (α - 1) * (‖μ‖ ^ n * B n) := by
    intro n s hs
    simp only [hG, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith [hs.2] : 0 ≤ t - s) _)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith [hs.2]) _)
    exact mul_le_mul_of_nonneg_left (hgb n s hs) (by positivity)
  have hGint : ∀ n, Integrable (G n) (volume.restrict (Ioc 0 t)) := fun n => by
    refine (hkint.mul_const (‖μ‖ ^ n * B n)).mono' (hGm n).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hbound n s hs
  have hkval : ∫ s in Ioc (0:ℝ) t, (t - s) ^ (α - 1) = t ^ α / α := by
    rw [← intervalIntegral.integral_of_le ht.le]; exact integral_rl_one hα ht
  have hsumN : Summable fun n => ∫ s in Ioc 0 t, ‖G n s‖ := by
    have hbase := (summable_ml_real hα (by linarith : 0 < α + 1)
      (by positivity : (0:ℝ) ≤ ‖μ‖ * t ^ α)).mul_left (M * t ^ α * (t ^ α / α))
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun s => norm_nonneg _) (fun n => ?_)
      hbase
    calc ∫ s in Ioc 0 t, ‖G n s‖
        ≤ ∫ s in Ioc 0 t, (t - s) ^ (α - 1) * (‖μ‖ ^ n * B n) :=
          setIntegral_mono_on (hGint n).norm (hkint.mul_const _) measurableSet_Ioc (hbound n)
      _ = (t ^ α / α) * (‖μ‖ ^ n * B n) := by rw [integral_mul_const, hkval]
      _ = M * t ^ α * (t ^ α / α) * ((Real.Gamma (α * n + (α + 1)))⁻¹ * (‖μ‖ * t ^ α) ^ n) := by
          have htp : t ^ (((n + 1 : ℕ) : ℝ) * α) = t ^ α * (t ^ α) ^ n := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]; push_cast; ring_nf
          have hΓ : Real.Gamma (((n + 1 : ℕ) : ℝ) * α + 1) = Real.Gamma (α * n + (α + 1)) := by
            congr 1; push_cast; ring
          simp only [hB]
          rw [htp, hΓ]
          ring
  have hHas := hasSum_integral_of_summable_integral_norm hGint hsumN
  -- 第 n 项：Γ(α)⁻¹ ∫ G n = μⁿ I^α I^{(n+1)α} q(t) = μⁿ I^{(n+2)α} q(t)
  have hterm : ∀ n : ℕ, (((Real.Gamma α)⁻¹ : ℝ) : ℂ) * ∫ s in Ioc (0:ℝ) t, G n s
      = μ ^ n * rlIntegral (((n + 2 : ℕ) : ℝ) * α) q t := by
    intro n
    have hsg := rlIntegral_rlIntegral hα (by positivity : (0:ℝ) < ((n + 1 : ℕ) : ℝ) * α) ht hq hqb
    rw [show α + ((n + 1 : ℕ) : ℝ) * α = ((n + 2 : ℕ) : ℝ) * α by push_cast; ring] at hsg
    rw [← hsg]
    have e : ∫ s in Ioc (0:ℝ) t, G n s
        = μ ^ n * ∫ s in Ioc (0:ℝ) t, (((t - s) ^ (α - 1) : ℝ) : ℂ)
            * rlIntegral (((n + 1 : ℕ) : ℝ) * α) q s := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      simp only [hG]
      rw [← hgeq n s hs.1.le]
      ring
    rw [e]
    conv_rhs => rw [rlIntegral]
    rw [intervalIntegral.integral_of_le ht.le]
    ring
  rw [rlIntegral, intervalIntegral.integral_of_le ht.le,
    setIntegral_congr_fun measurableSet_Ioc hpt, ← hHas.tsum_eq, ← tsum_mul_left]
  congr 1; funext n
  exact hterm n

/-- **Duhamel 项满足积分方程** `w = μ I^α w + I^α q`（t > 0）。 -/
theorem duhamel_integral_eq {α M t : ℝ} (hα : 0 < α) (ht : 0 < t) (μ : ℂ) {q : ℝ → ℂ}
    (hq : Measurable q) (hqb : ∀ r, ‖q r‖ ≤ M) :
    duhamel α μ q t = μ * rlIntegral α (duhamel α μ q) t + rlIntegral α q t := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hqb 0)
  -- 级数可和
  have hs : Summable fun n : ℕ => μ ^ n * rlIntegral (((n + 1 : ℕ) : ℝ) * α) q t := by
    have hbase := (summable_ml_real hα (by linarith : 0 < α + 1)
      (by positivity : (0:ℝ) ≤ ‖μ‖ * t ^ α)).mul_left (M * t ^ α)
    refine Summable.of_norm_bounded hbase (fun n => ?_)
    rw [norm_mul, norm_pow]
    have h := norm_rlIntegral_le (by positivity : (0:ℝ) < ((n + 1 : ℕ) : ℝ) * α) ht hqb
    have htp : t ^ (((n + 1 : ℕ) : ℝ) * α) = t ^ α * (t ^ α) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]; push_cast; ring_nf
    have hΓ : Real.Gamma (((n + 1 : ℕ) : ℝ) * α + 1) = Real.Gamma (α * n + (α + 1)) := by
      congr 1; push_cast; ring
    rw [htp, hΓ] at h
    calc ‖μ‖ ^ n * ‖rlIntegral (((n + 1 : ℕ) : ℝ) * α) q t‖
        ≤ ‖μ‖ ^ n * (M * (t ^ α * (t ^ α) ^ n) / Real.Gamma (α * n + (α + 1))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = M * t ^ α * ((Real.Gamma (α * n + (α + 1)))⁻¹ * (‖μ‖ * t ^ α) ^ n) := by ring
  rw [duhamel_eq_tsum hα ht μ hq hqb, rlIntegral_duhamel hα ht μ hq hqb, hs.tsum_eq_zero_add,
    ← tsum_mul_left]
  simp only [pow_zero, one_mul, Nat.zero_add, Nat.cast_one]
  rw [add_comm]
  congr 1
  · congr 1; funext n
    rw [pow_succ]
    push_cast
    ring_nf

/-! ## 完整解公式 -/

/-- Duhamel 项在 `[0,∞)` 上与一个可测函数一致。 -/
theorem exists_measurable_duhamel {α : ℝ} (hα : 0 < α) (μ : ℂ) {q : ℝ → ℂ} (hq : Measurable q) :
    ∃ g : ℝ → ℂ, Measurable g ∧ ∀ s, 0 ≤ s → duhamel α μ q s = g s := by
  set H : ℝ × ℝ → ℂ := fun p => if 0 < p.2 ∧ p.2 ≤ p.1 then
    (((p.1 - p.2) ^ (α - 1) : ℝ) : ℂ) * mittagLeffler α α (μ * (((p.1 - p.2) ^ α : ℝ) : ℂ))
      * q p.2 else 0 with hH
  have hHm : Measurable H := by
    refine Measurable.ite (p := fun x : ℝ × ℝ => 0 < x.2 ∧ x.2 ≤ x.1) ?_ ?_ ?_
    · exact (measurableSet_lt (measurable_const : Measurable fun _ : ℝ × ℝ => (0:ℝ))
        measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
    · have h1 : Measurable fun x : ℝ × ℝ => (((x.1 - x.2) ^ (α - 1) : ℝ) : ℂ) :=
        Complex.measurable_ofReal.comp (by fun_prop)
      have h2 : Measurable fun x : ℝ × ℝ =>
          mittagLeffler α α (μ * (((x.1 - x.2) ^ α : ℝ) : ℂ)) :=
        (continuous_mittagLeffler hα hα).measurable.comp
          (measurable_const.mul (Complex.measurable_ofReal.comp (by fun_prop)))
      exact (h1.mul h2).mul (hq.comp measurable_snd)
    · exact measurable_const
  refine ⟨fun s => ∫ r, H (s, r),
    (hHm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable, ?_⟩
  intro s hs
  unfold duhamel
  rw [intervalIntegral.integral_of_le hs, ← integral_indicator measurableSet_Ioc]
  congr 1
  funext r
  by_cases h : r ∈ Ioc (0:ℝ) s
  · rw [indicator_of_mem h]; simp [hH, h.1, h.2]
  · rw [indicator_of_notMem h]
    simp only [hH]
    split_ifs with h'
    · exact absurd ⟨h'.1, h'.2⟩ h
    · rfl

/-- Duhamel 项在 `(0,t]` 上有界。 -/
theorem norm_duhamel_le {α M t : ℝ} (hα : 0 < α) (μ : ℂ) {q : ℝ → ℂ}
    (hq : Measurable q) (hqb : ∀ r, ‖q r‖ ≤ M) :
    ∃ C, ∀ s ∈ Ioc (0:ℝ) t, ‖duhamel α μ q s‖ ≤ C := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hqb 0)
  refine ⟨∑' n : ℕ, ‖μ‖ ^ n * (M * t ^ (((n + 1 : ℕ) : ℝ) * α)
      / Real.Gamma (((n + 1 : ℕ) : ℝ) * α + 1)), fun s hs => ?_⟩
  have ht : 0 < t := lt_of_lt_of_le hs.1 hs.2
  have hbd : ∀ n : ℕ, ‖μ ^ n * rlIntegral (((n + 1 : ℕ) : ℝ) * α) q s‖
      ≤ ‖μ‖ ^ n * (M * t ^ (((n + 1 : ℕ) : ℝ) * α) / Real.Gamma (((n + 1 : ℕ) : ℝ) * α + 1)) := by
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (norm_rlIntegral_le_of_le (by positivity) hs.1 hs.2 hqb) (by positivity)
  have hsum : Summable fun n : ℕ => ‖μ‖ ^ n * (M * t ^ (((n + 1 : ℕ) : ℝ) * α)
      / Real.Gamma (((n + 1 : ℕ) : ℝ) * α + 1)) := by
    have hbase := (summable_ml_real hα (by linarith : 0 < α + 1)
      (by positivity : (0:ℝ) ≤ ‖μ‖ * t ^ α)).mul_left (M * t ^ α)
    refine hbase.congr (fun n => ?_)
    have htp : t ^ (((n + 1 : ℕ) : ℝ) * α) = t ^ α * (t ^ α) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]; push_cast; ring_nf
    have hΓ : Real.Gamma (((n + 1 : ℕ) : ℝ) * α + 1) = Real.Gamma (α * n + (α + 1)) := by
      congr 1; push_cast; ring
    rw [htp, hΓ]
    ring
  have hs2 : Summable fun n : ℕ => ‖μ ^ n * rlIntegral (((n + 1 : ℕ) : ℝ) * α) q s‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbd hsum
  rw [duhamel_eq_tsum hα hs.1 μ hq hqb]
  exact (norm_tsum_le_tsum_norm hs2).trans (Summable.tsum_le_tsum hbd hs2 hsum)

/-- **完整解公式（积分形式）.** 对有界可测的 q，
`u(t) = a E_α(μ t^α) + ∫_0^t (t-s)^{α-1} E_{α,α}(μ(t-s)^α) q(s) ds` 满足
`u = a + μ I^α u + I^α q`（t > 0）。由 `volterra_unique`，它是唯一的有界可测解。 -/
theorem fde_solution {α M t : ℝ} (hα : 0 < α) (ht : 0 < t) (μ a : ℂ) {q : ℝ → ℂ}
    (hq : Measurable q) (hqb : ∀ r, ‖q r‖ ≤ M) :
    let u : ℝ → ℂ := fun s => a * mittagLeffler α 1 (μ * ((s ^ α : ℝ) : ℂ)) + duhamel α μ q s
    u t = a + μ * rlIntegral α u t + rlIntegral α q t := by
  intro u
  have hk := intervalIntegrable_sub_rpow (t := t) (by linarith : -1 < α - 1)
  -- 齐次部分可积（连续）
  have hcont : Continuous fun s : ℝ => a * mittagLeffler α 1 (μ * ((s ^ α : ℝ) : ℂ)) :=
    continuous_const.mul ((continuous_mittagLeffler hα one_pos).comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_rpow_const hα.le))))
  have hempty : Ioc t (0:ℝ) = ∅ := Ioc_eq_empty (by linarith)
  have hkC : IntervalIntegrable (fun s => (((t - s) ^ (α - 1) : ℝ) : ℂ)) volume 0 t :=
    ⟨(hk.1).ofReal (𝕜 := ℂ), by rw [hempty]; exact integrableOn_empty⟩
  have hf : IntervalIntegrable (fun s => (((t - s) ^ (α - 1) : ℝ) : ℂ)
      * (a * mittagLeffler α 1 (μ * ((s ^ α : ℝ) : ℂ)))) volume 0 t :=
    hkC.mul_continuousOn hcont.continuousOn
  -- Duhamel 部分可积（有界可测）
  obtain ⟨g, hgm, hgeq⟩ := exists_measurable_duhamel hα μ hq
  obtain ⟨C, hC⟩ := norm_duhamel_le (t := t) hα μ hq hqb
  have hg : IntervalIntegrable (fun s => (((t - s) ^ (α - 1) : ℝ) : ℂ) * duhamel α μ q s)
      volume 0 t := by
    refine ⟨?_, by rw [hempty]; exact integrableOn_empty⟩
    refine ((hk.1).mul_const C).mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun s => (((t - s) ^ (α - 1) : ℝ) : ℂ) * g s)
          (volume.restrict (Ioc 0 t)) :=
        ((Complex.measurable_ofReal.comp (by fun_prop)).mul hgm).aestronglyMeasurable
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [hgeq s hs.1.le]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by linarith [hs.2] : 0 ≤ t - s) _)]
      exact mul_le_mul_of_nonneg_left (hC s hs) (Real.rpow_nonneg (by linarith [hs.2]) _)
  have hadd : rlIntegral α u t = rlIntegral α (fun s => a * mittagLeffler α 1 (μ * ((s ^ α : ℝ) : ℂ))) t
      + rlIntegral α (duhamel α μ q) t :=
    rlIntegral_add α _ _ t hf hg
  rw [hadd]
  have h1 := mittagLeffler_integral_eq hα ht μ a
  have h2 := duhamel_integral_eq hα ht μ hq hqb
  simp only [u]
  rw [h1, h2]
  ring

end InverseProblemsLean.Fractional
