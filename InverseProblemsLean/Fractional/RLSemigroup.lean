/-
  分数阶微积分基础设施 · Riemann–Liouville 积分的半群性

      I^α (I^β f) = I^{α+β} f      （α, β > 0；f 有界可测；t > 0）

  证明：在三角形 {0 < r ≤ s ≤ t} 上用 Fubini 交换积分次序，内层积分
      ∫_r^t (t-s)^{α-1} (s-r)^{β-1} ds = Γ(α)Γ(β)/Γ(α+β) · (t-r)^{α+β-1}
  由 Beta 积分得到。乘积测度上的可积性用 |f| ≤ M 和核函数的显式积分控制。
-/
import InverseProblemsLean.Fractional.MLRelaxation
import Mathlib.MeasureTheory.Integral.Prod

open Real MeasureTheory Set

namespace InverseProblemsLean.Fractional

/-- 内层积分：`∫_r^t (t-s)^{α-1}(s-r)^{β-1} ds = Γ(α)Γ(β)/Γ(α+β) · (t-r)^{α+β-1}`。 -/
lemma integral_rl_shift {α β r t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hrt : r < t) :
    ∫ s in r..t, (t - s) ^ (α - 1) * (s - r) ^ (β - 1)
      = Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) * (t - r) ^ (α + β - 1) := by
  have h := intervalIntegral.integral_comp_sub_right
    (fun u => (t - r - u) ^ (α - 1) * u ^ (β - 1)) r (a := r) (b := t)
  simp only [sub_self] at h
  have e : (fun s => (t - s) ^ (α - 1) * (s - r) ^ (β - 1))
      = fun s => (t - r - (s - r)) ^ (α - 1) * (s - r) ^ (β - 1) := by
    funext s; rw [show t - r - (s - r) = t - s by ring]
  rw [e, h, integral_rl_rpow hα (by linarith : -1 < β - 1) (by linarith)]
  rw [show β - 1 + 1 = β by ring, show β - 1 + α + 1 = α + β by ring,
    show β - 1 + α = α + β - 1 by ring]

/-- `∫_0^s (s-r)^{β-1} dr = s^β/β`。 -/
lemma integral_rl_one {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    ∫ r in (0:ℝ)..s, (s - r) ^ (β - 1) = s ^ β / β := by
  have h := integral_rl_rpow (α := β) (γ := 0) hβ (by norm_num) hs
  simp only [Real.rpow_zero, mul_one, zero_add, Real.Gamma_one] at h
  rw [h, Real.Gamma_add_one hβ.ne']
  have hG := (Real.Gamma_pos_of_pos hβ).ne'
  field_simp

/-- **半群性** `I^α(I^β f)(t) = I^{α+β} f(t)`（f 可测且 ‖f‖ ≤ M）。 -/
theorem rlIntegral_rlIntegral {α β t M : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t)
    {f : ℝ → ℂ} (hfm : Measurable f) (hfb : ∀ r, ‖f r‖ ≤ M) :
    rlIntegral α (fun s => rlIntegral β f s) t = rlIntegral (α + β) f t := by
  set μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) t) with hμ
  have hM : 0 ≤ M := (norm_nonneg _).trans (hfb 0)
  -- 核与被积函数
  set K : ℝ × ℝ → ℝ := fun p => if p.2 ≤ p.1 then (t - p.1) ^ (α - 1) * (p.1 - p.2) ^ (β - 1)
    else 0 with hK
  set G : ℝ × ℝ → ℂ := fun p => ((K p : ℝ) : ℂ) * f p.2 with hG
  have hKm : Measurable K := by
    apply Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    · fun_prop
    · exact measurable_const
  have hGm : Measurable G := by
    simp only [hG]
    exact (Complex.measurable_ofReal.comp hKm).mul (hfm.comp measurable_snd)
  -- 核在 (0,t]² 上非负
  have hK0 : ∀ s ∈ Ioc (0:ℝ) t, ∀ r ∈ Ioc (0:ℝ) t, 0 ≤ K (s, r) := by
    intro s hs r _
    simp only [hK]
    split_ifs with h
    · exact mul_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)
        (Real.rpow_nonneg (by linarith) _)
    · exact le_refl 0
  -- 对固定 s 的 r-积分
  have hKs : ∀ s ∈ Ioc (0:ℝ) t, ∀ g : ℝ → ℂ,
      ∫ r, ((K (s, r) : ℝ) : ℂ) * g r ∂μ
        = (((t - s) ^ (α - 1) : ℝ) : ℂ) * ∫ r in (0:ℝ)..s, (((s - r) ^ (β - 1) : ℝ) : ℂ) * g r := by
    intro s hs g
    rw [intervalIntegral.integral_of_le hs.1.le, ← integral_const_mul]
    have e : ∀ r ∈ Ioc (0:ℝ) t, ((K (s, r) : ℝ) : ℂ) * g r
        = (Ioc (0:ℝ) s).indicator
            (fun r => (((t - s) ^ (α - 1) : ℝ) : ℂ) * ((((s - r) ^ (β - 1) : ℝ) : ℂ) * g r)) r := by
      intro r hr
      by_cases h : r ≤ s
      · rw [indicator_of_mem (show r ∈ Ioc (0:ℝ) s from ⟨hr.1, h⟩)]
        simp only [hK, h, ite_true]; push_cast; ring
      · rw [indicator_of_notMem (show r ∉ Ioc (0:ℝ) s from fun hm => h hm.2)]
        simp only [hK, h, ite_false]; simp
    rw [hμ, setIntegral_congr_fun measurableSet_Ioc e, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_right hs.2)]
  -- 可积性：K 在乘积测度上可积
  have hKint : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff hKm.aestronglyMeasurable]
    constructor
    · rw [hμ, ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun s hs => ?_
      have hi : IntervalIntegrable (fun r => (s - r) ^ (β - 1)) volume 0 s := by
        have := (intervalIntegral.intervalIntegrable_rpow' (a := s - 0) (b := s - s)
          (by linarith : -1 < β - 1)).comp_sub_left s
        simpa using this
      have hind : IntegrableOn (fun r => (t - s) ^ (α - 1) * (s - r) ^ (β - 1)) (Ioc 0 s) :=
        (hi.1).const_mul _
      refine (hind.integrable_indicator measurableSet_Ioc).mono_measure ?_ |>.congr ?_
      · exact Measure.restrict_le_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        by_cases h : r ≤ s
        · rw [indicator_of_mem (show r ∈ Ioc (0:ℝ) s from ⟨hr.1, h⟩)]; simp [hK, h]
        · rw [indicator_of_notMem (show r ∉ Ioc (0:ℝ) s from fun hm => h hm.2)]; simp [hK, h]
    · -- s ↦ ∫ |K(s,·)| = (t-s)^{α-1} s^β/β 可积
      have hval : ∀ s ∈ Ioc (0:ℝ) t, ∫ r, ‖K (s, r)‖ ∂μ = (t - s) ^ (α - 1) * (s ^ β / β) := by
        intro s hs
        have h1 : ∫ r, ‖K (s, r)‖ ∂μ = ∫ r, K (s, r) ∂μ := by
          rw [hμ]
          apply setIntegral_congr_fun measurableSet_Ioc
          intro r hr
          exact Real.norm_of_nonneg (hK0 s hs r hr)
        have h2 := hKs s hs (fun _ => 1)
        simp only [mul_one] at h2
        rw [integral_complex_ofReal] at h2
        rw [h1]
        apply Complex.ofReal_injective
        rw [h2]
        have h3 : ∫ r in (0:ℝ)..s, (((s - r) ^ (β - 1) : ℝ) : ℂ)
            = ((∫ r in (0:ℝ)..s, (s - r) ^ (β - 1) : ℝ) : ℂ) := intervalIntegral.integral_ofReal
        rw [h3, integral_rl_one hβ hs.1]
        push_cast; ring
      have hint : IntegrableOn (fun s => (t - s) ^ (α - 1) * (s ^ β / β)) (Ioc 0 t) := by
        have h1 : IntegrableOn (fun s => (t - s) ^ (α - 1) * s ^ β) (Ioc 0 t) :=
          (intervalIntegrable_rl_kernel hα (by linarith : -1 < β) ht).1
        have h2 : IntegrableOn (fun s => (t - s) ^ (α - 1) * s ^ β / β) (Ioc 0 t) :=
          h1.div_const β
        exact h2.congr_fun (fun s _ => by ring) measurableSet_Ioc
      refine hint.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hval s hs).symm
  -- G 可积（由 ‖G‖ ≤ M·K）
  have hGint : Integrable G (μ.prod μ) := by
    refine (hKint.const_mul M).mono' hGm.aestronglyMeasurable ?_
    have hprod : ∀ᵐ p ∂(μ.prod μ), p ∈ Ioc (0:ℝ) t ×ˢ Ioc (0:ℝ) t := by
      rw [hμ, Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
      exact Filter.Eventually.of_forall fun p hp => hp
    filter_upwards [hprod] with p hp
    simp only [hG, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hK0 p.1 hp.1 p.2 hp.2)]
    calc K p * ‖f p.2‖ ≤ K p * M :=
          mul_le_mul_of_nonneg_left (hfb _) (hK0 p.1 hp.1 p.2 hp.2)
      _ = M * K p := by ring
  -- 交换积分
  have hswap := integral_integral_swap (f := fun s r => G (s, r)) hGint
  -- 对固定 r 的 s-积分
  have hKr : ∀ᵐ r ∂μ, ∫ s, G (s, r) ∂μ
      = (((Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) * (t - r) ^ (α + β - 1)) : ℝ) : ℂ)
        * f r := by
    have hne : ∀ᵐ r ∂μ, r ∉ ({t} : Set ℝ) :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton t))
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with r hrt hr
    have hrt' : r < t := lt_of_le_of_ne hr.2 (fun h => hrt (by rw [h]; rfl))
    have e : ∀ s ∈ Ioc (0:ℝ) t, G (s, r)
        = (Icc r t).indicator (fun s => (((t - s) ^ (α - 1) * (s - r) ^ (β - 1) : ℝ) : ℂ) * f r) s := by
      intro s hs
      by_cases h : r ≤ s
      · rw [indicator_of_mem (show s ∈ Icc r t from ⟨h, hs.2⟩)]; simp [hG, hK, h]
      · rw [indicator_of_notMem (show s ∉ Icc r t from fun hm => h hm.1)]; simp [hG, hK, h]
    rw [hμ, setIntegral_congr_fun measurableSet_Ioc e, setIntegral_indicator measurableSet_Icc,
      show Ioc (0:ℝ) t ∩ Icc r t = Icc r t from inter_eq_right.mpr
        (fun s hs => ⟨by linarith [hr.1, hs.1], hs.2⟩),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrt'.le,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      integral_rl_shift hα hβ hrt']
  -- 左边：∫ s, (t-s)^{α-1} ∫_0^s ... = ∫ s, ∫ r, G
  have hL : ∫ s in (0:ℝ)..t, (((t - s) ^ (α - 1) : ℝ) : ℂ)
        * ∫ r in (0:ℝ)..s, (((s - r) ^ (β - 1) : ℝ) : ℂ) * f r
      = ∫ s, ∫ r, G (s, r) ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le ht.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    exact (hKs s hs f).symm
  have hR : ∫ r, ∫ s, G (s, r) ∂μ ∂μ
      = (((Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)) : ℝ) : ℂ)
        * ∫ r in (0:ℝ)..t, (((t - r) ^ (α + β - 1) : ℝ) : ℂ) * f r := by
    rw [integral_congr_ae hKr, intervalIntegral.integral_of_le ht.le, ← integral_const_mul]
    congr 1; funext r; push_cast; ring
  unfold rlIntegral
  have hpull : ∫ s in (0:ℝ)..t, (((t - s) ^ (α - 1) : ℝ) : ℂ)
        * ((((Real.Gamma β)⁻¹ : ℝ) : ℂ) * ∫ r in (0:ℝ)..s, (((s - r) ^ (β - 1) : ℝ) : ℂ) * f r)
      = (((Real.Gamma β)⁻¹ : ℝ) : ℂ) * ∫ s in (0:ℝ)..t, (((t - s) ^ (α - 1) : ℝ) : ℂ)
        * ∫ r in (0:ℝ)..s, (((s - r) ^ (β - 1) : ℝ) : ℂ) * f r := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext s; ring
  rw [hpull, hL, hswap, hR]
  have hGα := (Real.Gamma_pos_of_pos hα).ne'
  have hGβ := (Real.Gamma_pos_of_pos hβ).ne'
  have hGαβ := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
  push_cast
  field_simp

end InverseProblemsLean.Fractional
