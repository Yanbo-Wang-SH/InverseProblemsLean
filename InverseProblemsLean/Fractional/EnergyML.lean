/-
  分数阶微积分基础设施 · 能量法：复值 Alikhanov 不等式与 |E_α(μ t^α)| ≤ 1（Re μ ≤ 0）

  1. `kernel_ibp_nonneg`：W ≥ 0 在 [0,t] 上连续、在 (0,t) 上可导、在 t 附近 W(s) ≤ M(t-s)²，
     (t-s)^{-α} W' 在 [0,t] 上可积 ⇒ ∫₀ᵗ (t-s)^{-α}(-½W'(s)) ds ≥ 0。
     （允许 W' 在 s = 0 处奇异，这是处理 E_α(μ s^α) 所必需的。）
  2. `alikhanov_complex`：∂^α|v|²(t) ≤ 2 Re( conj v(t) · ∂^α v(t) )。
  3. `norm_mittagLeffler_le_one`：0 < α < 1，Re μ ≤ 0，t ≥ 0 ⇒ ‖E_α(μ t^α)‖ ≤ 1。
     特别地 ‖E_α(-ix)‖ ≤ 1，不需要 M-Wright 表示。
-/
import InverseProblemsLean.Fractional.Alikhanov
import InverseProblemsLean.Fractional.SemigroupL1
import InverseProblemsLean.Fractional.MittagLefflerDeriv

open Real MeasureTheory Set Filter Topology Interval

namespace InverseProblemsLean.Fractional

/-- **奇异核的分部积分下界**：∫₀ᵗ (t-s)^{-α}(-½W') ≥ ½ t^{-α} W(0)。 -/
theorem kernel_ibp_lower {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) {W W' : ℝ → ℝ}
    (hWc : ContinuousOn W (Icc 0 t)) (hW0 : ∀ s ∈ Icc (0:ℝ) t, 0 ≤ W s)
    (hWd : ∀ s ∈ Ioo (0:ℝ) t, HasDerivAt W (W' s) s)
    (hK : IntervalIntegrable (fun s => (t - s) ^ (-α) * W' s) volume 0 t)
    {M δ : ℝ} (hδ : 0 < δ) (hWt : ∀ s ∈ Ioo (t - δ) t, W s ≤ M * (t - s) ^ 2) :
    (1 / 2) * (t ^ (-α) * W 0) ≤ ∫ s in (0:ℝ)..t, (t - s) ^ (-α) * (-(1 / 2) * W' s) := by
  set G : ℝ → ℝ := fun s => (t - s) ^ (-α) * (-(1 / 2) * W' s) with hG
  have hGi : IntervalIntegrable G volume 0 t := by
    have := hK.const_mul (-(1 / 2))
    exact this.congr (fun s _ => by simp only [hG]; ring)
  -- F(b) ≥ -½ (t-b)^{-α} W(b)，0 < b < t
  have hFb : ∀ b ∈ Ioo (0:ℝ) t, -(1 / 2) * ((t - b) ^ (-α) * W b) + (1 / 2) * (t ^ (-α) * W 0)
      ≤ ∫ s in (0:ℝ)..b, G s := by
    intro b hb
    set P : ℝ → ℝ := fun s => (t - s) ^ (-α) * (-(1 / 2) * W s) with hP
    set A : ℝ → ℝ := fun s => α * (t - s) ^ (-α - 1) * (-(1 / 2) * W s) with hA
    have hPc : ContinuousOn P (Icc 0 b) := by
      apply ContinuousOn.mul
      · apply ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        intro s hs; left; exact (show (0:ℝ) < t - s by linarith [hs.2, hb.2]).ne'
      · exact continuousOn_const.mul (hWc.mono (Icc_subset_Icc le_rfl hb.2.le))
    have hPd : ∀ s ∈ Ioo (0:ℝ) b, HasDerivAt P (A s + G s) s := by
      intro s hs
      have hts : 0 < t - s := by linarith [hs.2, hb.2]
      have h1 := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hts.ne')).comp s
        ((hasDerivAt_const s t).sub (hasDerivAt_id' s))
      have h2 := (hWd s ⟨hs.1, hs.2.trans hb.2⟩).const_mul (-(1 / 2))
      exact (h1.mul h2).congr_deriv (by simp only [hA, hG, Function.comp_apply]; ring)
    have hAi : IntervalIntegrable A volume 0 b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hb.1.le]
      apply ContinuousOn.mul
      · apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        intro s hs; left; exact (show (0:ℝ) < t - s by linarith [hs.2, hb.2]).ne'
      · exact continuousOn_const.mul (hWc.mono (Icc_subset_Icc le_rfl hb.2.le))
    have hGib : IntervalIntegrable G volume 0 b :=
      hGi.mono_set (by
        rw [uIcc_of_le hb.1.le, uIcc_of_le ht.le]; exact Icc_subset_Icc le_rfl hb.2.le)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1.le hPc hPd
      (hAi.add hGib)
    rw [intervalIntegral.integral_add hAi hGib] at hftc
    have hAneg : ∫ s in (0:ℝ)..b, A s ≤ 0 := by
      have h : 0 ≤ ∫ s in (0:ℝ)..b, -A s := by
        apply intervalIntegral.integral_nonneg hb.1.le
        intro s hs
        have hts : 0 < t - s := by linarith [hs.2, hb.2]
        have h1 : 0 ≤ (t - s) ^ (-α - 1) := Real.rpow_nonneg hts.le _
        have h2 := hW0 s ⟨hs.1, hs.2.trans hb.2.le⟩
        have := mul_nonneg (mul_nonneg hα0.le h1) h2
        simp only [hA]; nlinarith
      rw [intervalIntegral.integral_neg] at h; linarith
    have hP0 : P 0 = -(1 / 2) * (t ^ (-α) * W 0) := by
      simp only [hP]; rw [sub_zero]; ring
    have hPb : P b = -(1 / 2) * ((t - b) ^ (-α) * W b) := by simp only [hP]; ring
    linarith
  -- 令 b → t⁻
  have hM : 0 ≤ M := by
    obtain ⟨s, hs⟩ : (Ioo (max 0 (t - δ)) t).Nonempty := nonempty_Ioo.mpr (max_lt ht (by linarith))
    have hs' : s ∈ Ioo (t - δ) t := ⟨lt_of_le_of_lt (le_max_right _ _) hs.1, hs.2⟩
    have h1 := hWt s hs'
    have h2 := hW0 s ⟨(le_max_left _ _).trans hs.1.le, hs.2.le⟩
    have hts : 0 < t - s := by linarith [hs.2]
    have h3 : 0 < (t - s) ^ 2 := by positivity
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  have hbound : ∀ b ∈ Ioo (max 0 (t - δ)) t,
      -(1 / 2) * M * (t - b) ^ (2 - α) + (1 / 2) * (t ^ (-α) * W 0) ≤ ∫ s in (0:ℝ)..b, G s := by
    intro b hb
    have hb0 : 0 < b := lt_of_le_of_lt (le_max_left _ _) hb.1
    have hbδ : b ∈ Ioo (t - δ) t := ⟨lt_of_le_of_lt (le_max_right _ _) hb.1, hb.2⟩
    have htb : 0 < t - b := by linarith [hb.2]
    have h1 := hFb b ⟨hb0, hb.2⟩
    have h2 := hWt b hbδ
    have hk : 0 ≤ (t - b) ^ (-α) := Real.rpow_nonneg htb.le _
    have hp : (t - b) ^ (-α) * (t - b) ^ 2 = (t - b) ^ (2 - α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add htb]; norm_num; ring_nf
    have h3 : (t - b) ^ (-α) * W b ≤ M * (t - b) ^ (2 - α) := by
      calc (t - b) ^ (-α) * W b ≤ (t - b) ^ (-α) * (M * (t - b) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 hk
        _ = M * ((t - b) ^ (-α) * (t - b) ^ 2) := by ring
        _ = M * (t - b) ^ (2 - α) := by rw [hp]
    linarith
  have hFc : ContinuousOn (fun b => ∫ s in (0:ℝ)..b, G s) (uIcc 0 t) :=
    intervalIntegral.continuousOn_primitive_interval
      (by rw [uIcc_of_le ht.le]; exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr hGi.1)
  have hlim1 : Tendsto (fun b => ∫ s in (0:ℝ)..b, G s) (𝓝[<] t) (𝓝 (∫ s in (0:ℝ)..t, G s)) := by
    have hmem : t ∈ uIcc (0:ℝ) t := by rw [uIcc_of_le ht.le]; exact ⟨ht.le, le_rfl⟩
    have hsub : Ioo (0:ℝ) t ⊆ uIcc 0 t := fun s hs => by
      rw [uIcc_of_le ht.le]; exact ⟨hs.1.le, hs.2.le⟩
    have h : ContinuousWithinAt (fun b => ∫ s in (0:ℝ)..b, G s) (Ioo 0 t) t :=
      ContinuousWithinAt.mono (hFc t hmem) hsub
    rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT ht] at h
  have hlim2 : Tendsto (fun b => -(1 / 2) * M * (t - b) ^ (2 - α) + (1 / 2) * (t ^ (-α) * W 0))
      (𝓝[<] t) (𝓝 ((1 / 2) * (t ^ (-α) * W 0))) := by
    have hc : ContinuousAt (fun b : ℝ => -(1 / 2) * M * (t - b) ^ (2 - α)) t := by
      apply ContinuousAt.mul continuousAt_const
      exact (Real.continuousAt_rpow_const (t - t) (2 - α) (Or.inr (by linarith))).comp
        (continuousAt_const.sub continuousAt_id)
    have := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))).add_const
      ((1 / 2) * (t ^ (-α) * W 0))
    simpa [sub_self, Real.zero_rpow (show (2 - α) ≠ 0 by linarith)] using this
  have hev : ∀ᶠ b in 𝓝[<] t, -(1 / 2) * M * (t - b) ^ (2 - α) + (1 / 2) * (t ^ (-α) * W 0)
      ≤ ∫ s in (0:ℝ)..b, G s := by
    filter_upwards [Ioo_mem_nhdsLT (max_lt ht (by linarith : t - δ < t))] with b hb
    exact hbound b hb
  exact le_of_tendsto_of_tendsto hlim2 hlim1 hev

/-- **奇异核的分部积分正性**。 -/
theorem kernel_ibp_nonneg {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) {W W' : ℝ → ℝ}
    (hWc : ContinuousOn W (Icc 0 t)) (hW0 : ∀ s ∈ Icc (0:ℝ) t, 0 ≤ W s)
    (hWd : ∀ s ∈ Ioo (0:ℝ) t, HasDerivAt W (W' s) s)
    (hK : IntervalIntegrable (fun s => (t - s) ^ (-α) * W' s) volume 0 t)
    {M δ : ℝ} (hδ : 0 < δ) (hWt : ∀ s ∈ Ioo (t - δ) t, W s ≤ M * (t - s) ^ 2) :
    0 ≤ ∫ s in (0:ℝ)..t, (t - s) ^ (-α) * (-(1 / 2) * W' s) := by
  have h := kernel_ibp_lower hα0 hα1 ht hWc hW0 hWd hK hδ hWt
  have h1 : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht.le _
  have h2 := hW0 0 ⟨le_rfl, ht.le⟩
  have := mul_nonneg h1 h2
  linarith

/-- `‖g‖²` 的导数：`2 Re(conj g · g')`。 -/
lemma hasDerivAt_norm_sq {g : ℝ → ℂ} {g' : ℂ} {s : ℝ} (h : HasDerivAt g g' s) :
    HasDerivAt (fun x => ‖g x‖ ^ 2) (2 * ((starRingEnd ℂ) (g s) * g').re) s := by
  have hre : HasDerivAt (fun x => (g x).re) g'.re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
  have him : HasDerivAt (fun x => (g x).im) g'.im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h
  have e : (fun x => ‖g x‖ ^ 2) = fun x => (g x).re * (g x).re + (g x).im * (g x).im := by
    funext x; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [e]
  exact ((hre.mul hre).add (him.mul him)).congr_deriv (by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring)

/-- **复值 Alikhanov 不等式**：`∂^α|v|²(t) ≤ 2 Re(conj v(t) · ∂^α v(t))`。
  v 连续，在 (0,t] 上可导且 v' 连续，(t-s)^{-α}|v'(s)| 在 [0,t] 上可积（v' 可在 0 处奇异）。 -/
theorem alikhanov_complex_strict {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) {v v' : ℝ → ℂ}
    (hv : Continuous v) (hv'm : Measurable v')
    (hvd : ∀ s ∈ Ioc (0:ℝ) t, HasDerivAt v (v' s) s)
    (hv'c : ContinuousOn v' (Ioc 0 t))
    (hK : IntervalIntegrable (fun s => (t - s) ^ (-α) * ‖v' s‖) volume 0 t) :
    rlR (1 - α) (fun s => 2 * ((starRingEnd ℂ) (v s) * v' s).re) t
        + (Real.Gamma (1 - α))⁻¹ * (t ^ (-α) * ‖v t - v 0‖ ^ 2)
      ≤ 2 * ((starRingEnd ℂ) (v t) * caputo α v' t).re := by
  set c := starRingEnd ℂ
  have hk : (1 - α - 1) = -α := by ring
  obtain ⟨Cv, hCv⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t)).exists_bound_of_continuousOn
    hv.continuousOn
  have hCv0 : 0 ≤ Cv := (norm_nonneg _).trans (hCv 0 ⟨le_rfl, ht.le⟩)
  have hker : ∀ s ∈ Ι (0:ℝ) t, 0 ≤ (t - s) ^ (-α) := fun s hs => by
    rw [uIoc_of_le ht.le] at hs; exact Real.rpow_nonneg (by linarith [hs.2]) _
  -- 实值被积函数的可积性（由 hK 控制）
  have hdom : ∀ (f : ℝ → ℝ) (C : ℝ), AEStronglyMeasurable f (volume.restrict (Ι 0 t)) →
      (∀ s ∈ Ι (0:ℝ) t, |f s| ≤ C * ‖v' s‖) →
      IntervalIntegrable (fun s => (t - s) ^ (-α) * f s) volume 0 t := by
    intro f C hfm hfC
    refine (hK.const_mul C).mono_fun' ?_ ?_
    · exact (((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable).mul hfm
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hker s hs)]
      calc (t - s) ^ (-α) * |f s| ≤ (t - s) ^ (-α) * (C * ‖v' s‖) :=
            mul_le_mul_of_nonneg_left (hfC s hs) (hker s hs)
        _ = C * ((t - s) ^ (-α) * ‖v' s‖) := by ring
  have hmeasRe : ∀ (u : ℝ → ℂ), Measurable u →
      AEStronglyMeasurable (fun s => (c (u s) * v' s).re) (volume.restrict (Ι 0 t)) :=
    fun u hu => (Complex.measurable_re.comp
      ((Complex.continuous_conj.measurable.comp hu).mul hv'm)).aestronglyMeasurable
  have hbnd : ∀ (z : ℂ) (s : ℝ), |(c z * v' s).re| ≤ ‖z‖ * ‖v' s‖ := fun z s => by
    calc |(c z * v' s).re| ≤ ‖c z * v' s‖ := Complex.abs_re_le_norm _
      _ = ‖z‖ * ‖v' s‖ := by rw [norm_mul, Complex.norm_conj]
  have hi1 := hdom (fun s => (c (v t) * v' s).re) ‖v t‖ (hmeasRe (fun _ => v t) measurable_const)
    (fun s _ => hbnd (v t) s)
  have hi2 := hdom (fun s => 2 * (c (v s) * v' s).re) (2 * Cv)
    ((hmeasRe v hv.measurable).const_mul 2) (fun s hs => by
      rw [abs_mul, abs_two]
      have hs' : s ∈ Icc (0:ℝ) t := by
        rw [uIoc_of_le ht.le] at hs; exact ⟨hs.1.le, hs.2⟩
      calc 2 * |(c (v s) * v' s).re| ≤ 2 * (‖v s‖ * ‖v' s‖) :=
            mul_le_mul_of_nonneg_left (hbnd (v s) s) (by norm_num)
        _ ≤ 2 * (Cv * ‖v' s‖) := by gcongr; exact hCv s hs'
        _ = 2 * Cv * ‖v' s‖ := by ring)
  -- 复值核积分的可积性
  have hiC : IntervalIntegrable (fun s => (((t - s) ^ (1 - α - 1) : ℝ) : ℂ) * v' s) volume 0 t := by
    refine hK.mono_fun' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp
        ((measurable_const.sub measurable_id).pow_const _)).mul hv'm).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hk, abs_of_nonneg (hker s hs)]
  -- 1. 改写右边
  have hR : 2 * (c (v t) * caputo α v' t).re
      = 2 * ((Real.Gamma (1 - α))⁻¹ * ∫ s in (0:ℝ)..t, (t - s) ^ (-α) * (c (v t) * v' s).re) := by
    unfold caputo rlIntegral
    congr 1
    rw [mul_left_comm, Complex.re_ofReal_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm (hiC.const_mul _)]
    apply intervalIntegral.integral_congr; intro s _
    simp only [Complex.reCLM_apply]
    rw [hk, mul_left_comm, Complex.re_ofReal_mul]
  have hL : rlR (1 - α) (fun s => 2 * (c (v s) * v' s).re) t
      = (Real.Gamma (1 - α))⁻¹ * ∫ s in (0:ℝ)..t, (t - s) ^ (-α) * (2 * (c (v s) * v' s).re) := by
    unfold rlR; rw [hk]
  -- 2. 差 = 2Γ⁻¹ ∫ k (-½ W')
  set W : ℝ → ℝ := fun s => ‖v t - v s‖ ^ 2 with hW
  set W' : ℝ → ℝ := fun s => 2 * (c (v t - v s) * (-v' s)).re with hW'
  have hdiffI : (2 * ∫ s in (0:ℝ)..t, (t - s) ^ (-α) * (c (v t) * v' s).re)
      - (∫ s in (0:ℝ)..t, (t - s) ^ (-α) * (2 * (c (v s) * v' s).re))
      = 2 * ∫ s in (0:ℝ)..t, (t - s) ^ (-α) * (-(1 / 2) * W' s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi1.const_mul _) hi2]
    apply intervalIntegral.integral_congr; intro s _
    simp only [hW', map_sub, sub_mul, Complex.sub_re, mul_neg, Complex.neg_re]
    ring
  -- 3. 核心引理的条件
  have hWc : ContinuousOn W (Icc 0 t) :=
    ((continuous_const.sub hv).norm.pow 2).continuousOn
  have hW0 : ∀ s ∈ Icc (0:ℝ) t, 0 ≤ W s := fun s _ => by positivity
  have hWd : ∀ s ∈ Ioo (0:ℝ) t, HasDerivAt W (W' s) s := by
    intro s hs
    have := hasDerivAt_norm_sq ((hasDerivAt_const s (v t)).sub (hvd s ⟨hs.1, hs.2.le⟩))
    refine this.congr_deriv ?_
    simp only [hW', zero_sub, Pi.sub_apply]
    rfl
  have hKW : IntervalIntegrable (fun s => (t - s) ^ (-α) * W' s) volume 0 t := by
    apply hdom W' (2 * (2 * Cv))
    · exact ((Complex.measurable_re.comp ((Complex.continuous_conj.measurable.comp
        (measurable_const.sub hv.measurable)).mul hv'm.neg)).const_mul 2).aestronglyMeasurable
    · intro s hs
      have hs' : s ∈ Icc (0:ℝ) t := by
        rw [uIoc_of_le ht.le] at hs; exact ⟨hs.1.le, hs.2⟩
      simp only [hW']
      rw [abs_mul, abs_two]
      have h1 := hbnd (v t - v s) s
      rw [show (c (v t - v s) * -v' s).re = -(c (v t - v s) * v' s).re by
        rw [mul_neg, Complex.neg_re], abs_neg]
      have h2 : ‖v t - v s‖ ≤ 2 * Cv := by
        calc ‖v t - v s‖ ≤ ‖v t‖ + ‖v s‖ := norm_sub_le _ _
          _ ≤ Cv + Cv := add_le_add (hCv t ⟨ht.le, le_rfl⟩) (hCv s hs')
          _ = 2 * Cv := by ring
      calc 2 * |(c (v t - v s) * v' s).re| ≤ 2 * (‖v t - v s‖ * ‖v' s‖) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 2 * ((2 * Cv) * ‖v' s‖) := by gcongr
        _ = 2 * (2 * Cv) * ‖v' s‖ := by ring
  -- t 附近的 Lipschitz 估计
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := t / 2) (b := t)).exists_bound_of_continuousOn
    (hv'c.mono (fun s hs => ⟨by linarith [hs.1], hs.2⟩))
  have hWt : ∀ s ∈ Ioo (t - t / 2) t, W s ≤ B ^ 2 * (t - s) ^ 2 := by
    intro s hs
    have hs1 : t / 2 ≤ s := by linarith [hs.1]
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := s) (b := t)
      (f := v) (f' := v')
      (fun x hx => (hvd x ⟨by linarith [hx.1], hx.2⟩).hasDerivWithinAt)
      (fun x hx => hB x ⟨by linarith [hx.1], hx.2.le⟩) t ⟨hs.2.le, le_rfl⟩
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t ⟨by linarith, le_rfl⟩)
    have h0 : 0 ≤ B * (t - s) := mul_nonneg hB0 (by linarith [hs.2])
    calc W s = ‖v t - v s‖ ^ 2 := rfl
      _ ≤ (B * (t - s)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmvt 2
      _ = B ^ 2 * (t - s) ^ 2 := by ring
  have hcore := kernel_ibp_lower hα0 hα1 ht hWc hW0 hWd hKW (by linarith : (0:ℝ) < t / 2) hWt
  have hW0eq : W 0 = ‖v t - v 0‖ ^ 2 := rfl
  rw [hW0eq] at hcore
  -- 4. 结论
  have hG : 0 ≤ (Real.Gamma (1 - α))⁻¹ := inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le
  rw [hR, hL]
  set Γi := (Real.Gamma (1 - α))⁻¹
  set I1 := ∫ s in (0:ℝ)..t, (t - s) ^ (-α) * (c (v t) * v' s).re
  set I2 := ∫ s in (0:ℝ)..t, (t - s) ^ (-α) * (2 * (c (v s) * v' s).re)
  set I3 := ∫ s in (0:ℝ)..t, (t - s) ^ (-α) * (-(1 / 2) * W' s)
  have e : 2 * (Γi * I1) - Γi * I2 = Γi * (2 * I3) := by rw [← hdiffI]; ring
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcore (by norm_num : (0:ℝ) ≤ 2)) hG
  linarith

/-- **复值 Alikhanov 不等式**：∂^α|v|² ≤ 2 Re(conj v · ∂^α v)。 -/
theorem alikhanov_complex {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) {v v' : ℝ → ℂ}
    (hv : Continuous v) (hv'm : Measurable v')
    (hvd : ∀ s ∈ Ioc (0:ℝ) t, HasDerivAt v (v' s) s)
    (hv'c : ContinuousOn v' (Ioc 0 t))
    (hK : IntervalIntegrable (fun s => (t - s) ^ (-α) * ‖v' s‖) volume 0 t) :
    rlR (1 - α) (fun s => 2 * ((starRingEnd ℂ) (v s) * v' s).re) t
      ≤ 2 * ((starRingEnd ℂ) (v t) * caputo α v' t).re := by
  have h := alikhanov_complex_strict hα0 hα1 ht hv hv'm hvd hv'c hK
  have : 0 ≤ (Real.Gamma (1 - α))⁻¹ * (t ^ (-α) * ‖v t - v 0‖ ^ 2) :=
    mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)
      (mul_nonneg (Real.rpow_nonneg ht.le _) (by positivity))
  linarith

/-- **能量估计**：`0 < α < 1`，`Re μ ≤ 0`，`t ≥ 0` ⇒ `‖E_α(μ t^α)‖ ≤ 1`。 -/
theorem norm_mittagLeffler_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {μ : ℂ} (hμ : μ.re ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) : ‖mittagLeffler α 1 (μ * ((t ^ α : ℝ) : ℂ))‖ ≤ 1 := by
  have hE0 : mittagLeffler α 1 0 = 1 := by
    rw [mittagLeffler_succ hα0 one_pos]; simp
  rcases ht.eq_or_lt with h0 | htpos
  · subst h0; rw [Real.zero_rpow hα0.ne']; simp [hE0]
  set v : ℝ → ℂ := fun s => mittagLeffler α 1 (μ * ((s ^ α : ℝ) : ℂ)) with hvdef
  set v' : ℝ → ℂ := fun s => μ * ((s ^ (α - 1) : ℝ) : ℂ) * mittagLeffler α α (μ * ((s ^ α : ℝ) : ℂ))
    with hv'def
  have hpow : Continuous (fun s : ℝ => ((s ^ α : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_rpow_const hα0.le)
  have hv : Continuous v :=
    (continuous_mittagLeffler hα0 one_pos).comp (continuous_const.mul hpow)
  have hEaa : Continuous (fun s : ℝ => mittagLeffler α α (μ * ((s ^ α : ℝ) : ℂ))) :=
    (continuous_mittagLeffler hα0 hα0).comp (continuous_const.mul hpow)
  have hv'm : Measurable v' :=
    (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_id.pow_const _))).mul
      hEaa.measurable
  have hvd : ∀ s, 0 < s → HasDerivAt v (v' s) s := fun s hs =>
    hasDerivAt_mittagLeffler_rpow hα0 μ hs
  have hv'c : ∀ T, ContinuousOn v' (Ioc 0 T) := by
    intro T
    apply ContinuousOn.mul _ hEaa.continuousOn
    apply ContinuousOn.mul continuousOn_const
    apply Complex.continuous_ofReal.comp_continuousOn
    apply ContinuousOn.rpow_const continuousOn_id
    intro s hs; left; exact hs.1.ne'
  obtain ⟨CE, hCE⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t)).exists_bound_of_continuousOn
    hEaa.continuousOn
  have hCE0 : 0 ≤ CE := (norm_nonneg _).trans (hCE 0 ⟨le_rfl, ht⟩)
  have hv'b : ∀ r ∈ Ioc (0:ℝ) t, ‖v' r‖ ≤ ‖μ‖ * CE * r ^ (α - 1) := by
    intro r hr
    simp only [hv'def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hr.1.le _)]
    have := hCE r ⟨hr.1.le, hr.2⟩
    have h1 : 0 ≤ r ^ (α - 1) := Real.rpow_nonneg hr.1.le _
    calc ‖μ‖ * r ^ (α - 1) * ‖mittagLeffler α α (μ * ((r ^ α : ℝ) : ℂ))‖
        ≤ ‖μ‖ * r ^ (α - 1) * CE := mul_le_mul_of_nonneg_left this (by positivity)
      _ = ‖μ‖ * CE * r ^ (α - 1) := by ring
  -- 在每个 s ∈ (0,t] 的核可积性
  have hKs : ∀ s ∈ Ioc (0:ℝ) t,
      IntervalIntegrable (fun r => (s - r) ^ (-α) * ‖v' r‖) volume 0 s := by
    intro s hs
    have hk := intervalIntegrable_rl_kernel (γ := 1 - α) (p := α - 1) (by linarith)
      (by linarith) hs.1
    refine (hk.const_mul (‖μ‖ * CE)).mono_fun' ?_ ?_
    · exact (((measurable_const.sub measurable_id).pow_const _).mul hv'm.norm).aestronglyMeasurable
    · rw [uIoc_of_le hs.1.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hsr : 0 ≤ s - r := by linarith [hr.2]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hsr _), abs_norm,
        show (1 - α - 1) = -α by ring]
      calc (s - r) ^ (-α) * ‖v' r‖ ≤ (s - r) ^ (-α) * (‖μ‖ * CE * r ^ (α - 1)) :=
            mul_le_mul_of_nonneg_left (hv'b r ⟨hr.1, hr.2.trans hs.2⟩) (Real.rpow_nonneg hsr _)
        _ = ‖μ‖ * CE * ((s - r) ^ (-α) * r ^ (α - 1)) := by ring
  -- ρ = |v|²，ρ' = 2 Re(conj v v')
  set ρ' : ℝ → ℝ := fun s => 2 * ((starRingEnd ℂ) (v s) * v' s).re with hρ'
  set D : ℝ → ℝ := fun s => rlR (1 - α) ρ' s with hD
  -- ∂^α|v|² ≤ 0 于 [0,t]
  have hDle : ∀ s ∈ Icc (0:ℝ) t, D s ≤ 0 := by
    intro s hs
    rcases hs.1.eq_or_lt with h0 | hspos
    · subst h0; simp [hD]
    have hal := alikhanov_complex hα0 hα1 hspos hv hv'm
      (fun r hr => hvd r hr.1) (hv'c s) (hKs s ⟨hspos, hs.2⟩)
    rw [caputo_mittagLeffler hα0 hα1 hspos μ] at hal
    have hre : ((starRingEnd ℂ) (v s) * (μ * mittagLeffler α 1 (μ * ((s ^ α : ℝ) : ℂ)))).re
        = μ.re * ‖v s‖ ^ 2 := by
      have : (starRingEnd ℂ) (v s) * (μ * v s) = μ * ((Complex.normSq (v s) : ℝ) : ℂ) := by
        rw [← Complex.mul_conj]; ring
      simp only [hvdef] at this ⊢
      rw [this, Complex.re_mul_ofReal, Complex.normSq_eq_norm_sq]
    rw [hre] at hal
    have : μ.re * ‖v s‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hμ (by positivity)
    simp only [hD]
    linarith
  -- ρ' 在 [0,t] 上可积
  obtain ⟨Cv, hCv⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t)).exists_bound_of_continuousOn
    hv.continuousOn
  have hρ'm : Measurable ρ' :=
    ((Complex.measurable_re.comp ((Complex.continuous_conj.measurable.comp hv.measurable).mul
      hv'm)).const_mul 2)
  have hρ'i : IntervalIntegrable ρ' volume 0 t := by
    have hp := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (by linarith : -1 < α - 1)
    refine (hp.const_mul (2 * Cv * (‖μ‖ * CE))).mono_fun' hρ'm.aestronglyMeasurable ?_
    rw [uIoc_of_le htpos.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h1 : |((starRingEnd ℂ) (v r) * v' r).re| ≤ ‖v r‖ * ‖v' r‖ := by
      calc _ ≤ ‖(starRingEnd ℂ) (v r) * v' r‖ := Complex.abs_re_le_norm _
        _ = ‖v r‖ * ‖v' r‖ := by rw [norm_mul, Complex.norm_conj]
    have h2 := hCv r ⟨hr.1.le, hr.2⟩
    have h3 := hv'b r hr
    have hCv0 : 0 ≤ Cv := (norm_nonneg _).trans h2
    simp only [hρ', Real.norm_eq_abs, abs_mul, abs_two]
    calc 2 * |((starRingEnd ℂ) (v r) * v' r).re| ≤ 2 * (‖v r‖ * ‖v' r‖) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 2 * (Cv * (‖μ‖ * CE * r ^ (α - 1))) := by gcongr
      _ = 2 * Cv * (‖μ‖ * CE) * r ^ (α - 1) := by ring
  -- ρ(t) = ρ(0) + ∫₀ᵗ ρ'
  have hftc : ‖v t‖ ^ 2 = ‖v 0‖ ^ 2 + ∫ r in (0:ℝ)..t, ρ' r := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htpos.le
      ((hv.norm.pow 2).continuousOn) (fun x hx => hasDerivAt_norm_sq (hvd x hx.1)) hρ'i
    have e : (∫ r in (0:ℝ)..t, ρ' r) = ‖v t‖ ^ 2 - ‖v 0‖ ^ 2 := this
    linarith
  -- Caputo 反演（实值）
  have hinv := caputo_inversion (ρ := fun s => ((‖v s‖ ^ 2 : ℝ) : ℂ))
    (ρ' := fun s => ((ρ' s : ℝ) : ℂ)) hα0 hα1 htpos
    (Complex.measurable_ofReal.comp hρ'm) hρ'i.1.ofReal (by
      rw [hftc, intervalIntegral.integral_ofReal]; push_cast; ring)
  have hcap : ∀ s, caputo α (fun s => ((ρ' s : ℝ) : ℂ)) s = ((D s : ℝ) : ℂ) := fun s => by
    simp only [caputo, hD]; exact rlIntegral_ofReal _ _ _
  simp only [hcap] at hinv
  rw [rlIntegral_ofReal] at hinv
  have hreal : ‖v t‖ ^ 2 = ‖v 0‖ ^ 2 + rlR α D t := by exact_mod_cast hinv
  -- rlR α D t ≤ 0
  have hRD : rlR α D t ≤ 0 := by
    have := rlR_nonneg hα0 htpos.le (f := fun s => -D s) (fun s hs => by linarith [hDle s hs])
    unfold rlR at this ⊢
    have e : ∫ s in (0:ℝ)..t, (t - s) ^ (α - 1) * -D s = -∫ s in (0:ℝ)..t, (t - s) ^ (α - 1) * D s := by
      rw [← intervalIntegral.integral_neg]; congr 1; funext s; ring
    rw [e] at this
    nlinarith [Real.Gamma_pos_of_pos hα0, inv_pos.mpr (Real.Gamma_pos_of_pos hα0)]
  have hv0 : v 0 = 1 := by simp only [hvdef]; rw [Real.zero_rpow hα0.ne']; simp [hE0]
  rw [hv0, norm_one] at hreal
  have hsq : ‖v t‖ ^ 2 ≤ 1 := by linarith
  nlinarith [norm_nonneg (v t)]

/-- **严格能量估计**：`0 < α < 1`，`Re μ ≤ 0`，`μ ≠ 0`，`t > 0` ⇒ `‖E_α(μ t^α)‖ < 1`。
  证明用带缺损项的 Alikhanov 不等式 `alikhanov_complex_strict`。 -/
theorem norm_mittagLeffler_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {μ : ℂ} (hμ : μ.re ≤ 0)
    (hμ0 : μ ≠ 0) {t : ℝ} (htpos : 0 < t) : ‖mittagLeffler α 1 (μ * ((t ^ α : ℝ) : ℂ))‖ < 1 := by
  have ht : 0 ≤ t := htpos.le
  have hE0 : mittagLeffler α 1 0 = 1 := by
    rw [mittagLeffler_succ hα0 one_pos]; simp
  set v : ℝ → ℂ := fun s => mittagLeffler α 1 (μ * ((s ^ α : ℝ) : ℂ)) with hvdef
  set v' : ℝ → ℂ := fun s => μ * ((s ^ (α - 1) : ℝ) : ℂ) * mittagLeffler α α (μ * ((s ^ α : ℝ) : ℂ))
    with hv'def
  have hpow : Continuous (fun s : ℝ => ((s ^ α : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_rpow_const hα0.le)
  have hv : Continuous v :=
    (continuous_mittagLeffler hα0 one_pos).comp (continuous_const.mul hpow)
  have hEaa : Continuous (fun s : ℝ => mittagLeffler α α (μ * ((s ^ α : ℝ) : ℂ))) :=
    (continuous_mittagLeffler hα0 hα0).comp (continuous_const.mul hpow)
  have hv'm : Measurable v' :=
    (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_id.pow_const _))).mul
      hEaa.measurable
  have hvd : ∀ s, 0 < s → HasDerivAt v (v' s) s := fun s hs =>
    hasDerivAt_mittagLeffler_rpow hα0 μ hs
  have hv'c : ∀ T, ContinuousOn v' (Ioc 0 T) := by
    intro T
    apply ContinuousOn.mul _ hEaa.continuousOn
    apply ContinuousOn.mul continuousOn_const
    apply Complex.continuous_ofReal.comp_continuousOn
    apply ContinuousOn.rpow_const continuousOn_id
    intro s hs; left; exact hs.1.ne'
  obtain ⟨CE, hCE⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t)).exists_bound_of_continuousOn
    hEaa.continuousOn
  have hCE0 : 0 ≤ CE := (norm_nonneg _).trans (hCE 0 ⟨le_rfl, ht⟩)
  have hv'b : ∀ r ∈ Ioc (0:ℝ) t, ‖v' r‖ ≤ ‖μ‖ * CE * r ^ (α - 1) := by
    intro r hr
    simp only [hv'def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hr.1.le _)]
    have := hCE r ⟨hr.1.le, hr.2⟩
    have h1 : 0 ≤ r ^ (α - 1) := Real.rpow_nonneg hr.1.le _
    calc ‖μ‖ * r ^ (α - 1) * ‖mittagLeffler α α (μ * ((r ^ α : ℝ) : ℂ))‖
        ≤ ‖μ‖ * r ^ (α - 1) * CE := mul_le_mul_of_nonneg_left this (by positivity)
      _ = ‖μ‖ * CE * r ^ (α - 1) := by ring
  -- 在每个 s ∈ (0,t] 的核可积性
  have hKs : ∀ s ∈ Ioc (0:ℝ) t,
      IntervalIntegrable (fun r => (s - r) ^ (-α) * ‖v' r‖) volume 0 s := by
    intro s hs
    have hk := intervalIntegrable_rl_kernel (γ := 1 - α) (p := α - 1) (by linarith)
      (by linarith) hs.1
    refine (hk.const_mul (‖μ‖ * CE)).mono_fun' ?_ ?_
    · exact (((measurable_const.sub measurable_id).pow_const _).mul hv'm.norm).aestronglyMeasurable
    · rw [uIoc_of_le hs.1.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hsr : 0 ≤ s - r := by linarith [hr.2]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hsr _), abs_norm,
        show (1 - α - 1) = -α by ring]
      calc (s - r) ^ (-α) * ‖v' r‖ ≤ (s - r) ^ (-α) * (‖μ‖ * CE * r ^ (α - 1)) :=
            mul_le_mul_of_nonneg_left (hv'b r ⟨hr.1, hr.2.trans hs.2⟩) (Real.rpow_nonneg hsr _)
        _ = ‖μ‖ * CE * ((s - r) ^ (-α) * r ^ (α - 1)) := by ring
  -- ρ = |v|²，ρ' = 2 Re(conj v v')
  set ρ' : ℝ → ℝ := fun s => 2 * ((starRingEnd ℂ) (v s) * v' s).re with hρ'
  set D : ℝ → ℝ := fun s => rlR (1 - α) ρ' s with hD
  -- ∂^α|v|² ≤ 0 于 [0,t]
  have hDle : ∀ s ∈ Icc (0:ℝ) t, D s ≤ 0 := by
    intro s hs
    rcases hs.1.eq_or_lt with h0 | hspos
    · subst h0; simp [hD]
    have hal := alikhanov_complex hα0 hα1 hspos hv hv'm
      (fun r hr => hvd r hr.1) (hv'c s) (hKs s ⟨hspos, hs.2⟩)
    rw [caputo_mittagLeffler hα0 hα1 hspos μ] at hal
    have hre : ((starRingEnd ℂ) (v s) * (μ * mittagLeffler α 1 (μ * ((s ^ α : ℝ) : ℂ)))).re
        = μ.re * ‖v s‖ ^ 2 := by
      have : (starRingEnd ℂ) (v s) * (μ * v s) = μ * ((Complex.normSq (v s) : ℝ) : ℂ) := by
        rw [← Complex.mul_conj]; ring
      simp only [hvdef] at this ⊢
      rw [this, Complex.re_mul_ofReal, Complex.normSq_eq_norm_sq]
    rw [hre] at hal
    have : μ.re * ‖v s‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hμ (by positivity)
    simp only [hD]
    linarith
  -- ρ' 在 [0,t] 上可积
  obtain ⟨Cv, hCv⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t)).exists_bound_of_continuousOn
    hv.continuousOn
  have hρ'm : Measurable ρ' :=
    ((Complex.measurable_re.comp ((Complex.continuous_conj.measurable.comp hv.measurable).mul
      hv'm)).const_mul 2)
  have hρ'i : IntervalIntegrable ρ' volume 0 t := by
    have hp := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (by linarith : -1 < α - 1)
    refine (hp.const_mul (2 * Cv * (‖μ‖ * CE))).mono_fun' hρ'm.aestronglyMeasurable ?_
    rw [uIoc_of_le htpos.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h1 : |((starRingEnd ℂ) (v r) * v' r).re| ≤ ‖v r‖ * ‖v' r‖ := by
      calc _ ≤ ‖(starRingEnd ℂ) (v r) * v' r‖ := Complex.abs_re_le_norm _
        _ = ‖v r‖ * ‖v' r‖ := by rw [norm_mul, Complex.norm_conj]
    have h2 := hCv r ⟨hr.1.le, hr.2⟩
    have h3 := hv'b r hr
    have hCv0 : 0 ≤ Cv := (norm_nonneg _).trans h2
    simp only [hρ', Real.norm_eq_abs, abs_mul, abs_two]
    calc 2 * |((starRingEnd ℂ) (v r) * v' r).re| ≤ 2 * (‖v r‖ * ‖v' r‖) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 2 * (Cv * (‖μ‖ * CE * r ^ (α - 1))) := by gcongr
      _ = 2 * Cv * (‖μ‖ * CE) * r ^ (α - 1) := by ring
  -- ρ(t) = ρ(0) + ∫₀ᵗ ρ'
  have hftc : ‖v t‖ ^ 2 = ‖v 0‖ ^ 2 + ∫ r in (0:ℝ)..t, ρ' r := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htpos.le
      ((hv.norm.pow 2).continuousOn) (fun x hx => hasDerivAt_norm_sq (hvd x hx.1)) hρ'i
    have e : (∫ r in (0:ℝ)..t, ρ' r) = ‖v t‖ ^ 2 - ‖v 0‖ ^ 2 := this
    linarith
  -- Caputo 反演（实值）
  have hinv := caputo_inversion (ρ := fun s => ((‖v s‖ ^ 2 : ℝ) : ℂ))
    (ρ' := fun s => ((ρ' s : ℝ) : ℂ)) hα0 hα1 htpos
    (Complex.measurable_ofReal.comp hρ'm) hρ'i.1.ofReal (by
      rw [hftc, intervalIntegral.integral_ofReal]; push_cast; ring)
  have hcap : ∀ s, caputo α (fun s => ((ρ' s : ℝ) : ℂ)) s = ((D s : ℝ) : ℂ) := fun s => by
    simp only [caputo, hD]; exact rlIntegral_ofReal _ _ _
  simp only [hcap] at hinv
  rw [rlIntegral_ofReal] at hinv
  have hreal : ‖v t‖ ^ 2 = ‖v 0‖ ^ 2 + rlR α D t := by exact_mod_cast hinv
  have hv0 : v 0 = 1 := by simp only [hvdef]; rw [Real.zero_rpow hα0.ne']; simp [hE0]
  rw [hv0, norm_one, one_pow] at hreal
  -- 1. 存在 s0 ∈ (0,t) 使 v s0 ≠ 1
  have hg0 : mittagLeffler α α (μ * (((0:ℝ) ^ α : ℝ) : ℂ)) ≠ 0 := by
    rw [Real.zero_rpow hα0.ne', Complex.ofReal_zero, mul_zero, mittagLeffler_succ hα0 hα0,
      zero_mul, add_zero]
    exact Complex.ofReal_ne_zero.mpr (inv_pos.mpr (Real.Gamma_pos_of_pos hα0)).ne'
  have hex : ∃ s0 ∈ Ioo (0:ℝ) t, v s0 ≠ 1 := by
    by_contra hcon
    push_neg at hcon
    have hz : ∀ s ∈ Ioo (0:ℝ) t, mittagLeffler α α (μ * ((s ^ α : ℝ) : ℂ)) = 0 := by
      intro s hs
      have hev : v =ᶠ[𝓝 s] fun _ => (1:ℂ) := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr using hcon r hr
      have h1 : HasDerivAt v 0 s := (hasDerivAt_const s (1:ℂ)).congr_of_eventuallyEq hev
      have h2 := (hvd s hs.1).unique h1
      simp only [hv'def] at h2
      rcases mul_eq_zero.mp h2 with h3 | h3
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · exact absurd h4 hμ0
        · exact absurd h4 (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hs.1 _).ne')
      · exact h3
    have hc := hEaa.continuousAt (x := 0)
    have hlim : Tendsto (fun s : ℝ => mittagLeffler α α (μ * ((s ^ α : ℝ) : ℂ))) (𝓝[>] 0)
        (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT htpos] with s hs using (hz s hs).symm
    exact hg0 (tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hlim)
  obtain ⟨s0, hs0, hvs0⟩ := hex
  set a0 := ‖v s0 - 1‖ with ha0
  have ha0pos : 0 < a0 := norm_pos_iff.mpr (sub_ne_zero.mpr hvs0)
  obtain ⟨δ, hδ, hδv⟩ := Metric.continuousAt_iff.mp hv.continuousAt (a0 / 2) (by linarith)
  set η := min (δ / 2) (min (s0 / 2) ((t - s0) / 2)) with hη
  have hηpos : 0 < η := lt_min (by linarith) (lt_min (by linarith [hs0.1]) (by linarith [hs0.2]))
  have hη1 : η ≤ δ / 2 := min_le_left _ _
  have hη2 : η ≤ s0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ (t - s0) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hs1 : 0 < s0 - η := by linarith [hs0.1]
  have hs2 : s0 + η < t := by linarith [hs0.2]
  have hnear : ∀ s ∈ Icc (s0 - η) (s0 + η), a0 / 2 ≤ ‖v s - 1‖ := by
    intro s hs
    have hd : dist s s0 < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    have h1 := hδv hd
    rw [dist_eq_norm] at h1
    have h2 : a0 ≤ ‖v s - 1‖ + ‖v s - v s0‖ := by
      calc a0 = ‖(v s - 1) - (v s - v s0)‖ := by rw [ha0]; congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith
  -- 2. 在 [s0-η, s0+η] 上 D ≤ -c
  set Γi := (Real.Gamma (1 - α))⁻¹ with hΓi
  have hΓipos : 0 < Γi := inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
  set c := Γi * (t ^ (-α) * (a0 / 2) ^ 2) with hc
  have htα : 0 < t ^ (-α) := Real.rpow_pos_of_pos htpos _
  have hcpos : 0 < c := by positivity
  have hDc : ∀ s ∈ Icc (s0 - η) (s0 + η), D s ≤ -c := by
    intro s hs
    have hspos : 0 < s := hs1.trans_le hs.1
    have hst : s ≤ t := by linarith [hs.2]
    have hal := alikhanov_complex_strict hα0 hα1 hspos hv hv'm
      (fun r hr => hvd r hr.1) (hv'c s) (hKs s ⟨hspos, hst⟩)
    rw [caputo_mittagLeffler hα0 hα1 hspos μ] at hal
    have hre : ((starRingEnd ℂ) (v s) * (μ * mittagLeffler α 1 (μ * ((s ^ α : ℝ) : ℂ)))).re
        = μ.re * ‖v s‖ ^ 2 := by
      have : (starRingEnd ℂ) (v s) * (μ * v s) = μ * ((Complex.normSq (v s) : ℝ) : ℂ) := by
        rw [← Complex.mul_conj]; ring
      simp only [hvdef] at this ⊢
      rw [this, Complex.re_mul_ofReal, Complex.normSq_eq_norm_sq]
    rw [hre, hv0] at hal
    have h1 : μ.re * ‖v s‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hμ (by positivity)
    have h2 : t ^ (-α) ≤ s ^ (-α) := Real.rpow_le_rpow_of_nonpos hspos hst (by linarith)
    have h3 : (a0 / 2) ^ 2 ≤ ‖v s - 1‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hnear s hs) 2
    have h4 : t ^ (-α) * (a0 / 2) ^ 2 ≤ s ^ (-α) * ‖v s - 1‖ ^ 2 :=
      mul_le_mul h2 h3 (by positivity) (Real.rpow_nonneg hspos.le _)
    have h5 := mul_le_mul_of_nonneg_left h4 hΓipos.le
    simp only [hD]
    linarith
  -- 3. 核积分
  have hkDi : IntervalIntegrable (fun s => (t - s) ^ (α - 1) * D s) volume 0 t := by
    have hK := integrableOn_kernel_mul_caputo hα0 hα1 htpos
      (Complex.measurable_ofReal.comp hρ'm) hρ'i.1.ofReal
    have h2 : IntegrableOn (fun s => (t - s) ^ (α - 1) * D s) (Ioc 0 t) := by
      refine hK.re.congr_fun (fun s _ => ?_) measurableSet_Ioc
      show ((((t - s) ^ (α - 1) : ℝ) : ℂ) * caputo α (fun s => ((ρ' s : ℝ) : ℂ)) s).re = _
      rw [hcap s, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le htpos.le).mpr h2
  have hsub : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t →
      IntervalIntegrable (fun s => (t - s) ^ (α - 1) * D s) volume a b := fun a b ha hab hb =>
    hkDi.mono_set (by rw [uIcc_of_le hab, uIcc_of_le htpos.le]; exact Icc_subset_Icc ha hb)
  have hnp : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → ∫ s in a..b, (t - s) ^ (α - 1) * D s ≤ 0 := by
    intro a b ha hab hb
    have := intervalIntegral.integral_mono_on hab (hsub a b ha hab hb)
      (intervalIntegrable_const (c := (0:ℝ))) (fun s hs => mul_nonpos_of_nonneg_of_nonpos
        (Real.rpow_nonneg (by linarith [hs.2]) _) (hDle s ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    simpa using this
  have hmid : ∫ s in (s0 - η)..(s0 + η), (t - s) ^ (α - 1) * D s
      ≤ ∫ s in (s0 - η)..(s0 + η), -(t ^ (α - 1) * c) := by
    refine intervalIntegral.integral_mono_on (by linarith) (hsub _ _ hs1.le (by linarith) hs2.le)
      intervalIntegrable_const (fun s hs => ?_)
    have hts : 0 < t - s := by linarith [hs.2]
    have hk : t ^ (α - 1) ≤ (t - s) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hts (by linarith [hs.1]) (by linarith)
    have hD := hDc s hs
    have hDn : D s ≤ 0 := by linarith
    have h1 : (t - s) ^ (α - 1) * D s ≤ t ^ (α - 1) * D s := mul_le_mul_of_nonpos_right hk hDn
    have h2 : t ^ (α - 1) * D s ≤ t ^ (α - 1) * (-c) :=
      mul_le_mul_of_nonneg_left hD (Real.rpow_nonneg ht _)
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmid
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hsub 0 (s0 - η) le_rfl hs1.le (by linarith)) (hsub (s0 - η) t hs1.le (by linarith) le_rfl)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hsub (s0 - η) (s0 + η) hs1.le (by linarith) hs2.le) (hsub (s0 + η) t (by linarith) hs2.le le_rfl)
  have hA := hnp 0 (s0 - η) le_rfl hs1.le (by linarith)
  have hB := hnp (s0 + η) t (by linarith) hs2.le le_rfl
  have hpos : 0 < (s0 + η - (s0 - η)) * (t ^ (α - 1) * c) := by
    have : 0 < t ^ (α - 1) := Real.rpow_pos_of_pos htpos _
    have : 0 < s0 + η - (s0 - η) := by linarith
    positivity
  have hItot : ∫ s in (0:ℝ)..t, (t - s) ^ (α - 1) * D s < 0 := by
    rw [← hsplit1, ← hsplit2]; linarith
  have hRD : rlR α D t < 0 := by
    unfold rlR
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (Real.Gamma_pos_of_pos hα0)) hItot
  have hsq : ‖v t‖ ^ 2 < 1 := by linarith
  nlinarith [norm_nonneg (v t)]

/-- **无条件版本**：`0 < α ≤ 1` ⇒ `‖E_α(-ix)‖ ≤ 1`（x 实数）。
  不需要 M-Wright 表示 (★)。 -/
theorem norm_mittagLeffler_neg_I_mul_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    ‖mittagLeffler α 1 (-(Complex.I * x))‖ ≤ 1 := by
  rcases hα1.lt_or_eq with hlt | heq
  · rcases le_or_gt 0 x with hx | hx
    · have h := norm_mittagLeffler_le_one hα0 hlt (μ := -Complex.I) (by simp)
        (Real.rpow_nonneg hx α⁻¹)
      rwa [Real.rpow_inv_rpow hx hα0.ne', neg_mul] at h
    · have hx' : 0 ≤ -x := by linarith
      have h := norm_mittagLeffler_le_one hα0 hlt (μ := Complex.I) (by simp)
        (Real.rpow_nonneg hx' α⁻¹)
      rw [Real.rpow_inv_rpow hx' hα0.ne'] at h
      have e : Complex.I * (((-x : ℝ)) : ℂ) = -(Complex.I * x) := by push_cast; ring
      rwa [e] at h
  · subst heq
    rw [mittagLeffler_one_one, Complex.norm_exp]
    simp

/-- 实轴负半轴：`0 < α < 1`，`x ≥ 0` ⇒ `|E_α(-x)| ≤ 1`。 -/
theorem norm_mittagLeffler_neg_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {x : ℝ} (hx : 0 ≤ x) :
    ‖mittagLeffler α 1 (-(x : ℂ))‖ ≤ 1 := by
  have h := norm_mittagLeffler_le_one hα0 hα1 (μ := -1) (by simp) (Real.rpow_nonneg hx α⁻¹)
  rwa [Real.rpow_inv_rpow hx hα0.ne', neg_one_mul] at h

end InverseProblemsLean.Fractional
