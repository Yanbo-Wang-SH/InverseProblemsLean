/-
  分数阶微积分基础设施 · Alikhanov 不等式

      v(t) · ∂^α v(t) ≥ ½ ∂^α (v²)(t)      （0 < α < 1，v ∈ C¹，t > 0）

  其中 ∂^α w(t) = I^{1-α} w'(t) = Γ(1-α)⁻¹ ∫₀ᵗ (t-s)^{-α} w'(s) ds（实值 Caputo 导数）。

  证明：差 = Γ(1-α)⁻¹ F(t)，F(b) = ∫₀ᵇ (t-s)^{-α} (v(t)-v(s)) v'(s) ds。
  在 [0,b]（b < t）上分部积分（U = (t-s)^{-α}，V = -½(v(t)-v(s))²）：
      F(b) = -½(t-b)^{-α}(v(t)-v(b))² + ½ t^{-α}(v(t)-v(0))² + ½α ∫₀ᵇ (t-s)^{-α-1}(v(t)-v(s))² ds
           ≥ -½ M² (t-b)^{2-α}，
  令 b → t⁻ 得 F(t) ≥ 0。
-/
import InverseProblemsLean.Fractional.Gronwall

open Real MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Fractional

/-- **Alikhanov 不等式**。 -/
theorem alikhanov {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) {v v' : ℝ → ℝ}
    (hv : ∀ s, HasDerivAt v (v' s) s) (hv' : Continuous v') :
    1 / 2 * rlR (1 - α) (fun s => 2 * v s * v' s) t ≤ v t * rlR (1 - α) v' t := by
  have hβ : 0 < 1 - α := by linarith
  have hvc : Continuous v := continuous_iff_continuousAt.mpr (fun s => (hv s).continuousAt)
  -- 被积函数 g(s) = (t-s)^{-α}(v(t)-v(s))v'(s)
  set g : ℝ → ℝ := fun s => (t - s) ^ (1 - α - 1) * ((v t - v s) * v' s) with hg
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t)).exists_bound_of_continuousOn
    hv'.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t)).exists_bound_of_continuousOn
    ((continuous_const.sub hvc).mul hv').continuousOn
  have hgi : IntervalIntegrable g volume 0 t :=
    intervalIntegrable_kernel_mulR hβ ht ((continuous_const.sub hvc).mul hv').measurable
      (fun s hs => by have := hM2 s hs; rwa [Real.norm_eq_abs] at this)
  -- 1. 差 = Γ⁻¹ ∫ g
  have hdiff : v t * rlR (1 - α) v' t - 1 / 2 * rlR (1 - α) (fun s => 2 * v s * v' s) t
      = (Real.Gamma (1 - α))⁻¹ * ∫ s in (0:ℝ)..t, g s := by
    have hi1 := intervalIntegrable_kernel_mulR hβ ht hv'.measurable
      (fun s hs => by have := hM1 s hs; rwa [Real.norm_eq_abs] at this)
    obtain ⟨M3, hM3⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t)).exists_bound_of_continuousOn
      ((continuous_const.mul hvc).mul hv').continuousOn
    have hi2 := intervalIntegrable_kernel_mulR hβ ht ((continuous_const.mul hvc).mul hv').measurable
      (f := fun s => 2 * v s * v' s) (fun s hs => by have := hM3 s hs; rwa [Real.norm_eq_abs] at this)
    unfold rlR
    have e : ∫ s in (0:ℝ)..t, g s
        = (v t * ∫ s in (0:ℝ)..t, (t - s) ^ (1 - α - 1) * v' s)
          - (1 / 2 * ∫ s in (0:ℝ)..t, (t - s) ^ (1 - α - 1) * (2 * v s * v' s)) := by
      have h1 : ∫ s in (0:ℝ)..t, v t * ((t - s) ^ (1 - α - 1) * v' s)
          = v t * ∫ s in (0:ℝ)..t, (t - s) ^ (1 - α - 1) * v' s :=
        intervalIntegral.integral_const_mul _ _
      have h2 : ∫ s in (0:ℝ)..t, 1 / 2 * ((t - s) ^ (1 - α - 1) * (2 * v s * v' s))
          = 1 / 2 * ∫ s in (0:ℝ)..t, (t - s) ^ (1 - α - 1) * (2 * v s * v' s) :=
        intervalIntegral.integral_const_mul _ _
      rw [← h1, ← h2, ← intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _)]
      apply intervalIntegral.integral_congr; intro s _; simp only [hg]; ring
    rw [e]; ring
  -- 2. F(b) ≥ -½ M² (t-b)^{2-α}（0 ≤ b < t）
  have hvd : ∀ s ∈ Icc (0:ℝ) t, HasDerivWithinAt v (v' s) (Icc 0 t) s :=
    fun s _ => (hv s).hasDerivWithinAt
  have hlip : ∀ b ∈ Icc (0:ℝ) t, |v t - v b| ≤ M1 * (t - b) := by
    intro b hb
    have := norm_image_sub_le_of_norm_deriv_le_segment' (a := b) (b := t)
      (fun s hs => (hv s).hasDerivWithinAt) (fun s hs => hM1 s ⟨hb.1.trans hs.1, hs.2.le⟩)
      t ⟨hb.2, le_rfl⟩
    rwa [Real.norm_eq_abs] at this
  have hFb : ∀ b ∈ Ico (0:ℝ) t, -(1 / 2) * M1 ^ 2 * (t - b) ^ (2 - α) ≤ ∫ s in (0:ℝ)..b, g s := by
    intro b hb
    have htb : 0 < t - b := by linarith [hb.2]
    -- U(s) = (t-s)^{-α}，V(s) = -½(v(t)-v(s))²
    have hU : ∀ s ∈ uIcc (0:ℝ) b, HasDerivAt (fun s => (t - s) ^ (1 - α - 1))
        (α * (t - s) ^ (1 - α - 1 - 1)) s := by
      intro s hs
      rw [uIcc_of_le hb.1] at hs
      have hts : 0 < t - s := by linarith [hs.2]
      have h1 := (Real.hasDerivAt_rpow_const (p := 1 - α - 1) (Or.inl hts.ne')).comp s
        ((hasDerivAt_const s t).sub (hasDerivAt_id' s))
      exact h1.congr_deriv (by ring)
    have hV : ∀ s ∈ uIcc (0:ℝ) b, HasDerivAt (fun s => -(1 / 2) * ((v t - v s) * (v t - v s)))
        ((v t - v s) * v' s) s := by
      intro s _
      have h1 := (((hasDerivAt_const s (v t)).sub (hv s)).mul
        ((hasDerivAt_const s (v t)).sub (hv s))).const_mul (-(1 / 2))
      exact h1.congr_deriv (by first | (simp only [Pi.sub_apply]; ring) | ring)
    have hU'i : IntervalIntegrable (fun s => α * (t - s) ^ (1 - α - 1 - 1)) volume 0 b := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      intro s hs; rw [uIcc_of_le hb.1] at hs; left
      exact (show (0:ℝ) < t - s by linarith [hs.2, hb.2]).ne'
    have hV'i : IntervalIntegrable (fun s => (v t - v s) * v' s) volume 0 b :=
      ((continuous_const.sub hvc).mul hv').intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hV hU'i hV'i
    have hgb : ∫ s in (0:ℝ)..b, g s
        = ∫ s in (0:ℝ)..b, (t - s) ^ (1 - α - 1) * ((v t - v s) * v' s) := rfl
    rw [hgb, hibp]
    -- 三项中后两项非负
    have hT2 : 0 ≤ -((t - 0) ^ (1 - α - 1) * (-(1 / 2) * ((v t - v 0) * (v t - v 0)))) := by
      have h0 : 0 ≤ (t - 0) ^ (1 - α - 1) := Real.rpow_nonneg (by linarith) _
      have := mul_nonneg h0 (mul_self_nonneg (v t - v 0))
      nlinarith
    have hT3 : 0 ≤ -∫ s in (0:ℝ)..b, α * (t - s) ^ (1 - α - 1 - 1)
        * (-(1 / 2) * ((v t - v s) * (v t - v s))) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg hb.1
      intro s hs
      have h0 : 0 ≤ (t - s) ^ (1 - α - 1 - 1) := Real.rpow_nonneg (by linarith [hs.2, hb.2]) _
      have h1 : 0 ≤ α * (t - s) ^ (1 - α - 1 - 1) := mul_nonneg hα0.le h0
      have := mul_nonneg h1 (mul_self_nonneg (v t - v s))
      nlinarith
    -- 第一项 ≥ -½M²(t-b)^{2-α}
    have hT1 : -(1 / 2) * M1 ^ 2 * (t - b) ^ (2 - α)
        ≤ (t - b) ^ (1 - α - 1) * (-(1 / 2) * ((v t - v b) * (v t - v b))) := by
      have hl := hlip b ⟨hb.1, hb.2.le⟩
      have hsq : (v t - v b) ^ 2 ≤ M1 ^ 2 * (t - b) ^ 2 := by
        have h0 : 0 ≤ M1 * (t - b) := (abs_nonneg _).trans hl
        calc (v t - v b) ^ 2 = |v t - v b| ^ 2 := (sq_abs _).symm
          _ ≤ (M1 * (t - b)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hl 2
          _ = M1 ^ 2 * (t - b) ^ 2 := by ring
      have hp : (t - b) ^ (1 - α - 1) * (t - b) ^ 2 = (t - b) ^ (2 - α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add htb]; norm_num; ring_nf
      have hpos : 0 ≤ (t - b) ^ (1 - α - 1) := Real.rpow_nonneg htb.le _
      have := mul_le_mul_of_nonneg_left hsq hpos
      nlinarith
    linarith
  -- 3. 令 b → t⁻
  have hFc : ContinuousOn (fun b => ∫ s in (0:ℝ)..b, g s) (uIcc 0 t) :=
    intervalIntegral.continuousOn_primitive_interval
      (by rw [uIcc_of_le ht.le]; exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr hgi.1)
  have hlim1 : Tendsto (fun b => ∫ s in (0:ℝ)..b, g s) (𝓝[<] t) (𝓝 (∫ s in (0:ℝ)..t, g s)) := by
    have hmem : t ∈ uIcc (0:ℝ) t := by rw [uIcc_of_le ht.le]; exact ⟨ht.le, le_rfl⟩
    have hsub : Ioo (0:ℝ) t ⊆ uIcc 0 t := fun s hs => by
      rw [uIcc_of_le ht.le]; exact ⟨hs.1.le, hs.2.le⟩
    have h : ContinuousWithinAt (fun b => ∫ s in (0:ℝ)..b, g s) (Ioo 0 t) t :=
      ContinuousWithinAt.mono (hFc t hmem) hsub
    rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT ht] at h
  have hlim2 : Tendsto (fun b => -(1 / 2) * M1 ^ 2 * (t - b) ^ (2 - α)) (𝓝[<] t) (𝓝 0) := by
    have hc : ContinuousAt (fun b : ℝ => -(1 / 2) * M1 ^ 2 * (t - b) ^ (2 - α)) t := by
      apply ContinuousAt.mul continuousAt_const
      exact (Real.continuousAt_rpow_const (t - t) (2 - α) (Or.inr (by linarith))).comp
        (continuousAt_const.sub continuousAt_id)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))
    simpa [sub_self, Real.zero_rpow (show (2 - α) ≠ 0 by linarith)] using this
  have hev : ∀ᶠ b in 𝓝[<] t, -(1 / 2) * M1 ^ 2 * (t - b) ^ (2 - α) ≤ ∫ s in (0:ℝ)..b, g s := by
    filter_upwards [Ioo_mem_nhdsLT ht] with b hb
    exact hFb b ⟨hb.1.le, hb.2⟩
  have hF0 : 0 ≤ ∫ s in (0:ℝ)..t, g s := le_of_tendsto_of_tendsto hlim2 hlim1 hev
  have hG : 0 ≤ (Real.Gamma (1 - α))⁻¹ := inv_nonneg.mpr (Real.Gamma_pos_of_pos hβ).le
  have := mul_nonneg hG hF0
  linarith [hdiff]

end InverseProblemsLean.Fractional
