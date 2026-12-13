/-
  Mittag-Leffler 乘子 c(λ) 的整函数性与零点

  c(λ) = ρ(0) g_λ(T) + ∫₀ᵀ ρ'(T-s) g_λ(s) ds,  g_λ(s) = 1 - E_α(-iλ s^α)
  (i)  把 λ 延拓到复平面，c 是整函数；
  (ii) 若 ρ(T) ≠ 0，则对任意 δ，{λ ≥ δ : c(λ) = 0} 有限（需 M-Wright 密度 (★)）。

  (i) 用含参积分求导（导数在球上一致有界：E_α 的导数连续，在紧集上有界）；
  (ii) 由 `CLimit` 中的极限得 λ 大时 c ≠ 0；若零点无穷，则在紧区间上有聚点，
       整函数恒等定理推出 c ≡ 0，矛盾。证明直接用控制求导。
-/
import InverseProblemsLean.Fractional.CLimit

open Real MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Fractional

/-- 复参数的 `g_z(s) = 1 - E_α(-iz s^α)`。 -/
noncomputable def gC (α : ℝ) (z : ℂ) (s : ℝ) : ℂ :=
  1 - mittagLeffler α 1 (-Complex.I * z * ((s ^ α : ℝ) : ℂ))

/-- 复参数的乘子 `c(z)`。 -/
noncomputable def cMultC (α T : ℝ) (ρ0 : ℂ) (ρ' : ℝ → ℂ) (z : ℂ) : ℂ :=
  ρ0 * gC α z T + ∫ s in (0:ℝ)..T, ρ' (T - s) * gC α z s

lemma cMultC_ofReal (α T lam : ℝ) (ρ0 : ℂ) (ρ' : ℝ → ℂ) :
    cMultC α T ρ0 ρ' (lam : ℂ) = cMult α T lam ρ0 ρ' := rfl

/-- **(i)**：`c` 是整函数。 -/
theorem differentiable_cMultC {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (ρ0 : ℂ) {ρ' : ℝ → ℂ}
    (hρ'm : Measurable ρ') (hρ' : IntegrableOn ρ' (Ioc 0 T)) :
    Differentiable ℂ (cMultC α T ρ0 ρ') := by
  set E : ℂ → ℂ := mittagLeffler α 1 with hE
  have hEd : Differentiable ℂ E := differentiable_mittagLeffler hα one_pos
  set D : ℂ → ℂ := deriv E with hD
  have hDc : Continuous D := (hEd.contDiff (n := 1)).continuous_deriv le_rfl
  have hpow : Continuous (fun s : ℝ => ((s ^ α : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_rpow_const hα.le)
  set μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) T) with hμ
  set F : ℂ → ℝ → ℂ := fun z s => ρ' (T - s) * gC α z s with hF
  set F' : ℂ → ℝ → ℂ := fun z s =>
    ρ' (T - s) * -(D (-Complex.I * z * ((s ^ α : ℝ) : ℂ)) * (-Complex.I * ((s ^ α : ℝ) : ℂ)))
    with hF'
  have hρr : Measurable (fun s : ℝ => ρ' (T - s)) := hρ'm.comp (measurable_const.sub measurable_id)
  have hFm : ∀ z, Measurable (F z) := fun z =>
    hρr.mul (continuous_const.sub ((hEd.continuous).comp
      (continuous_const.mul hpow))).measurable
  have hi := intervalIntegrable_reflect hT hρ'
  have hcF : ∀ z, Continuous (fun s => gC α z s) := fun z =>
    continuous_const.sub ((hEd.continuous).comp (continuous_const.mul hpow))
  intro z0
  set R : ℝ := (‖z0‖ + 1) * T ^ α with hR
  obtain ⟨Dm, hDm⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
    hDc.continuousOn
  have hTα : 0 ≤ T ^ α := Real.rpow_nonneg hT α
  have hbound : ∀ s ∈ Ioc (0:ℝ) T, ∀ z ∈ Metric.ball z0 1,
      ‖F' z s‖ ≤ ‖ρ' (T - s)‖ * (Dm * T ^ α) := by
    intro s hs z hz
    have hsα : s ^ α ≤ T ^ α := Real.rpow_le_rpow hs.1.le hs.2 hα.le
    have hsα0 : 0 ≤ s ^ α := Real.rpow_nonneg hs.1.le α
    have hz1 : ‖z‖ ≤ ‖z0‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      calc ‖z‖ = ‖z0 + (z - z0)‖ := by ring_nf
        _ ≤ ‖z0‖ + ‖z - z0‖ := norm_add_le _ _
        _ ≤ ‖z0‖ + 1 := by linarith
    have hnc : ‖-Complex.I * ((s ^ α : ℝ) : ℂ)‖ = s ^ α := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hsα0]
    have hu : -Complex.I * z * ((s ^ α : ℝ) : ℂ) ∈ Metric.closedBall (0:ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right,
        show -Complex.I * z * ((s ^ α : ℝ) : ℂ) = z * (-Complex.I * ((s ^ α : ℝ) : ℂ)) by ring,
        norm_mul, hnc, hR]
      exact mul_le_mul hz1 hsα hsα0 (by positivity)
    have hD1 := hDm _ hu
    have hDm0 : 0 ≤ Dm := (norm_nonneg _).trans hD1
    simp only [hF', norm_mul, norm_neg, hnc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hD1 hsα hsα0 hDm0) (norm_nonneg _)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := F') (x₀ := z0) (bound := fun s => ‖ρ' (T - s)‖ * (Dm * T ^ α))
    (s := Metric.ball z0 1) (Metric.ball_mem_nhds z0 one_pos)
    (Eventually.of_forall fun z => (hFm z).aestronglyMeasurable)
    ((hi.mul_continuousOn (hcF z0).continuousOn).1)
    ((hρr.mul ((hDc.comp (continuous_const.mul hpow)).mul
      (continuous_const.mul hpow)).neg.measurable).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact fun z hz => hbound s hs z hz)
    (hi.norm.1.mul_const _)
    (Eventually.of_forall fun s z _ => by
      have hu : HasDerivAt (fun x : ℂ => -Complex.I * x * ((s ^ α : ℝ) : ℂ))
          (-Complex.I * ((s ^ α : ℝ) : ℂ)) z := by
        simpa using ((hasDerivAt_id z).const_mul (-Complex.I)).mul_const ((s ^ α : ℝ) : ℂ)
      have h2 := (((hEd _).hasDerivAt.comp z hu).const_sub 1).const_mul (ρ' (T - s))
      exact h2)
  have hfun : cMultC α T ρ0 ρ' = fun z => ρ0 * gC α z T + ∫ s, F z s ∂μ := by
    funext z
    simp only [cMultC, hF, hμ, intervalIntegral.integral_of_le hT]
  rw [hfun]
  have hg : DifferentiableAt ℂ (fun z => gC α z T) z0 := by
    unfold gC
    exact ((hEd _).comp z0 ((differentiableAt_id.const_mul _).mul_const _)).const_sub 1
  exact (hg.const_mul ρ0).add key.2.differentiableAt

/-- **(ii)**：若 ρ(T) ≠ 0，则 `{λ ≥ δ : c(λ) = 0}` 有限。 -/
theorem finite_zeros_cMult {α T : ℝ} {Mw : ℝ → ℝ} (hα : 0 < α) (hM : IsMWrightDensity α Mw)
    (hT : 0 < T) {ρ ρ' : ℝ → ℂ} (hρ'm : Measurable ρ') (hρ' : IntegrableOn ρ' (Ioc 0 T))
    (hρT : ρ T = ρ 0 + ∫ r in (0:ℝ)..T, ρ' r) (hρT0 : ρ T ≠ 0) (δ : ℝ) :
    {lam : ℝ | δ ≤ lam ∧ cMult α T lam (ρ 0) ρ' = 0}.Finite := by
  -- λ 大时 c ≠ 0
  have hev := (tendsto_cMult hα hM hT hρ'm hρ' hρT).eventually
    ((isClosed_singleton (x := (0:ℂ))).isOpen_compl.mem_nhds hρT0)
  obtain ⟨Λ0, hΛ0⟩ := eventually_atTop.mp hev
  set Z := {lam : ℝ | δ ≤ lam ∧ cMult α T lam (ρ 0) ρ' = 0} with hZ
  have hsub : Z ⊆ Icc δ Λ0 := by
    intro lam hl
    refine ⟨hl.1, le_of_lt (not_le.mp fun h => ?_)⟩
    exact hΛ0 lam h hl.2
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc hsub
  rw [accPt_iff_frequently_nhdsNE] at hx
  -- 转到复平面上的聚点
  have htend : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun y hy => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy ⊢
        exact fun h => hy (Complex.ofReal_injective h))
  have hfreq : ∃ᶠ w in 𝓝[≠] (x : ℂ), cMultC α T (ρ 0) ρ' w = 0 :=
    htend.frequently_map _ (fun y hy => by rw [cMultC_ofReal]; exact hy.2) hx
  have hd := differentiable_cMultC hα hT.le (ρ 0) hρ'm hρ'
  have han : AnalyticOnNhd ℂ (cMultC α T (ρ 0) ρ') univ :=
    hd.differentiableOn.analyticOnNhd isOpen_univ
  have h0 := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ _) hfreq
  have hc := h0 (mem_univ ((Λ0 : ℝ) : ℂ))
  rw [Pi.zero_apply, cMultC_ofReal] at hc
  exact hΛ0 Λ0 le_rfl hc

end InverseProblemsLean.Fractional
