/-
  分数阶微积分基础设施 · 一般 ρ 的终端时刻模态关系

  方程 i∂^α y + L y = ρ(t) f(x) 的第 n 个 Fourier 系数满足
      y = (-iλ) I^α y + I^α(-i ρ f),
  本文件证明
      λ y(T) = -c(λ) f,   c(λ) = ρ(0) g_λ(T) + ∫_0^T ρ'(T-s) g_λ(s) ds,
      g_λ(s) = 1 - E_α(-iλ s^α)。
  证明用 ρ(s) = ρ(0) + ∫_0^s ρ' 加三角形上的 Fubini，
  内层积分正是 ρ ≡ 1 时的显式函数 W(t) = t^α E_{α,α+1}(μ t^α)（μ W = E_α(μ t^α) - 1）。

    * `integral_triangle_swap`：∫_0^T k(s) ∫_0^s h(r) dr ds = ∫_0^T h(r) ∫_r^T k(s) ds dr；
    * `modal_solution_general`：一般有界可测 q 时 y(T) = (Duhamel 项)(T)；
    * `modal_final_time_general`：终端时刻模态关系（ρ 绝对连续、有界可测）。
-/
import InverseProblemsLean.Fractional.Modal
import Mathlib.MeasureTheory.Integral.Prod

open Real MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Fractional

/-! ## 三角形上的 Fubini -/

theorem integral_triangle_swap {T : ℝ} (hT : 0 ≤ T) {k h : ℝ → ℂ}
    (hk : IntegrableOn k (Ioc 0 T)) (hh : IntegrableOn h (Ioc 0 T)) :
    ∫ s in (0:ℝ)..T, k s * ∫ r in (0:ℝ)..s, h r
      = ∫ r in (0:ℝ)..T, h r * ∫ s in r..T, k s := by
  set μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) T) with hμ
  set S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  set F : ℝ × ℝ → ℂ := S.indicator (fun p => k p.1 * h p.2) with hF
  have hFint : Integrable F (μ.prod μ) := (Integrable.mul_prod hk hh).indicator hSm
  have hswap := integral_integral_swap (f := fun s r => F (s, r)) hFint
  have hL : ∀ s ∈ Ioc (0:ℝ) T, ∫ r, F (s, r) ∂μ = k s * ∫ r in (0:ℝ)..s, h r := by
    intro s hs
    have e : (fun r => F (s, r)) = fun r => (Iic s).indicator (fun r => k s * h r) r := by
      funext r
      simp only [hF, Set.indicator_apply, hS, Set.mem_setOf_eq, Set.mem_Iic]
    rw [e, intervalIntegral.integral_of_le hs.1.le, ← integral_const_mul, hμ,
      setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hs.2]
  have hR : ∀ r ∈ Ioc (0:ℝ) T, ∫ s, F (s, r) ∂μ = h r * ∫ s in r..T, k s := by
    intro r hr
    have e : (fun s => F (s, r)) = fun s => (Ici r).indicator (fun s => k s * h r) s := by
      funext s
      simp only [hF, Set.indicator_apply, hS, Set.mem_setOf_eq, Set.mem_Ici]
    have hset : Ioc (0:ℝ) T ∩ Ici r = Icc r T := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_lt_of_le hr.1 h1, h2⟩, h1⟩
    rw [e, hμ, setIntegral_indicator measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
      integral_mul_const, ← intervalIntegral.integral_of_le hr.2]
    ring
  calc ∫ s in (0:ℝ)..T, k s * ∫ r in (0:ℝ)..s, h r
      = ∫ s, ∫ r, F (s, r) ∂μ ∂μ := by
        rw [intervalIntegral.integral_of_le hT, hμ]
        exact setIntegral_congr_fun measurableSet_Ioc (fun s hs => (hL s hs).symm)
    _ = ∫ r, ∫ s, F (s, r) ∂μ ∂μ := hswap
    _ = ∫ r in (0:ℝ)..T, h r * ∫ s in r..T, k s := by
        rw [intervalIntegral.integral_of_le hT, hμ]
        exact setIntegral_congr_fun measurableSet_Ioc hR

/-! ## 一般源项的模态解 -/

/-- y 可测、在 `[0,T]` 上有界并满足 `y = μ I^α y + I^α q`（q 有界可测），则 y(T) 等于 Duhamel 项。 -/
theorem modal_solution_general {α M T My : ℝ} (hα : 0 < α) (hT : 0 < T) (μ : ℂ)
    {q y : ℝ → ℂ} (hq : Measurable q) (hqb : ∀ r, ‖q r‖ ≤ M)
    (hym : Measurable y) (hyb : ∀ s ∈ Icc (0:ℝ) T, ‖y s‖ ≤ My)
    (heq : ∀ s ∈ Icc (0:ℝ) T, y s = μ * rlIntegral α y s + rlIntegral α q s) :
    y T = duhamel α μ q T := by
  obtain ⟨g, hgm, hgeq⟩ := exists_measurable_duhamel hα μ hq
  obtain ⟨C, hC⟩ := norm_duhamel_le (t := T) hα μ hq hqb
  have hgb : ∀ s ∈ Icc (0:ℝ) T, ‖g s‖ ≤ max C 0 := by
    intro s hs
    rw [← hgeq s hs.1]
    rcases eq_or_lt_of_le hs.1 with h0 | hpos
    · subst h0; simp [duhamel]
    · exact (hC s ⟨hpos, hs.2⟩).trans (le_max_left _ _)
  have hgeq2 : ∀ s ∈ Icc (0:ℝ) T, g s = μ * rlIntegral α g s + rlIntegral α q s := by
    intro s hs
    rw [← hgeq s hs.1, rlIntegral_congr_on hs.1 (fun r hr => (hgeq r hr.1).symm)]
    rcases eq_or_lt_of_le hs.1 with h0 | hpos
    · subst h0; simp [duhamel]
    · exact duhamel_integral_eq hα hpos μ hq hqb
  set d : ℝ → ℂ := fun s => y s - g s with hd
  have hdm : Measurable d := hym.sub hgm
  have hdb : ∀ s ∈ Icc (0:ℝ) T, ‖d s‖ ≤ My + max C 0 := fun s hs =>
    (norm_sub_le _ _).trans (add_le_add (hyb s hs) (hgb s hs))
  have hdeq : ∀ s ∈ Icc (0:ℝ) T, d s = μ * rlIntegral α d s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | hspos
    · subst h0
      simp only [hd, rlIntegral_zero_time, mul_zero]
      rw [heq 0 hs, hgeq2 0 hs]; simp
    · have hyi := intervalIntegrable_kernel_mul hα hspos hym
        (fun r hr => hyb r ⟨hr.1, hr.2.trans hs.2⟩)
      have hgi := intervalIntegrable_kernel_mul hα hspos hgm
        (fun r hr => hgb r ⟨hr.1, hr.2.trans hs.2⟩)
      simp only [hd]
      rw [rlIntegral_sub α y g s hyi hgi, heq s hs, hgeq2 s hs]
      ring
  have h := volterra_unique_local hα hdm hdb hdeq T ⟨hT, le_rfl⟩
  simp only [hd, sub_eq_zero] at h
  rw [h, hgeq T hT.le]

/-! ## 核的原函数 -/

/-- `P(t) = ∫_0^t τ^{α-1} E_{α,α}(μ τ^α) dτ`。 -/
noncomputable def mlPrim (α : ℝ) (μ : ℂ) (t : ℝ) : ℂ :=
  ∫ τ in (0:ℝ)..t, ((τ ^ (α - 1) : ℝ) : ℂ) * mittagLeffler α α (μ * ((τ ^ α : ℝ) : ℂ))

lemma duhamel_one_eq_mlPrim (α : ℝ) (μ : ℂ) (t : ℝ) :
    duhamel α μ (fun _ => 1) t = mlPrim α μ t := by
  unfold duhamel mlPrim
  simp only [mul_one]
  have h := intervalIntegral.integral_comp_sub_left
    (fun τ : ℝ => ((τ ^ (α - 1) : ℝ) : ℂ) * mittagLeffler α α (μ * ((τ ^ α : ℝ) : ℂ)))
    (a := 0) (b := t) t
  simp only [sub_self, sub_zero] at h
  exact h

lemma integral_kernel_tail (α : ℝ) (μ : ℂ) (r T : ℝ) :
    ∫ s in r..T, (((T - s) ^ (α - 1) : ℝ) : ℂ) * mittagLeffler α α (μ * (((T - s) ^ α : ℝ) : ℂ))
      = mlPrim α μ (T - r) := by
  unfold mlPrim
  have h := intervalIntegral.integral_comp_sub_left
    (fun τ : ℝ => ((τ ^ (α - 1) : ℝ) : ℂ) * mittagLeffler α α (μ * ((τ ^ α : ℝ) : ℂ)))
    (a := r) (b := T) T
  simp only [sub_self] at h
  exact h

/-- `μ P(t) = E_α(μ t^α) - 1`（t ≥ 0）。 -/
lemma mul_mlPrim {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (μ : ℂ) :
    μ * mlPrim α μ t = mittagLeffler α 1 (μ * ((t ^ α : ℝ) : ℂ)) - 1 := by
  rw [← duhamel_one_eq_mlPrim]; exact mul_duhamel_one hα ht μ

/-! ## 终端时刻模态关系（一般 ρ） -/

/-- **终端时刻模态关系.** 设 ρ 有界可测且在 `[0,T]` 上绝对连续
（`ρ(s) = ρ(0) + ∫_0^s ρ'`，ρ' 可积）。若第 n 个系数 y 满足
`y = (-iλ) I^α y + I^α(-i ρ f)` 且在 `[0,T]` 上有界可测，则
`λ y(T) = -(ρ(0) g(T) + ∫_0^T ρ'(T-s) g(s) ds) f`，`g(s) = 1 - E_α(-iλ s^α)`。 -/
theorem modal_final_time_general {α T lam My Mρ : ℝ} (hα : 0 < α) (hT : 0 < T) (f : ℂ)
    {ρ ρ' y : ℝ → ℂ} (hρm : Measurable ρ) (hρb : ∀ r, ‖ρ r‖ ≤ Mρ)
    (hρ' : IntegrableOn ρ' (Ioc 0 T))
    (hρ : ∀ s ∈ Icc (0:ℝ) T, ρ s = ρ 0 + ∫ r in (0:ℝ)..s, ρ' r)
    (hym : Measurable y) (hyb : ∀ s ∈ Icc (0:ℝ) T, ‖y s‖ ≤ My)
    (heq : ∀ s ∈ Icc (0:ℝ) T,
      y s = (-Complex.I * lam) * rlIntegral α y s
        + rlIntegral α (fun r => -Complex.I * (ρ r * f)) s) :
    (lam : ℂ) * y T
      = -(ρ 0 * (1 - mittagLeffler α 1 (-Complex.I * lam * ((T ^ α : ℝ) : ℂ)))
          + ∫ s in (0:ℝ)..T, ρ' (T - s)
              * (1 - mittagLeffler α 1 (-Complex.I * lam * ((s ^ α : ℝ) : ℂ)))) * f := by
  set μ : ℂ := -Complex.I * lam with hμ
  have hMρ : 0 ≤ Mρ := (norm_nonneg _).trans (hρb 0)
  -- 1. y(T) = Duhamel 项
  have hqm : Measurable fun r => -Complex.I * (ρ r * f) :=
    measurable_const.mul (hρm.mul measurable_const)
  have hqb : ∀ r, ‖-Complex.I * (ρ r * f)‖ ≤ Mρ * ‖f‖ := by
    intro r; rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hρb r) (norm_nonneg _)
  have h1 := modal_solution_general hα hT μ hqm hqb hym hyb heq
  -- 核 k(s) = (T-s)^{α-1} E_{α,α}(μ (T-s)^α)
  set k : ℝ → ℂ := fun s => (((T - s) ^ (α - 1) : ℝ) : ℂ)
    * mittagLeffler α α (μ * (((T - s) ^ α : ℝ) : ℂ)) with hk
  have hduh : duhamel α μ (fun r => -Complex.I * (ρ r * f)) T
      = -Complex.I * f * ∫ s in (0:ℝ)..T, k s * ρ s := by
    unfold duhamel
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun s _ => by simp only [hk]; ring)
  -- k 可积
  have hkC : Continuous fun s : ℝ => mittagLeffler α α (μ * (((T - s) ^ α : ℝ) : ℂ)) :=
    (continuous_mittagLeffler hα hα).comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((Real.continuous_rpow_const hα.le).comp (continuous_const.sub continuous_id))))
  have hkI : IntervalIntegrable k volume 0 T := by
    have hker := intervalIntegrable_sub_rpow (t := T) (by linarith : -1 < α - 1)
    have hkerC : IntervalIntegrable (fun s => (((T - s) ^ (α - 1) : ℝ) : ℂ)) volume 0 T :=
      ⟨(hker.1).ofReal (𝕜 := ℂ), by rw [Ioc_eq_empty (by linarith)]; exact integrableOn_empty⟩
    exact hkerC.mul_continuousOn hkC.continuousOn
  have hkρ : IntervalIntegrable (fun s => k s * ρ s) volume 0 T := by
    refine ⟨?_, by rw [Ioc_eq_empty (by linarith)]; exact integrableOn_empty⟩
    refine ((hkI.1).norm.mul_const Mρ).mono'
      ((hkI.1).aestronglyMeasurable.mul hρm.aestronglyMeasurable) ?_
    filter_upwards with s
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hρb s) (norm_nonneg _)
  have hkρ0 : IntervalIntegrable (fun s => k s * ρ 0) volume 0 T := hkI.mul_const _
  -- 2. ∫ k ρ = ρ(0) ∫ k + ∫ k(s) ∫_0^s ρ'
  have hsplit : ∫ s in (0:ℝ)..T, k s * ρ s
      = ρ 0 * mlPrim α μ T + ∫ s in (0:ℝ)..T, k s * ∫ r in (0:ℝ)..s, ρ' r := by
    have hk0 : ∫ s in (0:ℝ)..T, k s = mlPrim α μ T := by
      have := integral_kernel_tail α μ 0 T
      simpa [hk] using this
    have e1 : ∫ s in (0:ℝ)..T, k s * ∫ r in (0:ℝ)..s, ρ' r
        = ∫ s in (0:ℝ)..T, (k s * ρ s - k s * ρ 0) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hT.le] at hs
      simp only
      rw [hρ s hs]; ring
    rw [e1, intervalIntegral.integral_sub hkρ hkρ0, intervalIntegral.integral_mul_const, hk0]
    ring
  -- 3. Fubini
  have hswap := integral_triangle_swap hT.le (hkI.1) hρ'
  have htail : ∫ r in (0:ℝ)..T, ρ' r * ∫ s in r..T, k s
      = ∫ r in (0:ℝ)..T, ρ' r * mlPrim α μ (T - r) := by
    apply intervalIntegral.integral_congr
    intro r _
    show ρ' r * ∫ s in r..T, k s = ρ' r * mlPrim α μ (T - r)
    rw [← integral_kernel_tail α μ r T]
  -- 4. 组装
  have hW : ∀ t, 0 ≤ t → μ * mlPrim α μ t = mittagLeffler α 1 (μ * ((t ^ α : ℝ) : ℂ)) - 1 :=
    fun t ht => mul_mlPrim hα ht μ
  have hsub : ∫ r in (0:ℝ)..T, ρ' r * (μ * mlPrim α μ (T - r))
      = -∫ s in (0:ℝ)..T, ρ' (T - s)
          * (1 - mittagLeffler α 1 (-Complex.I * lam * ((s ^ α : ℝ) : ℂ))) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ => ρ' (T - s) * (1 - mittagLeffler α 1 (-Complex.I * lam * ((s ^ α : ℝ) : ℂ))))
      (a := 0) (b := T) T
    simp only [sub_self, sub_zero, sub_sub_cancel] at h
    rw [← h, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hT.le] at hr
    simp only
    rw [hW (T - r) (by linarith [hr.2])]
    ring
  have hlamμ : (lam : ℂ) * (-Complex.I * f) = f * μ := by rw [hμ]; ring
  rw [h1, hduh, hsplit, hswap, htail]
  calc (lam : ℂ) * (-Complex.I * f * (ρ 0 * mlPrim α μ T
        + ∫ r in (0:ℝ)..T, ρ' r * mlPrim α μ (T - r)))
      = f * (ρ 0 * (μ * mlPrim α μ T) + μ * ∫ r in (0:ℝ)..T, ρ' r * mlPrim α μ (T - r)) := by
        rw [show (lam : ℂ) * (-Complex.I * f * (ρ 0 * mlPrim α μ T
          + ∫ r in (0:ℝ)..T, ρ' r * mlPrim α μ (T - r)))
          = ((lam : ℂ) * (-Complex.I * f)) * (ρ 0 * mlPrim α μ T
          + ∫ r in (0:ℝ)..T, ρ' r * mlPrim α μ (T - r)) by ring, hlamμ]
        ring
    _ = f * (ρ 0 * (μ * mlPrim α μ T) + ∫ r in (0:ℝ)..T, ρ' r * (μ * mlPrim α μ (T - r))) := by
        rw [← intervalIntegral.integral_const_mul]
        have e : ∫ r in (0:ℝ)..T, μ * (ρ' r * mlPrim α μ (T - r))
            = ∫ r in (0:ℝ)..T, ρ' r * (μ * mlPrim α μ (T - r)) :=
          intervalIntegral.integral_congr (fun r _ => by ring)
        rw [e]
    _ = _ := by
        rw [hsub, hW T hT.le, hμ]
        ring

end InverseProblemsLean.Fractional
