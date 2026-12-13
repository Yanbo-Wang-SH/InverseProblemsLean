/-
  分数阶微积分基础设施 · 模态解与终端时刻的模态关系

  特征展开后，第 n 个 Fourier 系数 y_n 满足标量分数阶方程（积分形式）
      y = μ I^α y + I^α q,   μ = -iλ_n,   q ≡ -i f_n   （ρ ≡ 1）。
  本文件：
    * `volterra_unique_local`：只要求在 [0,T] 上有界、在 [0,T] 上满足方程的唯一性
      （实际的模态解在 [0,T] 外可以增长，所以需要局部版本）；
    * `duhamel_one`：ρ ≡ 1 时 Duhamel 项的显式公式 w(t) = t^α E_{α,α+1}(μ t^α)，
      以及 μ w(t) = E_α(μ t^α) - 1；
    * `modal_solution`：[0,T] 上有界可测的解在 T 处的值；
    * `modal_final_time`：终端时刻的模态关系（ρ ≡ 1）
          λ_n y_n(T) = -(1 - E_α(-iλ_n T^α)) f_n。
      这正是 FinalTimeSource.lean 中作为假设 `hmodal` 使用的关系。
-/
import InverseProblemsLean.Fractional.Duhamel

open Real MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Fractional

/-! ## 局部工具 -/

lemma rlIntegral_congr_on {β t : ℝ} (ht : 0 ≤ t) {f g : ℝ → ℂ}
    (h : ∀ s ∈ Icc (0:ℝ) t, f s = g s) : rlIntegral β f t = rlIntegral β g t := by
  unfold rlIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  simp only [h s hs]

@[simp] lemma rlIntegral_zero_time (β : ℝ) (f : ℝ → ℂ) : rlIntegral β f 0 = 0 := by
  simp [rlIntegral]

theorem rlIntegral_sub (α : ℝ) (f g : ℝ → ℂ) (t : ℝ)
    (hf : IntervalIntegrable (fun s => (((t - s) ^ (α - 1) : ℝ) : ℂ) * f s) volume 0 t)
    (hg : IntervalIntegrable (fun s => (((t - s) ^ (α - 1) : ℝ) : ℂ) * g s) volume 0 t) :
    rlIntegral α (fun s => f s - g s) t = rlIntegral α f t - rlIntegral α g t := by
  unfold rlIntegral
  rw [show (fun s => (((t - s) ^ (α - 1) : ℝ) : ℂ) * (f s - g s))
      = (fun s => (((t - s) ^ (α - 1) : ℝ) : ℂ) * f s - (((t - s) ^ (α - 1) : ℝ) : ℂ) * g s) by
        funext s; ring,
    intervalIntegral.integral_sub hf hg]
  ring

/-- 核 × 在 [0,t] 上有界的可测函数 可积。 -/
lemma intervalIntegrable_kernel_mul {β t M : ℝ} (hβ : 0 < β) (ht : 0 < t) {v : ℝ → ℂ}
    (hv : Measurable v) (hvb : ∀ s ∈ Icc (0:ℝ) t, ‖v s‖ ≤ M) :
    IntervalIntegrable (fun s => (((t - s) ^ (β - 1) : ℝ) : ℂ) * v s) volume 0 t := by
  have hk := intervalIntegrable_sub_rpow (t := t) (by linarith : -1 < β - 1)
  refine ⟨?_, by rw [Ioc_eq_empty (by linarith)]; exact integrableOn_empty⟩
  refine ((hk.1).mul_const M).mono'
    ((Complex.measurable_ofReal.comp (by fun_prop)).mul hv).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith [hs.2] : 0 ≤ t - s) _)]
  exact mul_le_mul_of_nonneg_left (hvb s ⟨hs.1.le, hs.2⟩)
    (Real.rpow_nonneg (by linarith [hs.2]) _)

/-! ## 局部唯一性 -/

theorem volterra_iterate_on {α M T : ℝ} (hα : 0 < α) {μ : ℂ} {v : ℝ → ℂ}
    (hvm : Measurable v) (hvb : ∀ s, ‖v s‖ ≤ M)
    (heq : ∀ s ∈ Icc (0:ℝ) T, v s = μ * rlIntegral α v s) :
    ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) T,
      v t = μ ^ (n + 1) * rlIntegral (((n + 1 : ℕ) : ℝ) * α) v t := by
  intro n
  induction n with
  | zero =>
    intro t ht
    simpa using heq t ht
  | succ n ih =>
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | htpos
    · subst h0
      rw [heq 0 ht]
      simp
    · rw [heq t ht, rlIntegral_congr_on ht.1 (fun s hs => ih s ⟨hs.1, hs.2.trans ht.2⟩),
        rlIntegral_const_mul, rlIntegral_rlIntegral hα (by positivity) htpos hvm hvb]
      rw [show α + ((n + 1 : ℕ) : ℝ) * α = ((n + 1 + 1 : ℕ) : ℝ) * α by push_cast; ring]
      ring

theorem volterra_unique_on {α M T t : ℝ} (hα : 0 < α) (ht : t ∈ Ioc (0:ℝ) T) {μ : ℂ}
    {v : ℝ → ℂ} (hvm : Measurable v) (hvb : ∀ s, ‖v s‖ ≤ M)
    (heq : ∀ s ∈ Icc (0:ℝ) T, v s = μ * rlIntegral α v s) :
    v t = 0 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hvb 0)
  have htpos := ht.1
  set x : ℝ := ‖μ‖ * t ^ α with hx
  have hx0 : 0 ≤ x := by positivity
  have hbound : ∀ n : ℕ, ‖v t‖ ≤ M * (x ^ (n + 1) / Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1)) := by
    intro n
    rw [volterra_iterate_on hα hvm hvb heq n t ⟨htpos.le, ht.2⟩, norm_mul, norm_pow]
    have hpos : 0 < ((n + 1 : ℕ) : ℝ) * α := by positivity
    have h := norm_rlIntegral_le hpos htpos hvb
    have htp : t ^ (((n + 1 : ℕ) : ℝ) * α) = (t ^ α) ^ (n + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le, mul_comm]
    rw [htp] at h
    calc ‖μ‖ ^ (n + 1) * ‖rlIntegral (((n + 1 : ℕ) : ℝ) * α) v t‖
        ≤ ‖μ‖ ^ (n + 1) * (M * (t ^ α) ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) * α + 1)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = M * (x ^ (n + 1) / Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1)) := by
          rw [hx, mul_pow, mul_comm (((n + 1 : ℕ) : ℝ)) α]; ring
  have hsum : Summable fun n : ℕ => x ^ n / Real.Gamma (α * n + 1) := by
    refine (summable_ml_real hα one_pos hx0).congr (fun n => ?_)
    ring
  have hlim : Tendsto (fun n : ℕ => M * (x ^ (n + 1) / Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1)))
      atTop (𝓝 0) := by
    have h2 := hsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
    simpa using h2.const_mul M
  exact norm_le_zero_iff.mp (ge_of_tendsto' hlim (fun n => hbound n))

/-- **局部唯一性**：v 可测、在 `[0,T]` 上有界并满足 `v = μ I^α v`，则 v 在 `(0,T]` 上为 0。 -/
theorem volterra_unique_local {α M T : ℝ} (hα : 0 < α) {μ : ℂ} {v : ℝ → ℂ}
    (hvm : Measurable v) (hvb : ∀ s ∈ Icc (0:ℝ) T, ‖v s‖ ≤ M)
    (heq : ∀ s ∈ Icc (0:ℝ) T, v s = μ * rlIntegral α v s) :
    ∀ t ∈ Ioc (0:ℝ) T, v t = 0 := by
  intro t ht
  have hT : 0 ≤ T := ht.1.le.trans ht.2
  have hM : 0 ≤ M := (norm_nonneg _).trans (hvb 0 ⟨le_rfl, hT⟩)
  set w : ℝ → ℂ := (Icc (0:ℝ) T).indicator v with hw
  have hwm : Measurable w := hvm.indicator measurableSet_Icc
  have hwb : ∀ s, ‖w s‖ ≤ M := by
    intro s
    by_cases hs : s ∈ Icc (0:ℝ) T
    · rw [hw, indicator_of_mem hs]; exact hvb s hs
    · rw [hw, indicator_of_notMem hs, norm_zero]; exact hM
  have hweq : ∀ s ∈ Icc (0:ℝ) T, w s = μ * rlIntegral α w s := by
    intro s hs
    rw [hw, indicator_of_mem hs, heq s hs]
    congr 1
    exact rlIntegral_congr_on hs.1
      (fun r hr => (indicator_of_mem (show r ∈ Icc (0:ℝ) T from ⟨hr.1, hr.2.trans hs.2⟩) v).symm)
  have h := volterra_unique_on hα ht hwm hwb hweq
  have hwt : w t = v t := by
    rw [hw]; exact indicator_of_mem (show t ∈ Icc (0:ℝ) T from ⟨ht.1.le, ht.2⟩) v
  rw [← hwt]; exact h

/-! ## ρ ≡ 1 的显式公式 -/

theorem duhamel_const_mul (α : ℝ) (μ c : ℂ) (q : ℝ → ℂ) (t : ℝ) :
    duhamel α μ (fun s => c * q s) t = c * duhamel α μ q t := by
  unfold duhamel
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext s; ring

/-- `w(t) = ∫_0^t (t-s)^{α-1} E_{α,α}(μ(t-s)^α) ds = t^α E_{α,α+1}(μ t^α)`（t ≥ 0）。 -/
theorem duhamel_one {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (μ : ℂ) :
    duhamel α μ (fun _ => 1) t
      = ((t ^ α : ℝ) : ℂ) * mittagLeffler α (α + 1) (μ * ((t ^ α : ℝ) : ℂ)) := by
  rcases eq_or_lt_of_le ht with h0 | htpos
  · subst h0
    simp [duhamel, Real.zero_rpow hα.ne']
  rw [duhamel_eq_tsum hα htpos μ measurable_const (M := 1) (fun _ => by simp),
    mittagLeffler_eq_tsum, ← tsum_mul_left]
  congr 1; funext n
  have h1 := rlIntegral_one (by positivity : (0:ℝ) < ((n + 1 : ℕ) : ℝ) * α) htpos
  rw [h1]
  have htp : t ^ (((n + 1 : ℕ) : ℝ) * α) = t ^ α * (t ^ α) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le, ← Real.rpow_add htpos]; push_cast; ring_nf
  have hΓ : Real.Gamma (((n + 1 : ℕ) : ℝ) * α + 1) = Real.Gamma (α * n + (α + 1)) := by
    congr 1; push_cast; ring
  rw [htp, hΓ]
  unfold mlCoeff
  push_cast
  ring

/-- `μ w(t) = E_α(μ t^α) - 1`（t ≥ 0）。 -/
theorem mul_duhamel_one {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (μ : ℂ) :
    μ * duhamel α μ (fun _ => 1) t = mittagLeffler α 1 (μ * ((t ^ α : ℝ) : ℂ)) - 1 := by
  rw [duhamel_one hα ht, mittagLeffler_succ hα one_pos (μ * ((t ^ α : ℝ) : ℂ))]
  simp only [Real.Gamma_one, inv_one, Complex.ofReal_one]
  ring

/-! ## 模态解 -/

/-- **模态解**：y 可测、在 `[0,T]` 上有界，并在 `[0,T]` 上满足 `y = μ I^α y + I^α c`，
则 `y(T) = c · T^α E_{α,α+1}(μ T^α)`。 -/
theorem modal_solution {α M T : ℝ} (hα : 0 < α) (hT : 0 < T) (μ c : ℂ) {y : ℝ → ℂ}
    (hym : Measurable y) (hyb : ∀ s ∈ Icc (0:ℝ) T, ‖y s‖ ≤ M)
    (heq : ∀ s ∈ Icc (0:ℝ) T, y s = μ * rlIntegral α y s + rlIntegral α (fun _ => c) s) :
    y T = c * (((T ^ α : ℝ) : ℂ) * mittagLeffler α (α + 1) (μ * ((T ^ α : ℝ) : ℂ))) := by
  -- 显式解 w
  set w : ℝ → ℂ := fun s => c * (((s ^ α : ℝ) : ℂ) * mittagLeffler α (α + 1) (μ * ((s ^ α : ℝ) : ℂ)))
    with hw
  have hwc : Continuous w := by
    have hp : Continuous fun s : ℝ => ((s ^ α : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_rpow_const hα.le)
    exact continuous_const.mul (hp.mul ((continuous_mittagLeffler hα (by linarith)).comp
      (continuous_const.mul hp)))
  obtain ⟨Cw, hCw⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    hwc.continuousOn
  have hwd : ∀ s, 0 ≤ s → w s = c * duhamel α μ (fun _ => 1) s := by
    intro s hs; simp only [hw]; rw [duhamel_one hα hs]
  -- w 满足同一方程
  have hweq : ∀ s ∈ Icc (0:ℝ) T, w s = μ * rlIntegral α w s + rlIntegral α (fun _ => c) s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | hspos
    · subst h0; simp [hw, Real.zero_rpow hα.ne']
    · have h := duhamel_integral_eq hα hspos μ (q := fun _ => (1:ℂ)) measurable_const
        (M := 1) (fun _ => by simp)
      have hc1 : rlIntegral α (fun _ => c) s = c * rlIntegral α (fun _ => (1:ℂ)) s := by
        rw [← rlIntegral_const_mul]; simp
      rw [hwd s hs.1, rlIntegral_congr_on hs.1 (fun r hr => hwd r hr.1), rlIntegral_const_mul,
        hc1, h]
      ring
  -- 差 d = y - w
  set d : ℝ → ℂ := fun s => y s - w s with hd
  have hdm : Measurable d := hym.sub hwc.measurable
  have hdb : ∀ s ∈ Icc (0:ℝ) T, ‖d s‖ ≤ M + Cw := fun s hs =>
    (norm_sub_le _ _).trans (add_le_add (hyb s hs) (hCw s hs))
  have hdeq : ∀ s ∈ Icc (0:ℝ) T, d s = μ * rlIntegral α d s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | hspos
    · subst h0
      simp only [hd, rlIntegral_zero_time, mul_zero]
      rw [heq 0 hs, hweq 0 hs]; simp
    · have hyi := intervalIntegrable_kernel_mul hα hspos hym
        (fun r hr => hyb r ⟨hr.1, hr.2.trans hs.2⟩)
      have hwi := intervalIntegrable_kernel_mul hα hspos hwc.measurable
        (fun r hr => hCw r ⟨hr.1, hr.2.trans hs.2⟩)
      simp only [hd]
      rw [rlIntegral_sub α y w s hyi hwi, heq s hs, hweq s hs]
      ring
  have h := volterra_unique_local hα hdm hdb hdeq T ⟨hT, le_rfl⟩
  simp only [hd, sub_eq_zero] at h
  rw [h]

/-- **终端时刻的模态关系（ρ ≡ 1）.**
若第 n 个系数 y 满足 `i ∂^α y - λ y = f`（积分形式：`y = (-iλ) I^α y + I^α(-i f)`），
在 `[0,T]` 上有界可测，则 `λ y(T) = -(1 - E_α(-iλ T^α)) f`。
（对任意实数 λ 都成立，不需要 λ > 0。） -/
theorem modal_final_time {α M T lam : ℝ} (hα : 0 < α) (hT : 0 < T) (f : ℂ)
    {y : ℝ → ℂ} (hym : Measurable y) (hyb : ∀ s ∈ Icc (0:ℝ) T, ‖y s‖ ≤ M)
    (heq : ∀ s ∈ Icc (0:ℝ) T,
      y s = (-Complex.I * lam) * rlIntegral α y s + rlIntegral α (fun _ => -Complex.I * f) s) :
    (lam : ℂ) * y T
      = -(1 - mittagLeffler α 1 (-Complex.I * lam * ((T ^ α : ℝ) : ℂ))) * f := by
  have h := modal_solution hα hT (-Complex.I * lam) (-Complex.I * f) hym hyb heq
  have hw := mul_duhamel_one hα hT.le (-Complex.I * lam)
  rw [duhamel_one hα hT.le] at hw
  rw [h]
  calc (lam : ℂ) * (-Complex.I * f * (((T ^ α : ℝ) : ℂ)
        * mittagLeffler α (α + 1) (-Complex.I * lam * ((T ^ α : ℝ) : ℂ))))
      = f * ((-Complex.I * lam) * (((T ^ α : ℝ) : ℂ)
        * mittagLeffler α (α + 1) (-Complex.I * lam * ((T ^ α : ℝ) : ℂ)))) := by ring
    _ = f * (mittagLeffler α 1 (-Complex.I * lam * ((T ^ α : ℝ) : ℂ)) - 1) := by rw [hw]
    _ = _ := by ring

end InverseProblemsLean.Fractional
