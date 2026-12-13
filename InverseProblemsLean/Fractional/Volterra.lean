/-
  分数阶微积分基础设施 · 分数阶 Volterra 方程的唯一性

  分数阶方程 ∂^α u = μ u + q，u(0) = a 的积分形式是
      u = a·1 + μ I^α u + I^α q。
  两个有界可测解之差 v 满足齐次方程 v = μ I^α v。本文件证明：
    * `norm_rlIntegral_le`：‖v‖ ≤ M ⇒ ‖I^β v(t)‖ ≤ M t^β/Γ(β+1)；
    * `volterra_iterate`：v = μ I^α v ⇒ v = μⁿ I^{nα} v（用半群性）；
    * `volterra_unique`：有界可测的 v 若满足 v = μ I^α v（于 [0,∞)），则 v ≡ 0 于 (0,∞)。
  证明不需要奇异核 Gronwall 不等式：|v(t)| ≤ |μ|ⁿ M t^{nα}/Γ(nα+1) → 0。
  这给出 Caputo 型分数阶方程解的唯一性（积分形式）。
-/
import InverseProblemsLean.Fractional.RLSemigroup

open Real MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Fractional

/-- `‖v‖ ≤ M` ⇒ `‖I^β v(t)‖ ≤ M t^β / Γ(β+1)`。 -/
theorem norm_rlIntegral_le {β t M : ℝ} (hβ : 0 < β) (ht : 0 < t) {v : ℝ → ℂ}
    (hvb : ∀ s, ‖v s‖ ≤ M) :
    ‖rlIntegral β v t‖ ≤ M * t ^ β / Real.Gamma (β + 1) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hvb 0)
  have hG := Real.Gamma_pos_of_pos hβ
  unfold rlIntegral
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hG)]
  have hint : ‖∫ s in (0:ℝ)..t, (((t - s) ^ (β - 1) : ℝ) : ℂ) * v s‖
      ≤ ∫ s in (0:ℝ)..t, (t - s) ^ (β - 1) * M := by
    apply intervalIntegral.norm_integral_le_of_norm_le ht.le
    · refine Filter.Eventually.of_forall fun s hs => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)]
      exact mul_le_mul_of_nonneg_left (hvb s) (Real.rpow_nonneg (by linarith [hs.2]) _)
    · have := (intervalIntegrable_rl_kernel hβ (by norm_num : (-1:ℝ) < 0) ht).mul_const M
      refine this.congr (fun s _ => ?_)
      simp
  have hval : ∫ s in (0:ℝ)..t, (t - s) ^ (β - 1) * M = M * (t ^ β / β) := by
    rw [intervalIntegral.integral_mul_const, integral_rl_one hβ ht]; ring
  rw [hval] at hint
  rw [Real.Gamma_add_one hβ.ne']
  calc (Real.Gamma β)⁻¹ * ‖∫ s in (0:ℝ)..t, (((t - s) ^ (β - 1) : ℝ) : ℂ) * v s‖
      ≤ (Real.Gamma β)⁻¹ * (M * (t ^ β / β)) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hG.le)
    _ = M * t ^ β / (β * Real.Gamma β) := by field_simp

/-- 积分只依赖 `[0,t]` 上的值。 -/
lemma rlIntegral_congr {β t : ℝ} (ht : 0 ≤ t) {f g : ℝ → ℂ} (h : ∀ s, 0 ≤ s → f s = g s) :
    rlIntegral β f t = rlIntegral β g t := by
  unfold rlIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  simp only [h s hs.1]

/-- **迭代**：若 `v(s) = μ I^α v(s)`（s ≥ 0），则对 n ≥ 1，`v(t) = μⁿ I^{nα} v(t)`（t ≥ 0）。 -/
theorem volterra_iterate {α M : ℝ} (hα : 0 < α) {μ : ℂ} {v : ℝ → ℂ}
    (hvm : Measurable v) (hvb : ∀ s, ‖v s‖ ≤ M)
    (heq : ∀ s, 0 ≤ s → v s = μ * rlIntegral α v s) :
    ∀ n : ℕ, ∀ t, 0 ≤ t → v t = μ ^ (n + 1) * rlIntegral (((n + 1 : ℕ) : ℝ) * α) v t := by
  intro n
  induction n with
  | zero =>
    intro t ht
    simpa using heq t ht
  | succ n ih =>
    intro t ht
    rcases eq_or_lt_of_le ht with h0 | htpos
    · -- t = 0：两边都是 0（积分区间退化）
      subst h0
      rw [heq 0 le_rfl]
      simp [rlIntegral]
    · rw [heq t ht, rlIntegral_congr ht (fun s hs => ih s hs), rlIntegral_const_mul,
        rlIntegral_rlIntegral hα (by positivity) htpos hvm hvb]
      rw [show α + ((n + 1 : ℕ) : ℝ) * α = ((n + 1 + 1 : ℕ) : ℝ) * α by push_cast; ring]
      ring

/-- **唯一性**：有界可测的 `v` 若满足 `v = μ I^α v`（于 `[0,∞)`），则 `v(t) = 0`（t > 0）。 -/
theorem volterra_unique {α M t : ℝ} (hα : 0 < α) (ht : 0 < t) {μ : ℂ} {v : ℝ → ℂ}
    (hvm : Measurable v) (hvb : ∀ s, ‖v s‖ ≤ M)
    (heq : ∀ s, 0 ≤ s → v s = μ * rlIntegral α v s) :
    v t = 0 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hvb 0)
  -- 上界序列 aₙ = M (|μ| t^α)^{n+1}/Γ((n+1)α+1) → 0
  set x : ℝ := ‖μ‖ * t ^ α with hx
  have hx0 : 0 ≤ x := by positivity
  have hbound : ∀ n : ℕ, ‖v t‖ ≤ M * (x ^ (n + 1) / Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1)) := by
    intro n
    rw [volterra_iterate hα hvm hvb heq n t ht.le, norm_mul, norm_pow]
    have hpos : 0 < ((n + 1 : ℕ) : ℝ) * α := by positivity
    have h := norm_rlIntegral_le hpos ht hvb
    have htp : t ^ (((n + 1 : ℕ) : ℝ) * α) = (t ^ α) ^ (n + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, mul_comm]
    rw [htp] at h
    calc ‖μ‖ ^ (n + 1) * ‖rlIntegral (((n + 1 : ℕ) : ℝ) * α) v t‖
        ≤ ‖μ‖ ^ (n + 1) * (M * (t ^ α) ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) * α + 1)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = M * (x ^ (n + 1) / Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1)) := by
          rw [hx, mul_pow, mul_comm (((n + 1 : ℕ) : ℝ)) α]; ring
  -- 级数 Σ xⁿ/Γ(αn+1) 收敛 ⇒ 通项 → 0
  have hsum : Summable fun n : ℕ => x ^ n / Real.Gamma (α * n + 1) := by
    have h := (mlSeries α 1).summable_norm_mul_pow (r := Real.toNNReal x)
      (by rw [mlSeries_radius hα one_pos]; exact ENNReal.coe_lt_top)
    simp only [mlSeries, FormalMultilinearSeries.ofScalars_norm,
      Real.coe_toNNReal _ hx0, norm_mlCoeff hα one_pos] at h
    refine h.congr (fun n => ?_)
    ring
  have hlim : Tendsto (fun n : ℕ => M * (x ^ (n + 1) / Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1)))
      atTop (𝓝 0) := by
    have h1 := hsum.tendsto_atTop_zero
    have h2 := h1.comp (tendsto_add_atTop_nat 1)
    simpa using h2.const_mul M
  have hle : ‖v t‖ ≤ 0 := ge_of_tendsto' hlim (fun n => hbound n)
  exact norm_le_zero_iff.mp hle

/-- **齐次解满足积分方程**：`u(t) = a E_α(μ t^α)` 满足 `u = a + μ I^α u`（t > 0）。
与 `volterra_unique` 合起来：它是该积分方程唯一的有界可测解。 -/
theorem mittagLeffler_integral_eq {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (μ a : ℂ) :
    a * mittagLeffler α 1 (μ * ((t ^ α : ℝ) : ℂ))
      = a + μ * rlIntegral α (fun s => a * mittagLeffler α 1 (μ * ((s ^ α : ℝ) : ℂ))) t := by
  rw [rlIntegral_const_mul]
  have h := rlIntegral_mittagLeffler hα one_pos hα ht μ
  have e : (fun s : ℝ => ((s ^ ((1:ℝ) - 1) : ℝ) : ℂ) * mittagLeffler α 1 (μ * ((s ^ α : ℝ) : ℂ)))
      = fun s => mittagLeffler α 1 (μ * ((s ^ α : ℝ) : ℂ)) := by
    funext s; simp
  rw [e, show (1:ℝ) + α - 1 = α by ring, show (1:ℝ) + α = α + 1 by ring] at h
  rw [h, mittagLeffler_succ hα one_pos]
  simp only [Real.Gamma_one, inv_one, Complex.ofReal_one]
  ring

end InverseProblemsLean.Fractional
