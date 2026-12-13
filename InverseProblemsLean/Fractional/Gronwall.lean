/-
  分数阶微积分基础设施 · 实值 RL 积分与分数阶 Gronwall 不等式（Henry–Gronwall）

  `rlR α u t = Γ(α)⁻¹ ∫₀ᵗ (t-s)^{α-1} u(s) ds`（实值）。

  **定理**（`frac_gronwall`）：u 可测、在 [0,T] 上有界，b ≥ 0，
      u(t) ≤ a + b I^α u(t)   (0 ≤ t ≤ T)
  ⇒  u(t) ≤ a E_α(b t^α)     (0 ≤ t ≤ T)。

  证明：E(t) = a E_α(b t^α) 满足等式 E = a + b I^α E；w = max(u - E, 0) 满足 w ≤ b I^α w，
  归纳得 w(t) ≤ M (b t^α)ⁿ/Γ(nα+1) → 0。
-/
import InverseProblemsLean.Fractional.Volterra
import InverseProblemsLean.Fractional.MLSpecial

open Real MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Fractional

/-- 实值 RL 积分。 -/
noncomputable def rlR (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * ∫ s in (0:ℝ)..t, (t - s) ^ (α - 1) * f s

/-- 实变量的 `E_α`：`ER α x = Re E_α(x)`（E_α(x) 本身是实数）。 -/
noncomputable def ER (α x : ℝ) : ℝ := (mittagLeffler α 1 (x : ℂ)).re

lemma mittagLeffler_ofReal_eq (α x : ℝ) : mittagLeffler α 1 (x : ℂ) = ((ER α x : ℝ) : ℂ) := by
  unfold ER
  rw [mittagLeffler_ofReal]
  simp

lemma ER_zero {α : ℝ} (hα : 0 < α) : ER α 0 = 1 := by
  unfold ER
  rw [Complex.ofReal_zero, mittagLeffler_succ hα one_pos]
  simp

lemma continuous_ER {α : ℝ} (hα : 0 < α) : Continuous (ER α) :=
  Complex.continuous_re.comp ((continuous_mittagLeffler hα one_pos).comp Complex.continuous_ofReal)

lemma rlIntegral_ofReal (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlIntegral α (fun s => ((f s : ℝ) : ℂ)) t = ((rlR α f t : ℝ) : ℂ) := by
  unfold rlIntegral rlR
  have : (fun s : ℝ => (((t - s) ^ (α - 1) : ℝ) : ℂ) * ((f s : ℝ) : ℂ))
      = fun s => (((t - s) ^ (α - 1) * f s : ℝ) : ℂ) := by funext s; push_cast; ring
  rw [this, intervalIntegral.integral_ofReal]
  push_cast; ring

@[simp] lemma rlR_zero (α : ℝ) (f : ℝ → ℝ) : rlR α f 0 = 0 := by simp [rlR]

lemma intervalIntegrable_kernel_mulR {α t M : ℝ} (hα : 0 < α) (ht : 0 < t) {f : ℝ → ℝ}
    (hfm : Measurable f) (hfb : ∀ s ∈ Icc (0:ℝ) t, |f s| ≤ M) :
    IntervalIntegrable (fun s => (t - s) ^ (α - 1) * f s) volume 0 t := by
  have hK : IntervalIntegrable (fun s => (t - s) ^ (α - 1)) volume 0 t := by
    have := intervalIntegrable_rl_kernel hα (by norm_num : (-1:ℝ) < 0) ht
    exact this.congr (fun s _ => by simp)
  refine (hK.mul_const M).mono_fun' ?_ ?_
  · exact (((measurable_const.sub measurable_id).pow_const _).mul hfm).aestronglyMeasurable
  · rw [uIoc_of_le ht.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)]
    exact mul_le_mul_of_nonneg_left (hfb s ⟨hs.1.le, hs.2⟩)
      (Real.rpow_nonneg (by linarith [hs.2]) _)

lemma rlR_mono {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun s => (t - s) ^ (α - 1) * f s) volume 0 t)
    (hg : IntervalIntegrable (fun s => (t - s) ^ (α - 1) * g s) volume 0 t)
    (hfg : ∀ s ∈ Icc (0:ℝ) t, f s ≤ g s) : rlR α f t ≤ rlR α g t := by
  unfold rlR
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.Gamma_pos_of_pos hα).le)
  apply intervalIntegral.integral_mono_on ht hf hg
  intro s hs
  exact mul_le_mul_of_nonneg_left (hfg s hs) (Real.rpow_nonneg (by linarith [hs.2]) _)

lemma rlR_nonneg {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : ∀ s ∈ Icc (0:ℝ) t, 0 ≤ f s) : 0 ≤ rlR α f t := by
  unfold rlR
  apply mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos hα).le)
  apply intervalIntegral.integral_nonneg ht
  intro s hs
  exact mul_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _) (hf s hs)

lemma rlR_sub {α t : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun s => (t - s) ^ (α - 1) * f s) volume 0 t)
    (hg : IntervalIntegrable (fun s => (t - s) ^ (α - 1) * g s) volume 0 t) :
    rlR α (fun s => f s - g s) t = rlR α f t - rlR α g t := by
  unfold rlR
  rw [← mul_sub, ← intervalIntegral.integral_sub hf hg]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _; simp only; ring

/-- `I^α (s^p) = Γ(p+1)/Γ(p+α+1) t^{p+α}`（实值）。 -/
lemma rlR_rpow {α p t : ℝ} (hα : 0 < α) (hp : -1 < p) (ht : 0 < t) :
    rlR α (fun s => s ^ p) t = Real.Gamma (p + 1) / Real.Gamma (p + α + 1) * t ^ (p + α) := by
  unfold rlR
  rw [integral_rl_rpow hα hp ht]
  have := (Real.Gamma_pos_of_pos hα).ne'
  field_simp

/-- `E(t) = a E_α(b t^α)` 满足 `E = a + b I^α E`（t ≥ 0）。 -/
lemma ER_integral_eq {α a b t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    a * ER α (b * t ^ α) = a + b * rlR α (fun s => a * ER α (b * s ^ α)) t := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    rw [Real.zero_rpow hα.ne', mul_zero, ER_zero hα, rlR_zero]; ring
  have h := mittagLeffler_integral_eq hα hpos (b : ℂ) (a : ℂ)
  have e1 : ∀ s : ℝ, (b : ℂ) * ((s ^ α : ℝ) : ℂ) = ((b * s ^ α : ℝ) : ℂ) := fun s => by push_cast; ring
  simp only [e1, mittagLeffler_ofReal_eq] at h
  have e2 : (fun s : ℝ => (a : ℂ) * ((ER α (b * s ^ α) : ℝ) : ℂ))
      = fun s => ((a * ER α (b * s ^ α) : ℝ) : ℂ) := by funext s; push_cast; ring
  rw [e2, rlIntegral_ofReal] at h
  exact_mod_cast h

/-- **分数阶 Gronwall 不等式**（Henry 型）。 -/
theorem frac_gronwall {α T a b M : ℝ} (hα : 0 < α) (hT : 0 < T) (hb : 0 ≤ b)
    {u : ℝ → ℝ} (hum : Measurable u) (hub : ∀ s ∈ Icc (0:ℝ) T, |u s| ≤ M)
    (h : ∀ t ∈ Icc (0:ℝ) T, u t ≤ a + b * rlR α u t) :
    ∀ t ∈ Icc (0:ℝ) T, u t ≤ a * ER α (b * t ^ α) := by
  set E : ℝ → ℝ := fun s => a * ER α (b * s ^ α) with hE
  have hEc : Continuous E :=
    continuous_const.mul ((continuous_ER hα).comp
      (continuous_const.mul (Real.continuous_rpow_const hα.le)))
  obtain ⟨ME, hME⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    hEc.continuousOn
  set w : ℝ → ℝ := fun s => max (u s - E s) 0 with hw
  have hwm : Measurable w := (hum.sub hEc.measurable).max measurable_const
  set M' : ℝ := M + ME with hM'
  have hw0 : ∀ s, 0 ≤ w s := fun s => le_max_right _ _
  have hwb : ∀ s ∈ Icc (0:ℝ) T, w s ≤ M' := by
    intro s hs
    have h1 := hub s hs
    have h2 := hME s hs
    rw [Real.norm_eq_abs] at h2
    simp only [hw]
    apply max_le
    · linarith [neg_abs_le (E s), le_abs_self (u s), abs_le.mp h1, abs_le.mp h2]
    · linarith [abs_nonneg (u s), abs_nonneg (E s)]
  have hwb' : ∀ s ∈ Icc (0:ℝ) T, |w s| ≤ M' := fun s hs => by
    rw [abs_of_nonneg (hw0 s)]; exact hwb s hs
  have hEb : ∀ s ∈ Icc (0:ℝ) T, |E s| ≤ ME := fun s hs => by
    have := hME s hs; rwa [Real.norm_eq_abs] at this
  -- 1. w ≤ b I^α w
  have hstep : ∀ t ∈ Icc (0:ℝ) T, w t ≤ b * rlR α w t := by
    intro t ht
    have hJw : 0 ≤ b * rlR α w t := mul_nonneg hb (rlR_nonneg hα ht.1 (fun s _ => hw0 s))
    rcases ht.1.eq_or_lt with h0 | htpos
    · subst h0
      have hu0 := h 0 ⟨le_rfl, hT.le⟩
      rw [rlR_zero, mul_zero, add_zero] at hu0
      have hE0 : E 0 = a := by simp only [hE]; rw [Real.zero_rpow hα.ne', mul_zero, ER_zero hα]; ring
      simp only [hw, hE0]
      rw [rlR_zero, mul_zero]
      exact max_le (by linarith) le_rfl
    have hsub : ∀ s ∈ Icc (0:ℝ) t, s ∈ Icc (0:ℝ) T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    have hIu := intervalIntegrable_kernel_mulR hα htpos hum (fun s hs => hub s (hsub s hs))
    have hIE := intervalIntegrable_kernel_mulR hα htpos hEc.measurable
      (fun s hs => hEb s (hsub s hs))
    have hIw := intervalIntegrable_kernel_mulR hα htpos hwm (fun s hs => hwb' s (hsub s hs))
    have hIz := intervalIntegrable_kernel_mulR hα htpos (hum.sub hEc.measurable)
      (M := M + ME) (fun s hs => by
        have := hub s (hsub s hs); have := hEb s (hsub s hs)
        calc |u s - E s| ≤ |u s| + |E s| := abs_sub _ _
          _ ≤ M + ME := by linarith)
    have hz : u t - E t ≤ b * rlR α w t := by
      have h1 := h t ht
      have h2 := ER_integral_eq (a := a) (b := b) hα ht.1
      have h3 : rlR α u t - rlR α E t = rlR α (fun s => u s - E s) t := (rlR_sub hIu hIE).symm
      have h4 : rlR α (fun s => u s - E s) t ≤ rlR α w t :=
        rlR_mono hα ht.1 hIz hIw (fun s _ => le_max_left _ _)
      have h5 : E t = a + b * rlR α E t := h2
      calc u t - E t ≤ (a + b * rlR α u t) - (a + b * rlR α E t) := by linarith
        _ = b * (rlR α u t - rlR α E t) := by ring
        _ = b * rlR α (fun s => u s - E s) t := by rw [h3]
        _ ≤ b * rlR α w t := mul_le_mul_of_nonneg_left h4 hb
    exact max_le hz hJw
  -- 2. 归纳：w(t) ≤ M' bⁿ t^{nα}/Γ(nα+1)
  have hind : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) T,
      w t ≤ M' * (b ^ n * t ^ ((n : ℝ) * α) / Real.Gamma ((n : ℝ) * α + 1)) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp only [pow_zero, Nat.cast_zero, zero_mul, Real.rpow_zero, zero_add, Real.Gamma_one,
        div_one, one_mul, mul_one]
      exact hwb t ht
    | succ n ih =>
      intro t ht
      rcases ht.1.eq_or_lt with h0 | htpos
      · subst h0
        have := hstep 0 ht
        rw [rlR_zero, mul_zero] at this
        have hp : (0:ℝ) < ((n + 1 : ℕ) : ℝ) * α := by positivity
        rw [Real.zero_rpow hp.ne', mul_zero, zero_div, mul_zero]
        exact this
      have hsub : ∀ s ∈ Icc (0:ℝ) t, s ∈ Icc (0:ℝ) T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
      set c : ℝ := M' * (b ^ n / Real.Gamma ((n : ℝ) * α + 1)) with hc
      have hg : (fun s : ℝ => M' * (b ^ n * s ^ ((n : ℝ) * α) / Real.Gamma ((n : ℝ) * α + 1)))
          = fun s => c * s ^ ((n : ℝ) * α) := by funext s; rw [hc]; ring
      have hIw := intervalIntegrable_kernel_mulR hα htpos hwm (fun s hs => hwb' s (hsub s hs))
      have hIp : IntervalIntegrable (fun s => (t - s) ^ (α - 1) * (c * s ^ ((n : ℝ) * α)))
          volume 0 t := by
        have hp : (-1:ℝ) < (n : ℝ) * α := by
          have : 0 ≤ (n : ℝ) * α := by positivity
          linarith
        have := (intervalIntegrable_rl_kernel hα hp htpos).const_mul c
        exact this.congr (fun s _ => by ring)
      have hmono : rlR α w t ≤ rlR α (fun s => c * s ^ ((n : ℝ) * α)) t := by
        apply rlR_mono hα ht.1 hIw hIp
        intro s hs
        have := ih s (hsub s hs)
        exact this.trans (le_of_eq (by rw [hc]; ring))
      have hval : rlR α (fun s => c * s ^ ((n : ℝ) * α)) t
          = c * (Real.Gamma ((n : ℝ) * α + 1) / Real.Gamma ((n : ℝ) * α + α + 1)
              * t ^ ((n : ℝ) * α + α)) := by
        have : rlR α (fun s => c * s ^ ((n : ℝ) * α)) t = c * rlR α (fun s => s ^ ((n : ℝ) * α)) t := by
          unfold rlR
          beta_reduce
          rw [show (fun s => (t - s) ^ (α - 1) * (c * s ^ ((n : ℝ) * α)))
              = fun s => c * ((t - s) ^ (α - 1) * s ^ ((n : ℝ) * α)) from by funext s; ring,
            intervalIntegral.integral_const_mul]
          ring
        have hp : (-1:ℝ) < (n : ℝ) * α := by
          have : 0 ≤ (n : ℝ) * α := by positivity
          linarith
        rw [this, rlR_rpow hα hp htpos]
      have hΓ := (Real.Gamma_pos_of_pos (by positivity : (0:ℝ) < (n : ℝ) * α + 1)).ne'
      calc w t ≤ b * rlR α w t := hstep t ht
        _ ≤ b * rlR α (fun s => c * s ^ ((n : ℝ) * α)) t := mul_le_mul_of_nonneg_left hmono hb
        _ = M' * (b ^ (n + 1) * t ^ (((n + 1 : ℕ) : ℝ) * α)
              / Real.Gamma (((n + 1 : ℕ) : ℝ) * α + 1)) := by
          rw [hval, hc]
          rw [show ((n + 1 : ℕ) : ℝ) * α = (n : ℝ) * α + α by push_cast; ring]
          field_simp
          ring
  -- 3. 取极限
  intro t ht
  have hx0 : 0 ≤ b * t ^ α := mul_nonneg hb (Real.rpow_nonneg ht.1 _)
  set x : ℝ := b * t ^ α with hx
  have hsum : Summable fun n : ℕ => x ^ n / Real.Gamma (α * n + 1) := by
    have h := (mlSeries α 1).summable_norm_mul_pow (r := Real.toNNReal x)
      (by rw [mlSeries_radius hα one_pos]; exact ENNReal.coe_lt_top)
    simp only [mlSeries, FormalMultilinearSeries.ofScalars_norm,
      Real.coe_toNNReal _ hx0, norm_mlCoeff hα one_pos] at h
    refine h.congr (fun n => ?_)
    ring
  have hlim : Tendsto (fun n : ℕ => M' * (x ^ n / Real.Gamma (α * n + 1))) atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.const_mul M'
  have hle : ∀ n : ℕ, w t ≤ M' * (x ^ n / Real.Gamma (α * n + 1)) := by
    intro n
    have := hind n t ht
    have e : b ^ n * t ^ ((n : ℝ) * α) = x ^ n := by
      rw [hx, mul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.1, mul_comm α]
    rw [e, mul_comm (n : ℝ) α] at this
    exact this
  have hw0' : w t ≤ 0 := ge_of_tendsto' hlim hle
  have : u t - E t ≤ 0 := (le_max_left _ _).trans hw0'
  simp only [hE] at this
  linarith

end InverseProblemsLean.Fractional
