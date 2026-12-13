/-
  Mittag-Leffler 松弛函数的 Laplace 变换推广到扇形 {|arg λ| > απ/2}：
      ∫₀^∞ e^{-st} E_α(λ t^α) dt = s^{α-1}/(s^α - λ),   s > 0。
  用 `norm_ML_closed_sector`（：|arg z| ≥ απ/2 上 E_α 有界）代替能量估计，
  并在两个开半平面 H± = {Re z · sin θ₀ < ± Im z · cos θ₀}（θ₀ = απ/2）上分别用恒等定理，
  从左半平面的公式延拓。|arg λ| > απ/2 ⇔ λ ∈ H₊ ∪ H₋。
  这正是 d > 0（|β| < π - απ/2）时 -a_n = -λ_n e^{iβ} 所在的区域。
-/
import InverseProblemsLean.Fractional.MLLaplaceExt
import InverseProblemsLean.Hankel.SectorClosed

open Real MeasureTheory Set Filter Topology Metric

namespace InverseProblemsLean.Fractional

variable {α s : ℝ}

/-- the two half planes `H±` -/
def Hpm (θ0 : ℝ) (σ : ℝ) : Set ℂ := {z : ℂ | z.re * Real.sin θ0 < σ * z.im * Real.cos θ0}

lemma isOpen_Hpm (θ0 σ : ℝ) : IsOpen (Hpm θ0 σ) :=
  isOpen_lt (by fun_prop) (by fun_prop)

lemma convex_Hpm (θ0 σ : ℝ) : Convex ℝ (Hpm θ0 σ) := by
  have : Hpm θ0 σ = {z : ℂ | z.re * Real.sin θ0 - σ * z.im * Real.cos θ0 < 0} := by
    ext z; simp only [Hpm, mem_setOf_eq]; constructor <;> intro h <;> linarith
  rw [this]
  refine convex_halfSpace_lt ⟨fun x y => ?_, fun c x => ?_⟩ 0
  · simp only [Complex.add_re, Complex.add_im]; ring
  · simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, smul_eq_mul]; ring

/-- points of `H±` have `|arg| ≥ θ₀` (for `0 < θ₀ ≤ π/2`, `σ = ±1`). -/
lemma arg_ge_of_Hpm {θ0 σ : ℝ} (hθ0 : 0 < θ0) (hθ1 : θ0 ≤ Real.pi / 2) (hσ : σ = 1 ∨ σ = -1)
    {z : ℂ} (hz : z ∈ Hpm θ0 σ) : θ0 ≤ |Complex.arg z| := by
  by_contra h
  push Not at h
  simp only [Hpm, mem_setOf_eq] at hz
  have hre := Complex.norm_mul_cos_arg z
  have him := Complex.norm_mul_sin_arg z
  set φ := Complex.arg z
  rw [← hre, ← him] at hz
  have habs := abs_lt.1 h
  have hn := norm_nonneg z
  have hpi := Real.pi_pos
  rcases hσ with rfl | rfl
  · have hs : 0 < Real.sin (θ0 - φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub] at hs
    nlinarith
  · have hs : 0 < Real.sin (θ0 + φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_add] at hs
    nlinarith

/-- `|arg z| > θ₀ ⇒ z ∈ H₊ ∪ H₋`. -/
lemma mem_Hpm_of_arg {θ0 : ℝ} (hθ0 : 0 < θ0) (hθ1 : θ0 ≤ Real.pi / 2) {z : ℂ}
    (hz : θ0 < |Complex.arg z|) : z ∈ Hpm θ0 1 ∨ z ∈ Hpm θ0 (-1) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hre := Complex.norm_mul_cos_arg z
  have him := Complex.norm_mul_sin_arg z
  have hpi := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  set φ := Complex.arg z
  simp only [Hpm, mem_setOf_eq]
  rw [← hre, ← him]
  rcases le_or_gt 0 φ with hφ | hφ
  · left
    rw [abs_of_nonneg hφ] at hz
    have hs : 0 < Real.sin (φ - θ0) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub] at hs
    nlinarith [mul_pos hn hs]
  · right
    rw [abs_of_neg hφ] at hz
    have hs : Real.sin (φ + θ0) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    rw [Real.sin_add] at hs
    nlinarith [mul_pos hn (neg_pos.2 hs)]

/-- the bound on `H±`: `‖e^{-st} E_α(λ t^α)‖ ≤ C e^{-st}` for `t > 0`. -/
lemma exists_bound_sector (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ lam ∈ Hpm (α * Real.pi / 2) σ,
      ∀ s t : ℝ, 0 < t → ‖lapF α s lam t‖ ≤ C * Real.exp (-(s * t)) := by
  obtain ⟨C, hC⟩ := InverseProblemsLean.Hankel.norm_ML_closed_sector hα0 hα1
  have hpi := Real.pi_pos
  have hC0 : 0 ≤ C := by
    have := hC (-1) (by rw [Complex.arg_neg_one, abs_of_pos hpi]; nlinarith)
    exact (norm_nonneg _).trans this
  refine ⟨C, hC0, fun σ hσ lam hlam s t ht => ?_⟩
  have harg := arg_ge_of_Hpm (by positivity) (by nlinarith) hσ hlam
  unfold lapF
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  refine mul_le_mul_of_nonneg_right (hC _ ?_) (Real.exp_pos _).le
  rw [Complex.arg_mul_real (Real.rpow_pos_of_pos ht α)]
  exact harg

/-- **Laplace transform on the half planes `H±`.** -/
theorem laplace_mittagLeffler_Hpm (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : ∀ z ∈ Hpm (α * Real.pi / 2) σ,
      lapL α s z = ((s ^ (α - 1) : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) - z) := by
  obtain ⟨C, hC0, hbd⟩ := exists_bound_sector hα0 hα1
  have hpi := Real.pi_pos
  set θ0 := α * Real.pi / 2
  have hθ0 : 0 < θ0 := by positivity
  have hθ1 : θ0 ≤ Real.pi / 2 := by simp only [θ0]; nlinarith
  have hsinθ : 0 < Real.sin θ0 := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  set U := Hpm θ0 σ
  have hU : IsOpen U := isOpen_Hpm θ0 σ
  have hUc : IsPreconnected U := (convex_Hpm θ0 σ).isPreconnected
  have hint : ∀ z ∈ U, ∀ a : ℝ, 0 ≤ a → IntegrableOn (lapF α s z) (Ioi a) := by
    intro z hz a ha
    refine ((integrableOn_exp_Ioi hs a).const_mul C).mono'
      (continuous_lapF hα0 s z).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    exact hbd σ hσ z hz s t (lt_of_le_of_lt ha ht)
  have htail : ∀ z ∈ U, ∀ n : ℝ, 0 ≤ n →
      ‖lapL α s z - ∫ t in (0:ℝ)..n, lapF α s z t‖ ≤ C * (Real.exp (-(s * n)) / s) := by
    intro z hz n hn
    have hdisj : Disjoint (Ioc (0:ℝ) n) (Ioi n) :=
      Set.disjoint_left.mpr fun x hx hx' => absurd hx.2 (not_le.mpr hx')
    have hsplit : lapL α s z = (∫ t in Ioc (0:ℝ) n, lapF α s z t) + ∫ t in Ioi n, lapF α s z t := by
      unfold lapL
      rw [← Ioc_union_Ioi_eq_Ioi hn, setIntegral_union hdisj measurableSet_Ioi
        ((hint z hz 0 le_rfl).mono_set Ioc_subset_Ioi_self) (hint z hz n hn)]
    rw [hsplit, intervalIntegral.integral_of_le hn, add_sub_cancel_left]
    calc ‖∫ t in Ioi n, lapF α s z t‖ ≤ ∫ t in Ioi n, C * Real.exp (-(s * t)) := by
          refine norm_integral_le_of_norm_le ((integrableOn_exp_Ioi hs n).const_mul C) ?_
          refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
          exact hbd σ hσ z hz s t (lt_of_le_of_lt hn ht)
      _ = C * (Real.exp (-(s * n)) / s) := by
          rw [MeasureTheory.integral_const_mul, integral_exp_Ioi_eq hs n]
  have hdiff : DifferentiableOn ℂ (lapL α s) U := by
    have hunif : TendstoUniformlyOn (fun (n : ℕ) z => ∫ t in (0:ℝ)..(n : ℝ), lapF α s z t)
        (lapL α s) atTop U := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have ht : Tendsto (fun n : ℕ => C * (Real.exp (-(s * (n : ℝ))) / s)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => s * (n : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.const_mul_atTop hs
        have h2 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).div_const s).const_mul C
        simpa using h2
      filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn z hz
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (htail z hz n (Nat.cast_nonneg n)) hn
    exact hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n =>
        (differentiable_truncLap hα0 hs.le (Nat.cast_nonneg n)).differentiableOn) hU
  have hden : ∀ z ∈ U, ((s ^ α : ℝ) : ℂ) - z ≠ 0 := by
    intro z hz h
    have hz' : z = ((s ^ α : ℝ) : ℂ) := by linear_combination -h
    simp only [U, Hpm, mem_setOf_eq, hz', Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_mul] at hz
    nlinarith
  set f : ℂ → ℂ := fun z => lapL α s z - ((s ^ (α - 1) : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) - z)
  have hf : DifferentiableOn ℂ f U := by
    refine hdiff.sub ?_
    intro x hx
    have h1 : DifferentiableAt ℂ (fun z : ℂ => ((s ^ α : ℝ) : ℂ) - z) x :=
      (differentiableAt_const _).sub differentiableAt_id
    exact ((h1.inv (hden x hx)).const_mul ((s ^ (α - 1) : ℝ) : ℂ)).differentiableWithinAt.congr
      (fun y _ => div_eq_mul_inv _ _) (div_eq_mul_inv _ _)
  have hfa : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hm1 : (-1 : ℂ) ∈ U := by
    simp only [U, Hpm, mem_setOf_eq, Complex.neg_re, Complex.one_re, Complex.neg_im,
      Complex.one_im, neg_zero, mul_zero, zero_mul]
    linarith
  have hev : f =ᶠ[𝓝 (-1)] 0 := by
    have hopen : IsOpen {z : ℂ | z.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    filter_upwards [hopen.mem_nhds (by simp : (-1 : ℂ) ∈ {z : ℂ | z.re < 0})] with z hz
    simp only [f, Pi.zero_apply, sub_eq_zero]
    exact laplace_mittagLeffler_left hα0 hα1 hs hz
  have hzero := hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hm1 hev
  intro z hz
  have := hzero hz
  simp only [f, Pi.zero_apply, sub_eq_zero] at this
  exact this

/-- **Laplace transform on the sector** `|arg λ| > απ/2`. -/
theorem laplace_mittagLeffler_sector (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) {lam : ℂ}
    (hlam : α * Real.pi / 2 < |Complex.arg lam|) :
    lapL α s lam = ((s ^ (α - 1) : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) - lam) := by
  have hpi := Real.pi_pos
  have hθ0 : 0 < α * Real.pi / 2 := by positivity
  have hθ1 : α * Real.pi / 2 ≤ Real.pi / 2 := by nlinarith
  rcases mem_Hpm_of_arg hθ0 hθ1 hlam with h | h
  · exact laplace_mittagLeffler_Hpm hα0 hα1 hs (Or.inl rfl) lam h
  · exact laplace_mittagLeffler_Hpm hα0 hα1 hs (Or.inr rfl) lam h

/-- shifting a point of the closed sector `|arg λ| ≥ απ/2` to the left lands in `H₊ ∪ H₋`. -/
lemma shift_mem_Hpm {θ0 : ℝ} (hθ0 : 0 < θ0) (hθ1 : θ0 ≤ Real.pi / 2) {z : ℂ} (hz0 : z ≠ 0)
    (hz : θ0 ≤ |Complex.arg z|) {ε : ℝ} (hε : 0 < ε) :
    z - ε ∈ Hpm θ0 1 ∨ z - ε ∈ Hpm θ0 (-1) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hre := Complex.norm_mul_cos_arg z
  have him := Complex.norm_mul_sin_arg z
  have hpi := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  have hsinθ : 0 < Real.sin θ0 := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  set φ := Complex.arg z
  simp only [Hpm, mem_setOf_eq, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero]
  rw [← hre, ← him]
  rcases le_or_gt 0 φ with hφ | hφ
  · left
    rw [abs_of_nonneg hφ] at hz
    have hs : 0 ≤ Real.sin (φ - θ0) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub] at hs
    nlinarith [mul_nonneg hn.le hs]
  · right
    rw [abs_of_neg hφ] at hz
    have hs : Real.sin (φ + θ0) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    rw [Real.sin_add] at hs
    nlinarith [mul_nonneg hn.le (neg_nonneg.2 hs)]

set_option maxHeartbeats 1000000 in
/-- **Laplace transform on the closed sector** `|arg λ| ≥ απ/2` (`λ ≠ 0`), by continuity. -/
theorem laplace_mittagLeffler_closed (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) {lam : ℂ}
    (hlam0 : lam ≠ 0) (hlam : α * Real.pi / 2 ≤ |Complex.arg lam|) :
    lapL α s lam = ((s ^ (α - 1) : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) - lam) := by
  have hpi := Real.pi_pos
  have hθ0 : 0 < α * Real.pi / 2 := by positivity
  have hθ1 : α * Real.pi / 2 ≤ Real.pi / 2 := by nlinarith
  obtain ⟨C, hC0, hbd⟩ := exists_bound_sector hα0 hα1
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set lk : ℕ → ℂ := fun k => lam - (ε k : ℂ)
  have hlk : Tendsto lk atTop (𝓝 lam) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp hεt
    simpa [lk, Function.comp_def] using (tendsto_const_nhds (x := lam)).sub this
  have hmem : ∀ k, lk k ∈ Hpm (α * Real.pi / 2) 1 ∨ lk k ∈ Hpm (α * Real.pi / 2) (-1) :=
    fun k => shift_mem_Hpm hθ0 hθ1 hlam0 hlam (hε k)
  have hbdk : ∀ k t, 0 < t → ‖lapF α s (lk k) t‖ ≤ C * Real.exp (-(s * t)) := by
    intro k t ht
    rcases hmem k with h | h
    · exact hbd 1 (Or.inl rfl) _ h s t ht
    · exact hbd (-1) (Or.inr rfl) _ h s t ht
  have hval : ∀ k, lapL α s (lk k) = ((s ^ (α - 1) : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) - lk k) := by
    intro k
    rcases hmem k with h | h
    · exact laplace_mittagLeffler_Hpm hα0 hα1 hs (Or.inl rfl) _ h
    · exact laplace_mittagLeffler_Hpm hα0 hα1 hs (Or.inr rfl) _ h
  -- left side converges (dominated convergence)
  have hL : Tendsto (fun k => lapL α s (lk k)) atTop (𝓝 (lapL α s lam)) := by
    unfold lapL
    refine tendsto_integral_of_dominated_convergence (fun t => C * Real.exp (-(s * t)))
      (fun k => (continuous_lapF hα0 s _).aestronglyMeasurable)
      ((integrableOn_exp_Ioi hs 0).const_mul C) (fun k => ?_) ?_
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => hbdk k t ht)
    · refine Eventually.of_forall fun t => ?_
      unfold lapF
      refine tendsto_const_nhds.mul ?_
      have hc := (continuous_mittagLeffler hα0 one_pos (α := α)).tendsto (lam * ((t ^ α : ℝ) : ℂ))
      exact hc.comp (hlk.mul tendsto_const_nhds)
  -- right side converges
  have hden : ((s ^ α : ℝ) : ℂ) - lam ≠ 0 := by
    intro h
    have h' : lam = ((s ^ α : ℝ) : ℂ) := by linear_combination -h
    rw [h', Complex.arg_ofReal_of_nonneg (Real.rpow_nonneg hs.le _), abs_zero] at hlam
    linarith
  have hR : Tendsto (fun k => ((s ^ (α - 1) : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) - lk k)) atTop
      (𝓝 (((s ^ (α - 1) : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) - lam))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub hlk) hden
  simp_rw [hval] at hL
  exact tendsto_nhds_unique hL hR

/-- the bound on the closed sector: `‖e^{-st} E_α(λ t^α)‖ ≤ C e^{-st}` for `t > 0`. -/
lemma exists_bound_closed (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℂ, α * Real.pi / 2 ≤ |Complex.arg lam| →
      ∀ s t : ℝ, 0 < t → ‖lapF α s lam t‖ ≤ C * Real.exp (-(s * t)) := by
  obtain ⟨C, hC⟩ := InverseProblemsLean.Hankel.norm_ML_closed_sector hα0 hα1
  have hpi := Real.pi_pos
  have hC0 : 0 ≤ C := by
    have := hC (-1) (by rw [Complex.arg_neg_one, abs_of_pos hpi]; nlinarith)
    exact (norm_nonneg _).trans this
  refine ⟨C, hC0, fun lam hlam s t ht => ?_⟩
  unfold lapF
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  refine mul_le_mul_of_nonneg_right (hC _ ?_) (Real.exp_pos _).le
  rw [Complex.arg_mul_real (Real.rpow_pos_of_pos ht α)]
  exact hlam

end InverseProblemsLean.Fractional
