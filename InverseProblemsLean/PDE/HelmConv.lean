import InverseProblemsLean.PDE.HelmRep
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The volume potential `Φ_k * h`

For compactly supported `h ∈ C^1`, `V(x) = ∫ Φ_k(y − x) h(y) dy` is `C¹` with
`∂_v V = Φ_k * ∂_v h` (`hasFDerivAt_conv`).
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Complex

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma norm_Phi (k : ℝ) (w : E) : ‖Phi k w‖ = (4 * Real.pi * ‖w‖)⁻¹ := by
  rw [Phi, Complex.norm_add_mul_I]
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (by positivity))]

lemma Phi_neg (k : ℝ) (w : E) : Phi k (-w) = Phi k w := by simp [Phi]

lemma measurable_Phi [MeasurableSpace E] [BorelSpace E] (k : ℝ) : Measurable (Phi (E := E) k) := by
  unfold Phi
  have hn : Measurable fun y : E => ‖y‖ := continuous_norm.measurable
  refine Measurable.add ?_ (Measurable.mul ?_ measurable_const)
  · exact Complex.measurable_ofReal.comp ((measurable_const.mul hn).inv.mul
      (Real.continuous_cos.measurable.comp (measurable_const.mul hn)))
  · exact Complex.measurable_ofReal.comp ((measurable_const.mul hn).inv.mul
      (Real.continuous_sin.measurable.comp (measurable_const.mul hn)))

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- the volume potential -/
noncomputable def conv (k : ℝ) (h : E → ℂ) (x : E) : ℂ := ∫ y, Phi k (y - x) * h y

lemma conv_eq (k : ℝ) (h : E → ℂ) (x : E) : conv k h x = ∫ w, Phi k w * h (x + w) := by
  have h1 : (fun w => Phi k w * h (x + w)) = fun w => (fun y => Phi k (y - x) * h y) (x + w) := by
    funext w; simp only [add_sub_cancel_left]
  rw [h1, integral_add_left_eq_self (μ := (volume : Measure E)) (fun y => Phi k (y - x) * h y) x]
  rfl


/-- a dominating function for the kernel -/
lemma integrable_Phi_dom (hd : finrank ℝ E = 3) (M R : ℝ) :
    Integrable (fun w : E => M * ((4 * Real.pi)⁻¹ * (ball (0 : E) R).indicator (fun w => ‖w‖⁻¹) w)) := by
  have h := (integrableOn_inv_norm_sub_ball (volume : Measure E) hd 0 R).integrable_indicator
    measurableSet_ball
  simp only [sub_zero] at h
  exact (h.const_mul _).const_mul M

lemma norm_Phi_mul_le {k M R : ℝ} {g : E → ℂ} (hg : ∀ w, ‖g w‖ ≤ M)
    (hgs : ∀ w, ‖w‖ ≥ R → g w = 0) (w : E) :
    ‖Phi k w * g w‖ ≤ M * ((4 * Real.pi)⁻¹ * (ball (0 : E) R).indicator (fun w => ‖w‖⁻¹) w) := by
  rw [norm_mul, norm_Phi, mul_inv]
  by_cases hw : w ∈ ball (0 : E) R
  · rw [indicator_of_mem hw]
    calc (4 * Real.pi)⁻¹ * ‖w‖⁻¹ * ‖g w‖ ≤ (4 * Real.pi)⁻¹ * ‖w‖⁻¹ * M :=
          mul_le_mul_of_nonneg_left (hg w) (by positivity)
      _ = _ := by ring
  · have : g w = 0 := hgs w (by rw [mem_ball_zero_iff, not_lt] at hw; exact hw)
    rw [this, norm_zero, mul_zero, indicator_of_notMem hw, mul_zero, mul_zero]

/-- **differentiation of the volume potential** -/
theorem hasFDerivAt_conv (hd : finrank ℝ E = 3) (k : ℝ) {h : E → ℂ} (hh : ContDiff ℝ 1 h)
    (hhs : HasCompactSupport h) (x0 : E) :
    HasFDerivAt (conv k h) (∫ w, Phi k w • fderiv ℝ h (x0 + w)) x0 := by
  obtain ⟨ρ, hρ⟩ := hhs.isCompact.isBounded.subset_ball (0 : E)
  obtain ⟨M0, hM0⟩ := hh.continuous.bounded_above_of_compact_support hhs
  obtain ⟨M1, hM1⟩ := (hh.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hhs.fderiv (𝕜 := ℝ))
  set R := ρ + ‖x0‖ + 1
  have hout : ∀ x ∈ ball x0 1, ∀ w : E, ‖w‖ ≥ R → x + w ∉ tsupport h := by
    intro x hx w hw hmem
    have h1 := hρ hmem
    rw [mem_ball_zero_iff] at h1
    rw [mem_ball, dist_eq_norm] at hx
    have : ‖w‖ ≤ ‖x + w‖ + ‖x - x0‖ + ‖x0‖ := by
      calc ‖w‖ = ‖(x + w) - (x - x0) - x0‖ := by congr 1; abel
        _ ≤ ‖(x + w) - (x - x0)‖ + ‖x0‖ := norm_sub_le _ _
        _ ≤ ‖x + w‖ + ‖x - x0‖ + ‖x0‖ := by linarith [norm_sub_le (x + w) (x - x0)]
    linarith
  have hconv : conv k h = fun x => ∫ w, Phi k w * h (x + w) := funext (conv_eq k h)
  rw [hconv]
  have hdiff := hh.differentiable (by norm_num)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun x w => Phi k w • fderiv ℝ h (x + w))
    (bound := fun w => M1 * ((4 * Real.pi)⁻¹ * (ball (0 : E) R).indicator (fun w => ‖w‖⁻¹) w))
    (ball_mem_nhds x0 one_pos) ?_ ?_ ?_ ?_ (integrable_Phi_dom hd M1 R) ?_
  · exact Eventually.of_forall fun x => ((measurable_Phi k).mul
      (hh.continuous.comp (continuous_const.add continuous_id)).measurable).aestronglyMeasurable
  · refine Integrable.mono' (integrable_Phi_dom hd M0 R) ((measurable_Phi k).mul
      (hh.continuous.comp (continuous_const.add continuous_id)).measurable).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    refine norm_Phi_mul_le (g := fun w => h (x0 + w)) (fun w => hM0 _) (fun w hw => ?_) w
    exact image_eq_zero_of_notMem_tsupport (hout x0 (mem_ball_self one_pos) w hw)
  · exact ((measurable_Phi k).smul ((hh.continuous_fderiv (by norm_num)).comp
      (continuous_const.add continuous_id)).measurable).aestronglyMeasurable
  · refine Eventually.of_forall fun w x hx => ?_
    rw [norm_smul, norm_Phi, mul_inv]
    by_cases hw : w ∈ ball (0 : E) R
    · rw [indicator_of_mem hw]
      calc (4 * Real.pi)⁻¹ * ‖w‖⁻¹ * ‖fderiv ℝ h (x + w)‖ ≤ (4 * Real.pi)⁻¹ * ‖w‖⁻¹ * M1 :=
            mul_le_mul_of_nonneg_left (hM1 _) (by positivity)
        _ = _ := by ring
    · have hn : x + w ∉ tsupport h :=
        hout x hx w (by rw [mem_ball_zero_iff, not_lt] at hw; exact hw)
      have : fderiv ℝ h (x + w) = 0 := by
        have hz : h =ᶠ[𝓝 (x + w)] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hn
        rw [hz.fderiv_eq]; simp
      rw [this, norm_zero, mul_zero, indicator_of_notMem hw, mul_zero, mul_zero]
  · refine Eventually.of_forall fun w x _ => ?_
    have := ((hdiff (x + w)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const w)).const_mul (Phi k w)
    simpa using this


lemma integrable_Phi_smul (hd : finrank ℝ E = 3) (k : ℝ) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] {g : E → G} (hg : Continuous g) (hgs : HasCompactSupport g) (x : E) :
    Integrable (fun w => Phi k w • g (x + w)) := by
  obtain ⟨ρ, hρ⟩ := hgs.isCompact.isBounded.subset_ball (0 : E)
  obtain ⟨M0, hM0⟩ := hg.bounded_above_of_compact_support hgs
  refine Integrable.mono' (integrable_Phi_dom hd M0 (ρ + ‖x‖))
    ((measurable_Phi k).aestronglyMeasurable.smul
      (hg.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  rw [norm_smul, norm_Phi, mul_inv]
  by_cases hw : w ∈ ball (0 : E) (ρ + ‖x‖)
  · rw [indicator_of_mem hw]
    calc (4 * Real.pi)⁻¹ * ‖w‖⁻¹ * ‖g (x + w)‖ ≤ (4 * Real.pi)⁻¹ * ‖w‖⁻¹ * M0 :=
          mul_le_mul_of_nonneg_left (hM0 _) (by positivity)
      _ = _ := by ring
  · have : g (x + w) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hmem => hw ?_
      have h1 := hρ hmem
      rw [mem_ball_zero_iff] at h1 ⊢
      have : ‖w‖ ≤ ‖x + w‖ + ‖x‖ := by
        calc ‖w‖ = ‖(x + w) - x‖ := by congr 1; abel
          _ ≤ ‖x + w‖ + ‖x‖ := norm_sub_le _ _
      linarith
    rw [this, norm_zero, mul_zero, indicator_of_notMem hw, mul_zero, mul_zero]

lemma integrable_conv_integrand (hd : finrank ℝ E = 3) (k : ℝ) {h : E → ℂ} (hh : Continuous h)
    (hhs : HasCompactSupport h) (x : E) : Integrable (fun w => Phi k w * h (x + w)) :=
  integrable_Phi_smul hd k hh hhs x

lemma integrable_conv_integrand' (hd : finrank ℝ E = 3) (k : ℝ) {h : E → ℂ} (hh : Continuous h)
    (hhs : HasCompactSupport h) (x : E) : Integrable (fun y => Phi k (y - x) * h y) := by
  have := (integrable_conv_integrand hd k hh hhs x).comp_sub_right x
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp

lemma hasCompactSupport_fderiv_apply {h : E → ℂ} (hhs : HasCompactSupport h) (v : E) :
    HasCompactSupport fun y => fderiv ℝ h y v :=
  (hhs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℂ => L v) (by simp)

lemma fderiv_conv_apply (hd : finrank ℝ E = 3) (k : ℝ) {h : E → ℂ} (hh : ContDiff ℝ 1 h)
    (hhs : HasCompactSupport h) (x v : E) :
    fderiv ℝ (conv k h) x v = conv k (fun y => fderiv ℝ h y v) x := by
  rw [(hasFDerivAt_conv hd k hh hhs x).fderiv, conv_eq]
  have hi := integrable_Phi_smul hd k (hh.continuous_fderiv (by norm_num))
    (hhs.fderiv (𝕜 := ℝ)) x
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

/-- `h ∈ C^{n+1}_c ⇒ Φ_k * h ∈ C^n` -/
theorem contDiff_conv (hd : finrank ℝ E = 3) (k : ℝ) (n : ℕ) :
    ∀ {h : E → ℂ}, ContDiff ℝ (n + 1 : ℕ) h → HasCompactSupport h → ContDiff ℝ n (conv k h) := by
  induction n with
  | zero =>
    intro h hh hhs
    refine contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => ?_)
    exact (hasFDerivAt_conv hd k (by exact_mod_cast hh) hhs x).continuousAt
  | succ n ih =>
    intro h hh hhs
    have hh1 : ContDiff ℝ 1 h := hh.of_le (by exact_mod_cast (by omega : 1 ≤ n + 1 + 1))
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl]
    refine contDiff_succ_iff_fderiv_apply.2 ⟨fun x => (hasFDerivAt_conv hd k hh1 hhs x).differentiableAt,
      by simp, fun v => ?_⟩
    have e : (fun x => fderiv ℝ (conv k h) x v) = conv k (fun y => fderiv ℝ h y v) :=
      funext fun x => fderiv_conv_apply hd k hh1 hhs x v
    rw [e]
    refine ih ?_ (hasCompactSupport_fderiv_apply hhs v)
    have := hh.fderiv_right (m := (n + 1 : ℕ)) (by push_cast; exact le_rfl)
    exact this.clm_apply contDiff_const


lemma fderiv_fderiv_apply_eq {F : E → ℂ} (hF : ContDiff ℝ 2 F) (x u v : E) :
    fderiv ℝ (fderiv ℝ F) x u v = fderiv ℝ (fun y => fderiv ℝ F y v) x u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

/-- **the volume potential solves the Helmholtz equation**: `(Δ + k²)(Φ_k * h) = −h`
for `h ∈ C³_c` -/
theorem helm_conv (hd : finrank ℝ E = 3) (k : ℝ) {h : E → ℂ} (hh : ContDiff ℝ 3 h)
    (hhs : HasCompactSupport h) (x : E) :
    Δ (conv k h) x + (k : ℂ) ^ 2 * conv k h x = -h x := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hh2 : ContDiff ℝ 2 h := hh.of_le (by norm_num)
  have hc2 : ContDiff ℝ 2 (conv k h) := contDiff_conv hd k 2 (by exact_mod_cast hh) hhs
  -- second derivatives of the potential
  have hdv : ∀ v : E, ContDiff ℝ 1 fun y => fderiv ℝ h y v := fun v =>
    (hh.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const |>.of_le (by norm_num)
  have h2 : ∀ u v : E, fderiv ℝ (fderiv ℝ (conv k h)) x u v =
      conv k (fun y => fderiv ℝ (fderiv ℝ h) y u v) x := by
    intro u v
    rw [fderiv_fderiv_apply_eq hc2]
    have e : (fun y => fderiv ℝ (conv k h) y v) = conv k (fun y => fderiv ℝ h y v) :=
      funext fun y => fderiv_conv_apply hd k hh1 hhs y v
    rw [e, fderiv_conv_apply hd k (hdv v) (hasCompactSupport_fderiv_apply hhs v)]
    congr 1; funext y; rw [fderiv_fderiv_apply_eq hh2]
  rw [laplacian_eq_sum]
  simp_rw [h2]
  -- linearity of the potential
  have hcs2 : ∀ u v : E, HasCompactSupport fun y => fderiv ℝ (fderiv ℝ h) y u v := fun u v =>
    ((hhs.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] E →L[ℝ] ℂ => L u v)
      (by simp)
  have hcc2 : ∀ u v : E, Continuous fun y => fderiv ℝ (fderiv ℝ h) y u v := fun u v =>
    ((hh.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
      continuous_const |>.clm_apply continuous_const
  have hint : ∀ u v : E, Integrable fun y => Phi k (y - x) * fderiv ℝ (fderiv ℝ h) y u v :=
    fun u v => integrable_conv_integrand' hd k (hcc2 u v) (hcs2 u v) x
  have hint0 : Integrable fun y => Phi k (y - x) * h y :=
    integrable_conv_integrand' hd k hh.continuous hhs x
  have hrep := helm_rep hd k hh2 hhs x
  simp only [conv]
  rw [← integral_finsetSum _ fun i _ => hint _ _, ← integral_const_mul, ← integral_add
    (integrable_finsetSum _ fun i _ => hint _ _) (hint0.const_mul _), ← hrep]
  congr 1; funext y
  rw [laplacian_eq_sum, mul_add, Finset.mul_sum]
  ring

end InverseProblemsLean.PDE
