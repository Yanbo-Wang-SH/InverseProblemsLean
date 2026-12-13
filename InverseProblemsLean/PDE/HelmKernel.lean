import InverseProblemsLean.PDE.Represent
import InverseProblemsLean.PDE.Resolvent

/-!
# The regularised Helmholtz kernels

For a profile `c` with `c'' = −k² c` (`c(r) = cos kr` or `sin kr`) the kernel
`K_ε(y) = c(‖y‖) ψ_ε(‖y‖)` (`ψ_ε(r) = η(r/ε − 1)/r`) is `C²` and
`(Δ + k²) K_ε(y) = c(‖y‖) Lk_ε(y) + 2 c'(‖y‖) Sk_ε(y)`, `Sk_ε(y) = η'(‖y‖/ε − 1)/(ε‖y‖)`,
both supported in the shell `ε ≤ ‖y‖ ≤ 2ε` (`helm_Kc`).
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.PDE

local notation "sT" => Real.smoothTransition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- the shell term `η'(‖y‖/ε − 1)/(ε‖y‖)` -/
noncomputable def Sk (ε : ℝ) (y : E) : ℝ := deriv sT (‖y‖ / ε - 1) / (ε * ‖y‖)

/-- the regularised kernel `c(‖y‖) ψ_ε(‖y‖)` -/
noncomputable def Kc (c : ℝ → ℝ) (ε : ℝ) (y : E) : ℝ := c ‖y‖ * psi ε ‖y‖

lemma psi_add {ε r : ℝ} (hε : 0 < ε) (hr : r ≠ 0) :
    Qf (r / ε) / r ^ 2 + psi ε r / r = deriv sT (r / ε - 1) / (ε * r) := by
  unfold Qf psi
  field_simp
  ring

lemma Kc_eventually_zero {c : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) : Kc c ε =ᶠ[𝓝 (0 : E)] fun _ => 0 := by
  filter_upwards [ball_mem_nhds (0 : E) hε] with y hy
  rw [Kc, psi_eq_zero hε (by rw [mem_ball_zero_iff] at hy; exact hy.le), mul_zero]

lemma Kc_contDiff {c : ℝ → ℝ} (hc : ContDiff ℝ 2 c) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (Kc c ε : E → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst hy; exact contDiffAt_const.congr_of_eventuallyEq (Kc_eventually_zero hε)
  · exact ((hc.contDiffAt.mul (psi_contDiffAt (norm_ne_zero_iff.2 hy)))).comp y
      (contDiffAt_norm ℝ hy)

/-- **`(Δ + k²) K_ε`** -/
lemma helm_Kc (hd : finrank ℝ E = 3) {c c' c'' : ℝ → ℝ} {k : ℝ} (hc : ContDiff ℝ 2 c)
    (h1 : ∀ t, HasDerivAt c (c' t) t) (h2 : ∀ t, HasDerivAt c' (c'' t) t)
    (hcc : ∀ t, c'' t = -k ^ 2 * c t) {ε : ℝ} (hε : 0 < ε) (y : E) :
    Δ (Kc c ε : E → ℝ) y + k ^ 2 * Kc c ε y = c ‖y‖ * Lk ε y + 2 * c' ‖y‖ * Sk ε y := by
  by_cases hy : y = 0
  · subst hy
    rw [(laplacian_congr_nhds (Kc_eventually_zero hε)).eq_of_nhds, laplacian_const]
    simp [Kc, Lk, Sk, psi_eq_zero hε hε.le]
  have hr : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have hr' : ∀ᶠ t in 𝓝 ‖y‖, t ≠ 0 := isOpen_ne.mem_nhds hr
  have h := laplacian_radial (ψ := fun r => c r * psi ε r)
    (ψ' := fun r => c' r * psi ε r + c r * (Qf (r / ε) / r ^ 2))
    (ψ'' := fun r => c'' r * psi ε r + c' r * (Qf (r / ε) / r ^ 2) +
      (c' r * (Qf (r / ε) / r ^ 2) +
        c r * ((Qd (r / ε) * (1 / ε) * r ^ 2 - Qf (r / ε) * (2 * r)) / (r ^ 2) ^ 2))) hy
    (by filter_upwards [hr'] with t ht using hc.contDiffAt.mul (psi_contDiffAt ht))
    (by filter_upwards [hr'] with t ht using (h1 t).mul (psi_hasDerivAt hε ht))
    (((h2 ‖y‖).mul (psi_hasDerivAt hε hr)).add ((h1 ‖y‖).mul (psi'_hasDerivAt hε hr)))
  rw [show (Kc c ε : E → ℝ) = fun y : E => c ‖y‖ * psi ε ‖y‖ from rfl, h, hd]
  simp only [Kc, Lk, Sk, smul_eq_mul, hcc]
  have e := psi_add hε hr
  rw [← e]
  unfold psi
  field_simp
  ring


/-- `div(v∇u − u∇v) = vΔu − uΔv` -/
lemma divg_green {u v : E → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : E) :
    divg (fun y => v y • gradv u y + (-u y) • gradv v y) x = v x * Δ u x - u x * Δ v x := by
  have h1 : ContDiff ℝ 1 fun y => v y • gradv u y := (hv.of_le (by norm_num)).smul (gradv_contDiff hu)
  have h2 : ContDiff ℝ 1 fun y => (-u y) • gradv v y :=
    (hu.of_le (by norm_num)).neg.smul (gradv_contDiff hv)
  rw [divg_add (h1.differentiable (by norm_num) x) (h2.differentiable (by norm_num) x),
    divg_smul_gradv' hu (hv.of_le (by norm_num)),
    divg_smul_gradv' hv (hu.of_le (by norm_num)).neg]
  have e : fderiv ℝ (fun y => -u y) x (gradv v x) = -fderiv ℝ u x (gradv v x) := by
    rw [fderiv_fun_neg]; rfl
  rw [e, fderiv_gradv_comm u v x]
  ring

lemma laplacian_eq_zero_of_notMem_tsupport {g : E → ℝ} {x : E} (hx : x ∉ tsupport g) :
    Δ g x = 0 := by
  have h : g =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  rw [(laplacian_congr_nhds h).eq_of_nhds, laplacian_const]; rfl

lemma gradv_eq_zero_of_notMem_tsupport {g : E → ℝ} {x : E} (hx : x ∉ tsupport g) :
    gradv g x = 0 := by
  have h : g =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  simp [gradv, h.fderiv_eq]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Green's second identity for a compactly supported function** -/
theorem green_compact {g v : E → ℝ} (hg : ContDiff ℝ 2 g) (hgs : HasCompactSupport g)
    (hv : ContDiff ℝ 2 v) : ∫ y, (v y * Δ g y - g y * Δ v y) ∂μ = 0 := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ tsupport g ⊆ ball (0 : E) R := by
    obtain ⟨R, hR⟩ := hgs.isCompact.isBounded.subset_ball (0 : E)
    exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  have hF : ContDiff ℝ 1 fun y => v y • gradv g y + (-g y) • gradv v y :=
    ((hv.of_le (by norm_num)).smul (gradv_contDiff hg)).add
      ((hg.of_le (by norm_num)).neg.smul (gradv_contDiff hv))
  have hdiv := divergence_ballR μ hF hR0
  have hzero : ∀ θ : sphere (0 : E) 1, ⟪(fun y => v y • gradv g y + (-g y) • gradv v y)
      (R • (θ : E)), θ⟫_ℝ = 0 := by
    intro θ
    have hθ : R • (θ : E) ∉ tsupport g := fun h => by
      have := hR h
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hR0,
        norm_eq_of_mem_sphere θ, mul_one] at this
      exact lt_irrefl _ this
    simp [gradv_eq_zero_of_notMem_tsupport hθ, image_eq_zero_of_notMem_tsupport hθ]
  simp only [hzero, integral_zero, mul_zero] at hdiv
  simp_rw [divg_green hg hv] at hdiv
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : E) R)]
  · exact hdiv
  · intro y hy
    have hy' : y ∉ tsupport g := fun h => hy (hR h)
    rw [laplacian_eq_zero_of_notMem_tsupport hy', image_eq_zero_of_notMem_tsupport hy']
    ring


lemma Sk_eq_zero {ε : ℝ} (hε : 0 < ε) {y : E} (hy : ‖y‖ < ε ∨ 2 * ε < ‖y‖) : Sk ε y = 0 := by
  rw [Sk, deriv_sT_eq_zero, zero_div]
  rcases hy with h | h
  · left; rw [sub_neg, div_lt_one hε]; exact h
  · right; rw [lt_sub_iff_add_lt, lt_div_iff₀ hε]; linarith

lemma abs_Sk_le {ε D : ℝ} (hε : 0 < ε) (hD : ∀ t, |deriv sT t| ≤ D) (y : E) :
    |Sk ε y| ≤ (closedBall (0 : E) (2 * ε)).indicator (fun _ => D / ε ^ 2) y := by
  by_cases hy : ‖y‖ < ε ∨ 2 * ε < ‖y‖
  · rw [Sk_eq_zero hε hy, abs_zero]
    exact indicator_nonneg (fun _ _ => div_nonneg ((abs_nonneg _).trans (hD 0)) (by positivity)) _
  · push_neg at hy
    have hmem : y ∈ closedBall (0 : E) (2 * ε) := by rw [mem_closedBall_zero_iff]; exact hy.2
    rw [indicator_of_mem hmem, Sk, abs_div, abs_of_pos (by nlinarith : 0 < ε * ‖y‖)]
    rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
    have := hD (‖y‖ / ε - 1)
    have hD0 : 0 ≤ D := (abs_nonneg _).trans this
    nlinarith [mul_le_mul_of_nonneg_left hy.1 (mul_nonneg hD0 hε.le)]

lemma psi_le_inv {ε r : ℝ} (hr : 0 ≤ r) : psi ε r ≤ r⁻¹ := by
  rw [psi]
  exact mul_le_of_le_one_left (inv_nonneg.2 hr) (Real.smoothTransition.le_one _)

lemma psi_nonneg {ε r : ℝ} (hr : 0 ≤ r) : 0 ≤ psi ε r :=
  mul_nonneg (Real.smoothTransition.nonneg _) (inv_nonneg.2 hr)

/-- `1/‖y − x₀‖` is integrable on every ball (dimension 3) -/
lemma integrableOn_inv_norm_sub_ball (hd : finrank ℝ E = 3) (x0 : E) (R : ℝ) :
    IntegrableOn (fun y => ‖y - x0‖⁻¹) (ball (0 : E) R) μ := by
  set R' := R + ‖x0‖ + 1
  have h2 : IntegrableOn (fun x : E => ‖x‖⁻¹) (ball (0 : E) R') μ := by
    rw [integrableOn_fun_norm_addHaar μ (f := fun r : ℝ => r⁻¹), hd]
    have : IntegrableOn (fun y : ℝ => y) (Ioo 0 R') :=
      (continuous_id.integrableOn_Icc (a := 0) (b := R')).mono_set Ioo_subset_Icc_self
    refine this.congr_fun (fun y hy => ?_) measurableSet_Ioo
    have : (y : ℝ) ≠ 0 := hy.1.ne'
    simp only [smul_eq_mul]; field_simp
  have hi := (h2.integrable_indicator measurableSet_ball).comp_sub_right x0
  refine (hi.integrableOn (s := ball (0 : E) R)).congr_fun (fun y hy => ?_) measurableSet_ball
  have : y - x0 ∈ ball (0 : E) R' := by
    rw [mem_ball_zero_iff]
    rw [mem_ball_zero_iff] at hy
    calc ‖y - x0‖ ≤ ‖y‖ + ‖x0‖ := norm_sub_le _ _
      _ < R' := by simp only [R']; linarith
  simp [indicator_of_mem this]


lemma hasCompactSupport_helm {g : E → ℝ} (hgs : HasCompactSupport g) (k : ℝ) :
    HasCompactSupport fun y => Δ g y + k ^ 2 * g y := by
  refine HasCompactSupport.intro hgs.isCompact fun y hy => ?_
  rw [laplacian_eq_zero_of_notMem_tsupport hy, image_eq_zero_of_notMem_tsupport hy]
  ring

/-- **`∫ K_ε(y − x₀) (Δ + k²) g = ∫ g (Δ + k²) K_ε(y − x₀)`** for compactly supported `g` -/
lemma helm_green_eps (hd : finrank ℝ E = 3) {c c' c'' : ℝ → ℝ} {k : ℝ} (hc : ContDiff ℝ 2 c)
    (h1 : ∀ t, HasDerivAt c (c' t) t) (h2 : ∀ t, HasDerivAt c' (c'' t) t)
    (hcc : ∀ t, c'' t = -k ^ 2 * c t) {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (hgs : HasCompactSupport g) (x0 : E) {ε : ℝ} (hε : 0 < ε) :
    ∫ y, Kc c ε (y - x0) * (Δ g y + k ^ 2 * g y) ∂μ =
      ∫ y, g y * (c ‖y - x0‖ * Lk ε (y - x0) + 2 * c' ‖y - x0‖ * Sk ε (y - x0)) ∂μ := by
  set v : E → ℝ := fun y => Kc c ε (y - x0) with hvdef
  have hv : ContDiff ℝ 2 v := (Kc_contDiff hc hε).comp (contDiff_id.sub contDiff_const)
  have hgr := green_compact μ hg hgs hv
  have hΔv : ∀ y, Δ v y = Δ (Kc c ε : E → ℝ) (y - x0) := fun y => laplacian_comp_sub _ x0 y
  have hhel : ∀ y, g y * (c ‖y - x0‖ * Lk ε (y - x0) + 2 * c' ‖y - x0‖ * Sk ε (y - x0)) =
      g y * (Δ v y + k ^ 2 * v y) := by
    intro y; rw [hΔv, hvdef]; simp only; rw [helm_Kc hd hc h1 h2 hcc hε]
  simp_rw [hhel]
  have i1 : Integrable (fun y => v y * (Δ g y + k ^ 2 * g y)) μ :=
    (hv.continuous.mul ((laplacian_continuous hg).add (continuous_const.mul hg.continuous))
      ).integrable_of_hasCompactSupport (hasCompactSupport_helm hgs k).mul_left
  have i2 : Integrable (fun y => g y * (Δ v y + k ^ 2 * v y)) μ :=
    (hg.continuous.mul ((laplacian_continuous hv).add (continuous_const.mul hv.continuous))
      ).integrable_of_hasCompactSupport hgs.mul_right
  have e : (fun y => v y * (Δ g y + k ^ 2 * g y)) =
      fun y => (v y * Δ g y - g y * Δ v y) + g y * (Δ v y + k ^ 2 * v y) := by
    funext y; ring
  have i3 : Integrable (fun y => v y * Δ g y - g y * Δ v y) μ := by
    have := i1.sub i2
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply]; ring
  rw [e, integral_add i3 i2, hgr, zero_add]


/-- the shell term vanishes in the limit -/
lemma shell_Sk_limit (hd : finrank ℝ E = 3) {f : E → ℝ} {M : ℝ} (hf : ∀ y, |f y| ≤ M)
    (x0 : E) (hint : ∀ ε > 0, Integrable (fun y => f y * Sk ε (y - x0)) μ) :
    Tendsto (fun ε => ∫ y, f y * Sk ε (y - x0) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D, hD0, hD⟩ := exists_deriv_sT_bound
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  set V := μ.real (ball (0 : E) 1)
  have hbound : ∀ ε > 0, |∫ y, f y * Sk ε (y - x0) ∂μ| ≤ 8 * M * D * V * ε := by
    intro ε hε
    have h1 : ∀ y, ‖f y * Sk ε (y - x0)‖ ≤
        (closedBall x0 (2 * ε)).indicator (fun _ => M * (D / ε ^ 2)) y := by
      intro y
      rw [Real.norm_eq_abs, abs_mul]
      have h := abs_Sk_le hε hD (y - x0)
      by_cases hy : y ∈ closedBall x0 (2 * ε)
      · rw [indicator_of_mem hy]
        have hy' : y - x0 ∈ closedBall (0 : E) (2 * ε) := by
          rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact hy
        rw [indicator_of_mem hy'] at h
        exact mul_le_mul (hf y) h (abs_nonneg _) hM
      · rw [indicator_of_notMem hy]
        have hy' : y - x0 ∉ closedBall (0 : E) (2 * ε) := by
          rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact hy
        rw [indicator_of_notMem hy'] at h
        have : Sk ε (y - x0) = 0 := abs_nonpos_iff.1 h
        rw [this, abs_zero, mul_zero]
    have hi : Integrable ((closedBall x0 (2 * ε)).indicator fun _ => M * (D / ε ^ 2)) μ :=
      (integrableOn_const (C := M * (D / ε ^ 2)) measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    have h2 := norm_integral_le_of_norm_le hi (Eventually.of_forall h1)
    rw [Real.norm_eq_abs, integral_indicator_const _ measurableSet_closedBall, smul_eq_mul] at h2
    have hvol : μ.real (closedBall x0 (2 * ε)) = (2 * ε) ^ 3 * V := by
      rw [measureReal_def, Measure.addHaar_closedBall μ x0 (by positivity), hd,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      rfl
    rw [hvol] at h2
    calc _ ≤ (2 * ε) ^ 3 * V * (M * (D / ε ^ 2)) := h2
      _ = 8 * M * D * V * ε := by field_simp; ring
  have hlim : Tendsto (fun ε : ℝ => 8 * M * D * V * ε) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => 8 * M * D * V * ε) (𝓝 0) (𝓝 (8 * M * D * V * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Real.norm_eq_abs]; exact hbound ε hε


/-- **Helmholtz representation for a radial profile**: for compactly supported `g ∈ C²`,
`∫ c(‖y − x₀‖) ‖y − x₀‖⁻¹ (Δ + k²) g(y) dy = −σ(S) c(0) g(x₀)` (`c'' = −k² c`) -/
theorem helm_rep_profile (hd : finrank ℝ E = 3) {c c' c'' : ℝ → ℝ} {k B : ℝ}
    (hc : ContDiff ℝ 2 c) (h1 : ∀ t, HasDerivAt c (c' t) t) (h2 : ∀ t, HasDerivAt c' (c'' t) t)
    (hcc : ∀ t, c'' t = -k ^ 2 * c t) (hcb : ∀ t, |c t| ≤ 1) (hc'b : ∀ t, |c' t| ≤ B)
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) (hgs : HasCompactSupport g) (x0 : E) :
    ∫ y, c ‖y - x0‖ * ‖y - x0‖⁻¹ * (Δ g y + k ^ 2 * g y) ∂μ =
      -(μ.toSphere.real univ) * (g x0 * c 0) := by
  set h : E → ℝ := fun y => Δ g y + k ^ 2 * g y with hh
  have hhc : Continuous h := (laplacian_continuous hg).add (continuous_const.mul hg.continuous)
  have hhs : HasCompactSupport h := hasCompactSupport_helm hgs k
  obtain ⟨Mh, hMh⟩ := hhc.bounded_above_of_compact_support hhs
  obtain ⟨Mg, hMg⟩ := hg.continuous.bounded_above_of_compact_support hgs
  obtain ⟨R, hR⟩ := hhs.isCompact.isBounded.subset_ball (0 : E)
  -- the left-hand side
  have hA : Tendsto (fun ε => ∫ y, Kc c ε (y - x0) * h y ∂μ) (𝓝[>] 0)
      (𝓝 (∫ y, c ‖y - x0‖ * ‖y - x0‖⁻¹ * h y ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => Mh * (ball (0 : E) R).indicator (fun y => ‖y - x0‖⁻¹) y) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (((Kc_contDiff hc hε).continuous.comp (continuous_id.sub continuous_const)).mul
        hhc).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hy : y ∈ ball (0 : E) R
      · rw [indicator_of_mem hy]
        have hK : |Kc c ε (y - x0)| ≤ ‖y - x0‖⁻¹ := by
          rw [Kc, abs_mul, abs_of_nonneg (psi_nonneg (norm_nonneg _))]
          calc |c ‖y - x0‖| * psi ε ‖y - x0‖ ≤ 1 * ‖y - x0‖⁻¹ :=
                mul_le_mul (hcb _) (psi_le_inv (norm_nonneg _)) (psi_nonneg (norm_nonneg _))
                  zero_le_one
            _ = _ := one_mul _
        calc |Kc c ε (y - x0)| * |h y| ≤ ‖y - x0‖⁻¹ * Mh :=
              mul_le_mul hK (by simpa using hMh y) (abs_nonneg _) (inv_nonneg.2 (norm_nonneg _))
          _ = Mh * ‖y - x0‖⁻¹ := mul_comm _ _
      · have : h y = 0 := image_eq_zero_of_notMem_tsupport fun h' => hy (hR h')
        rw [this, abs_zero, mul_zero, indicator_of_notMem hy, mul_zero]
    · exact ((integrableOn_inv_norm_sub_ball μ hd x0 R).integrable_indicator
        measurableSet_ball).const_mul Mh
    · have hne : ∀ᵐ y ∂μ, y ≠ x0 := by
        have := measure_singleton (μ := μ) x0
        exact (compl_mem_ae_iff.2 this)
      filter_upwards [hne] with y hy
      have hr : 0 < ‖y - x0‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0:ℝ) < ‖y - x0‖ / 2)] with ε hε
      rw [Kc, psi_eq_inv hε.1 (by linarith [hε.2])]
  -- the right-hand side
  have hB1 := shell_limit hd μ (u := fun y => g y * c ‖y - x0‖)
    (hg.continuous.mul (hc.continuous.comp (continuous_norm.comp
      (continuous_id.sub continuous_const)))) x0
  have hint : ∀ ε > 0, Integrable (fun y => (g y * (2 * c' ‖y - x0‖)) * Sk ε (y - x0)) μ := by
    intro ε hε
    have i1 : Integrable (fun y => g y * (c ‖y - x0‖ * Lk ε (y - x0) +
        2 * c' ‖y - x0‖ * Sk ε (y - x0))) μ := by
      have e : (fun y => g y * (c ‖y - x0‖ * Lk ε (y - x0) + 2 * c' ‖y - x0‖ * Sk ε (y - x0))) =
          fun y => g y * (Δ (fun z => Kc c ε (z - x0)) y + k ^ 2 * Kc c ε (y - x0)) := by
        funext y; rw [laplacian_comp_sub, helm_Kc hd hc h1 h2 hcc hε]
      rw [e]
      have hv : ContDiff ℝ 2 fun z => Kc c ε (z - x0) :=
        (Kc_contDiff hc hε).comp (contDiff_id.sub contDiff_const)
      exact (hg.continuous.mul ((laplacian_continuous hv).add
        (continuous_const.mul hv.continuous))).integrable_of_hasCompactSupport hgs.mul_right
    have i2 : Integrable (fun y => g y * c ‖y - x0‖ * Lk ε (y - x0)) μ :=
      ((hg.continuous.mul (hc.continuous.comp (continuous_norm.comp
        (continuous_id.sub continuous_const)))).mul ((Lk_continuous hd hε).comp
        (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
        (hgs.mul_right.mul_right)
    refine (i1.sub i2).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply]; ring
  have hB2 := shell_Sk_limit μ hd (f := fun y => g y * (2 * c' ‖y - x0‖)) (M := Mg * (2 * B))
    (fun y => by
      rw [abs_mul, abs_mul, abs_two]
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (hc'b 0)
      exact mul_le_mul (by simpa using hMg y) (by linarith [hc'b ‖y - x0‖])
        (by positivity) ((abs_nonneg _).trans (by simpa using hMg y))) x0 hint
  have hsum := hB1.add hB2
  rw [add_zero] at hsum
  have heq : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∫ y, Kc c ε (y - x0) * h y ∂μ =
      (∫ y, g y * c ‖y - x0‖ * Lk ε (y - x0) ∂μ) +
        ∫ y, g y * (2 * c' ‖y - x0‖) * Sk ε (y - x0) ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [helm_green_eps μ hd hc h1 h2 hcc hg hgs x0 hε]
    have i2 : Integrable (fun y => g y * c ‖y - x0‖ * Lk ε (y - x0)) μ :=
      ((hg.continuous.mul (hc.continuous.comp (continuous_norm.comp
        (continuous_id.sub continuous_const)))).mul ((Lk_continuous hd hε).comp
        (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
        (hgs.mul_right.mul_right)
    rw [← integral_add i2 (hint ε hε)]
    congr 1; funext y; ring
  have := tendsto_nhds_unique (hA.congr' heq) hsum
  rw [this]
  simp only [norm_zero, sub_self]

end InverseProblemsLean.PDE
