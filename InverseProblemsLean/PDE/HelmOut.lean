import InverseProblemsLean.PDE.HelmConv

/-!
# The volume potential is outgoing

For `h ∈ C¹_c`, `V = Φ_k * h` satisfies `|V| ≤ C/r`, `|∇V − ik x̂ V| ≤ C/r²` (`outgoing_conv`).
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Complex

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- the radial profile `e^{ikt}/(4πt)` -/
noncomputable def psiC (k t : ℝ) : ℂ :=
  (((4 * Real.pi * t)⁻¹ * Real.cos (k * t) : ℝ) : ℂ) + (((4 * Real.pi * t)⁻¹ * Real.sin (k * t) : ℝ) : ℂ) * I

lemma Phi_eq_psiC (k : ℝ) (w : E) : Phi k w = psiC k ‖w‖ := rfl

lemma hasDerivAt_psiC (k : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (psiC k) ((I * k - (t⁻¹ : ℝ)) * psiC k t) t := by
  have hinv : HasDerivAt (fun t : ℝ => (4 * Real.pi * t)⁻¹) (-(4 * Real.pi * 1) / (4 * Real.pi * t) ^ 2) t :=
    ((hasDerivAt_id t).const_mul (4 * Real.pi)).inv (mul_ne_zero (by positivity) ht)
  have hc : HasDerivAt (fun t : ℝ => Real.cos (k * t)) (-(k * Real.sin (k * t))) t :=
    hasDerivAt_cos_mul k t
  have hs : HasDerivAt (fun t : ℝ => Real.sin (k * t)) (k * Real.cos (k * t)) t :=
    hasDerivAt_sin_mul k t
  have h1 := (hinv.mul hc).ofReal_comp
  have h2 := ((hinv.mul hs).ofReal_comp).mul_const I
  have h := h1.add h2
  refine HasDerivAt.congr_deriv (h.congr_of_eventuallyEq (Eventually.of_forall fun t => rfl)) ?_
  apply Complex.ext <;>
  simp only [psiC, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_re, sub_im,
    mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add, zero_sub, neg_zero] <;>
  field_simp <;> ring


lemma fderiv_Phi_apply (k : ℝ) {w : E} (hw : w ≠ 0) (v : E) :
    fderiv ℝ (Phi (E := E) k) w v =
      ((⟪w, v⟫_ℝ / ‖w‖ : ℝ) : ℂ) * ((I * k - (‖w‖⁻¹ : ℝ)) * Phi k w) := by
  have hr : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have e : Phi (E := E) k = fun y => psiC k ‖y‖ := rfl
  rw [e, fderiv_radial hw (hasDerivAt_psiC k hr) v]
  simp [Phi_eq_psiC, smul_eq_mul, Complex.real_smul]

lemma differentiableAt_Phi (k : ℝ) {w : E} (hw : w ≠ 0) : DifferentiableAt ℝ (Phi (E := E) k) w := by
  have hr : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hN : DifferentiableAt ℝ (fun y : E => ‖y‖) w :=
    (contDiffAt_norm (n := 1) ℝ hw).differentiableAt (by norm_num)
  exact (hasDerivAt_psiC k hr).differentiableAt.comp w hN

lemma norm_fderiv_Phi_le (k : ℝ) {w : E} (hw : w ≠ 0) :
    ‖fderiv ℝ (Phi (E := E) k) w‖ ≤ (|k| + ‖w‖⁻¹) * (4 * Real.pi * ‖w‖)⁻¹ := by
  have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_Phi_apply k hw v, norm_mul, norm_mul, norm_Phi, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |⟪w, v⟫_ℝ / ‖w‖| ≤ ‖v‖ := by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
    calc |⟪w, v⟫_ℝ| ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm w v
      _ = ‖v‖ * ‖w‖ := mul_comm _ _
  have h2 : ‖I * k - ((‖w‖⁻¹ : ℝ) : ℂ)‖ ≤ |k| + ‖w‖⁻¹ := by
    calc ‖I * k - ((‖w‖⁻¹ : ℝ) : ℂ)‖ ≤ ‖I * k‖ + ‖((‖w‖⁻¹ : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = |k| + ‖w‖⁻¹ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
  calc |⟪w, v⟫_ℝ / ‖w‖| * (‖I * k - ((‖w‖⁻¹ : ℝ) : ℂ)‖ * (4 * Real.pi * ‖w‖)⁻¹)
      ≤ ‖v‖ * ((|k| + ‖w‖⁻¹) * (4 * Real.pi * ‖w‖)⁻¹) := by
        gcongr
    _ = (|k| + ‖w‖⁻¹) * (4 * Real.pi * ‖w‖)⁻¹ * ‖v‖ := by ring


variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

lemma dist_far {ρ : ℝ} {x x' y : E} (hy : y ∈ ball (0 : E) ρ) (hx' : x' ∈ ball x 1)
    (hx : 2 * ρ + 2 ≤ ‖x‖) : ‖x‖ / 2 ≤ ‖y - x'‖ := by
  rw [mem_ball_zero_iff] at hy
  rw [mem_ball, dist_eq_norm] at hx'
  have e : x = y - (y - x') - (x' - x) := by abel
  have : ‖x‖ ≤ ‖y‖ + ‖y - x'‖ + ‖x' - x‖ := by
    calc ‖x‖ = ‖y - (y - x') - (x' - x)‖ := by rw [← e]
      _ ≤ ‖y - (y - x')‖ + ‖x' - x‖ := norm_sub_le _ _
      _ ≤ ‖y‖ + ‖y - x'‖ + ‖x' - x‖ := by linarith [norm_sub_le y (y - x')]
  linarith


lemma hasCompactSupport_of_tsupport_ball {h : E → ℂ} {ρ : ℝ} (hρ : tsupport h ⊆ ball (0 : E) ρ) :
    HasCompactSupport h :=
  (isCompact_closedBall (0 : E) ρ).of_isClosed_subset (isClosed_tsupport h)
    (hρ.trans ball_subset_closedBall)

/-- the derivative of the potential far from the support, with the derivative on the kernel -/
lemma hasFDerivAt_conv_far (hd : finrank ℝ E = 3) (k : ℝ) {h : E → ℂ} (hh : Continuous h)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : tsupport h ⊆ ball (0 : E) ρ) {x : E} (hx : 2 * ρ + 2 ≤ ‖x‖) :
    HasFDerivAt (conv k h) (∫ y, h y • (-(fderiv ℝ (Phi k) (y - x)))) x := by
  have hx0 : 0 < ‖x‖ := by linarith
  have hhs := hasCompactSupport_of_tsupport_ball hρ
  obtain ⟨M0, hM0⟩ := hh.bounded_above_of_compact_support hhs
  have hM0' : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0)
  set B := M0 * ((|k| + 2 / ‖x‖) * (2 * Real.pi * ‖x‖)⁻¹)
  have hnot : ∀ y, y ∉ ball (0 : E) ρ → h y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h' => hy (hρ h')
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x' y => Phi k (y - x') * h y)
    (F' := fun x' y => h y • (-(fderiv ℝ (Phi k) (y - x'))))
    (bound := (ball (0 : E) ρ).indicator fun _ => B)
    (ball_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x' => (((measurable_Phi k).comp
      (measurable_id.sub_const x')).mul hh.measurable).aestronglyMeasurable
  · exact integrable_conv_integrand' hd k hh hhs x
  · exact (hh.measurable.smul ((measurable_fderiv ℝ (Phi (E := E) k)).comp
      (measurable_id.sub_const x)).neg).aestronglyMeasurable
  · refine Eventually.of_forall fun y x' hx' => ?_
    by_cases hy : y ∈ ball (0 : E) ρ
    · rw [indicator_of_mem hy, norm_smul, norm_neg]
      have hd2 := dist_far hy hx' hx
      have hne : y - x' ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hd2; linarith
      have hr : 0 < ‖y - x'‖ := norm_pos_iff.2 hne
      have hk := norm_fderiv_Phi_le k hne
      have h1 : ‖y - x'‖⁻¹ ≤ 2 / ‖x‖ := by
        rw [inv_le_comm₀ hr (by positivity)]; field_simp; linarith
      have h2 : (4 * Real.pi * ‖y - x'‖)⁻¹ ≤ (2 * Real.pi * ‖x‖)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
      calc ‖h y‖ * ‖fderiv ℝ (Phi k) (y - x')‖ ≤ M0 * ((|k| + 2 / ‖x‖) * (2 * Real.pi * ‖x‖)⁻¹) := by
            gcongr
            · exact hM0 y
            · exact hk.trans (by gcongr)
        _ = B := rfl
    · rw [indicator_of_notMem hy, hnot y hy]; simp
  · exact (integrableOn_const (C := B) measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  · refine Eventually.of_forall fun y x' hx' => ?_
    by_cases hy : h y = 0
    · simp only [hy, mul_zero]
      have e : ((0:ℂ) • (-(fderiv ℝ (Phi k) (y - x')))) = 0 := by ext v; simp
      rw [e]
      exact hasFDerivAt_const (0 : ℂ) x'
    · have hy' : y ∈ ball (0 : E) ρ := by
        by_contra hc; exact hy (hnot y hc)
      have hd2 := dist_far hy' hx' hx
      have hne : y - x' ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hd2; linarith
      have := ((differentiableAt_Phi k hne).hasFDerivAt.comp x'
        ((hasFDerivAt_const y x').sub (hasFDerivAt_id x'))).mul_const (h y)
      refine this.congr_fderiv ?_
      ext v
      simp [mul_comm]


lemma norm_sq_eq_sum_inner (v : E) : ‖v‖ ^ 2 = ∑ i, ⟪v, bas E i⟫_ℝ ^ 2 := by
  rw [← (bas E).repr.norm_map, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs, real_inner_comm]

lemma norm_unit_sub_le {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖b‖ := by
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb
  have e : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = (‖a‖⁻¹ - ‖b‖⁻¹) • a + ‖b‖⁻¹ • (a - b) := by
    rw [sub_smul, smul_sub]; abel
  rw [e]
  have h1 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • a‖ ≤ ‖a - b‖ / ‖b‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have : |‖a‖⁻¹ - ‖b‖⁻¹| * ‖a‖ = |‖b‖ - ‖a‖| / ‖b‖ := by
      rw [inv_sub_inv hna.ne' hnb.ne', abs_div, abs_mul, abs_of_pos hna, abs_of_pos hnb]
      field_simp
    rw [this]
    gcongr
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
  have h2 : ‖‖b‖⁻¹ • (a - b)‖ = ‖a - b‖ / ‖b‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnb)]; field_simp
  calc _ ≤ ‖(‖a‖⁻¹ - ‖b‖⁻¹) • a‖ + ‖‖b‖⁻¹ • (a - b)‖ := norm_add_le _ _
    _ ≤ ‖a - b‖ / ‖b‖ + ‖a - b‖ / ‖b‖ := by rw [h2]; linarith
    _ = 2 * ‖a - b‖ / ‖b‖ := by ring


/-- integral bound for integrands supported in `B_ρ` -/
lemma norm_integral_ball_le {g : E → ℂ} {ρ κ : ℝ} (hκ : ∀ y ∈ ball (0 : E) ρ, ‖g y‖ ≤ κ)
    (hg0 : ∀ y, y ∉ ball (0 : E) ρ → g y = 0) :
    ‖∫ y, g y‖ ≤ κ * (volume : Measure E).real (ball (0 : E) ρ) := by
  have h := norm_integral_le_of_norm_le
    ((integrableOn_const (C := κ) (μ := (volume : Measure E)) measure_ball_lt_top.ne).integrable_indicator
      measurableSet_ball) (Eventually.of_forall fun y => (show ‖g y‖ ≤ (ball (0 : E) ρ).indicator (fun _ => κ) y by
        by_cases hy : y ∈ ball (0 : E) ρ
        · rw [indicator_of_mem hy]; exact hκ y hy
        · rw [indicator_of_notMem hy, hg0 y hy, norm_zero]))
  rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul] at h
  linarith [mul_comm κ ((volume : Measure E).real (ball (0 : E) ρ))]

lemma norm_Phi_far {k ρ : ℝ} {x y : E} (hy : y ∈ ball (0 : E) ρ) (hx : 2 * ρ + 2 ≤ ‖x‖) :
    ‖Phi k (y - x)‖ ≤ (2 * Real.pi * ‖x‖)⁻¹ := by
  have hd2 := dist_far hy (mem_ball_self one_pos) hx
  have hx0 : 0 < ‖x‖ := by
    have : 0 ≤ ‖y - x‖ := norm_nonneg _
    rcases (norm_nonneg x).lt_or_eq with h | h
    · exact h
    · rw [← h] at hd2 hx
      have := norm_nonneg y; rw [mem_ball_zero_iff] at hy; linarith
  have hr : 0 < ‖y - x‖ := by linarith
  rw [norm_Phi, inv_le_inv₀ (mul_pos (by positivity) hr) (by positivity)]
  nlinarith [Real.pi_pos]

/-- **the volume potential is outgoing** -/
theorem outgoing_conv (hd : finrank ℝ E = 3) (k : ℝ) {h : E → ℂ} (hh : ContDiff ℝ 1 h)
    (hhs : HasCompactSupport h) :
    Outgoing k (fun x => (conv k h x).re) (fun x => (conv k h x).im) := by
  obtain ⟨ρ0, hρ0⟩ := hhs.isCompact.isBounded.subset_ball (0 : E)
  set ρ := max ρ0 1
  have hρ1 : 1 ≤ ρ := le_max_right _ _
  have hρ : tsupport h ⊆ ball (0 : E) ρ := hρ0.trans (ball_subset_ball (le_max_left _ _))
  obtain ⟨M0, hM0⟩ := hh.continuous.bounded_above_of_compact_support hhs
  have hM0' : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0)
  set Vol := (volume : Measure E).real (ball (0 : E) ρ)
  have hVol : 0 ≤ Vol := measureReal_nonneg
  set L := M0 * Vol
  have hnot : ∀ y, y ∉ ball (0 : E) ρ → h y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h' => hy (hρ h')
  set β := L * (|k| * ρ + 1) / Real.pi
  refine ⟨2 * ρ + 2, max (L ^ 2 / (4 * Real.pi ^ 2)) (3 * β ^ 2), by linarith, fun x hx => ?_⟩
  have hx0 : 0 < ‖x‖ := by linarith
  -- the potential
  have hV : ‖conv k h x‖ ≤ L * (2 * Real.pi * ‖x‖)⁻¹ := by
    have := norm_integral_ball_le (g := fun y => Phi k (y - x) * h y) (ρ := ρ)
      (κ := (2 * Real.pi * ‖x‖)⁻¹ * M0) (fun y hy => by
        rw [norm_mul]; exact mul_le_mul (norm_Phi_far hy hx) (hM0 y) (norm_nonneg _) (by positivity))
      (fun y hy => by rw [hnot y hy, mul_zero])
    calc ‖conv k h x‖ ≤ _ := this
      _ = L * (2 * Real.pi * ‖x‖)⁻¹ := by ring
  refine ⟨?_, ?_⟩
  · have e : (conv k h x).re ^ 2 + (conv k h x).im ^ 2 = ‖conv k h x‖ ^ 2 := by
      rw [← Complex.sq_norm_sub_sq_re, Complex.sq_norm]; ring_nf
    rw [e]
    have h1 : ‖conv k h x‖ ^ 2 ≤ (L * (2 * Real.pi * ‖x‖)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hV 2
    have h2 : (L * (2 * Real.pi * ‖x‖)⁻¹) ^ 2 = L ^ 2 / (4 * Real.pi ^ 2) / ‖x‖ ^ 2 := by
      field_simp; ring
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · -- the derivative
    have hFd := hasFDerivAt_conv_far hd k hh.continuous (by linarith) hρ hx
    have hdiff : DifferentiableAt ℝ (conv k h) x := hFd.differentiableAt
    have hint : Integrable (fun y => h y • (-(fderiv ℝ (Phi k) (y - x)))) := by
      refine Integrable.mono' ((integrableOn_const (C := M0 * ((|k| + 2 / ‖x‖) *
        (2 * Real.pi * ‖x‖)⁻¹)) (s := ball (0 : E) ρ) (μ := (volume : Measure E))
          measure_ball_lt_top.ne).integrable_indicator measurableSet_ball) (hh.continuous.measurable.smul ((measurable_fderiv ℝ (Phi (E := E) k)).comp
          (measurable_id.sub_const x)).neg).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ ball (0 : E) ρ
      · rw [indicator_of_mem hy, norm_smul, norm_neg]
        have hd2 := dist_far hy (mem_ball_self one_pos) hx
        have hne : y - x ≠ 0 := by intro h0; rw [h0, norm_zero] at hd2; linarith
        have hr : 0 < ‖y - x‖ := norm_pos_iff.2 hne
        have h1 : ‖y - x‖⁻¹ ≤ 2 / ‖x‖ := by
          rw [inv_le_comm₀ hr (by positivity)]; field_simp; linarith
        have h2 : (4 * Real.pi * ‖y - x‖)⁻¹ ≤ (2 * Real.pi * ‖x‖)⁻¹ := by
          rw [inv_le_inv₀ (mul_pos (by positivity) hr) (by positivity)]; nlinarith [Real.pi_pos]
        exact mul_le_mul (hM0 y) ((norm_fderiv_Phi_le k hne).trans (by gcongr)) (norm_nonneg _) hM0'
      · rw [indicator_of_notMem hy, hnot y hy]; simp
    -- the components `X_v`
    have hX : ∀ v : E, ‖v‖ ≤ 1 → ‖fderiv ℝ (conv k h) x v -
        I * k * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * conv k h x‖ ≤ β / ‖x‖ ^ 2 := by
      intro v hv
      rw [hFd.fderiv, ContinuousLinearMap.integral_apply hint, conv, ← integral_const_mul,
        ← integral_sub (hint.apply_continuousLinearMap v) ((integrable_conv_integrand' hd k
          hh.continuous hhs x).const_mul _)]
      have := norm_integral_ball_le (ρ := ρ) (κ := M0 * ((2 * Real.pi * ‖x‖)⁻¹ *
          (|k| * (2 * ρ / ‖x‖) + 2 / ‖x‖)))
        (g := fun y => (h y • (-(fderiv ℝ (Phi k) (y - x)))) v -
          I * k * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * (Phi k (y - x) * h y)) ?_ ?_
      · refine this.trans (le_of_eq ?_)
        simp only [β, L]; field_simp; ring
      · intro y hy
        have hd2 := dist_far hy (mem_ball_self one_pos) hx
        have hne : y - x ≠ 0 := by intro h0; rw [h0, norm_zero] at hd2; linarith
        have hr : 0 < ‖y - x‖ := norm_pos_iff.2 hne
        have hyρ : ‖y‖ < ρ := mem_ball_zero_iff.1 hy
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, smul_eq_mul]
        rw [fderiv_Phi_apply k hne v]
        set P := Phi k (y - x)
        set c1 : ℝ := ⟪y - x, v⟫_ℝ / ‖y - x‖
        set c2 : ℝ := ⟪x, v⟫_ℝ / ‖x‖
        have e : h y * -((c1 : ℂ) * ((I * k - ((‖y - x‖⁻¹ : ℝ) : ℂ)) * P)) - I * k * (c2 : ℂ) * (P * h y)
            = h y * P * (-(I * k) * ((c1 + c2 : ℝ) : ℂ) + ((c1 * ‖y - x‖⁻¹ : ℝ) : ℂ)) := by
          push_cast; ring
        rw [e, norm_mul, norm_mul]
        have hc12 : |c1 + c2| ≤ 2 * ρ / ‖x‖ := by
          have e2 : c1 + c2 = ⟪‖y - x‖⁻¹ • (y - x) + ‖x‖⁻¹ • x, v⟫_ℝ := by
            simp only [c1, c2, inner_add_left, real_inner_smul_left]; field_simp
          rw [e2]
          refine (abs_real_inner_le_norm _ _).trans ?_
          have hu : ‖‖y - x‖⁻¹ • (y - x) + ‖x‖⁻¹ • x‖ ≤ 2 * ‖y‖ / ‖x‖ := by
            have hxy : x - y ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hne
            have h3 := norm_unit_sub_le (a := x - y) (b := x) hxy (norm_pos_iff.1 hx0)
            have e3 : ‖y - x‖⁻¹ • (y - x) + ‖x‖⁻¹ • x = -(‖x - y‖⁻¹ • (x - y) - ‖x‖⁻¹ • x) := by
              rw [← neg_sub x y, norm_neg]; module
            rw [e3, norm_neg]
            have e4 : x - y - x = -y := by abel
            rw [e4, norm_neg] at h3
            exact h3
          calc ‖‖y - x‖⁻¹ • (y - x) + ‖x‖⁻¹ • x‖ * ‖v‖ ≤ 2 * ‖y‖ / ‖x‖ * 1 :=
                mul_le_mul hu hv (norm_nonneg _) (by positivity)
            _ ≤ 2 * ρ / ‖x‖ := by rw [mul_one]; gcongr
        have hc1 : |c1| ≤ 1 := by
          simp only [c1]
          rw [abs_div, abs_of_pos hr, div_le_one hr]
          calc |⟪y - x, v⟫_ℝ| ≤ ‖y - x‖ * ‖v‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖y - x‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
            _ = ‖y - x‖ := mul_one _
        have hr2 : ‖y - x‖⁻¹ ≤ 2 / ‖x‖ := by
          have hd2' : ‖x‖ / 2 ≤ ‖y - x‖ := hd2
          rw [inv_le_comm₀ hr (by positivity)]; field_simp; linarith
        have hbr : ‖-(I * k) * ((c1 + c2 : ℝ) : ℂ) + ((c1 * ‖y - x‖⁻¹ : ℝ) : ℂ)‖ ≤
            |k| * (2 * ρ / ‖x‖) + 2 / ‖x‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hr)]
          gcongr
          calc |c1| * ‖y - x‖⁻¹ ≤ 1 * (2 / ‖x‖) := mul_le_mul hc1 hr2 (by positivity) zero_le_one
            _ = 2 / ‖x‖ := one_mul _
        calc ‖h y‖ * ‖P‖ * ‖-(I * k) * ((c1 + c2 : ℝ) : ℂ) + ((c1 * ‖y - x‖⁻¹ : ℝ) : ℂ)‖
            ≤ M0 * (2 * Real.pi * ‖x‖)⁻¹ * (|k| * (2 * ρ / ‖x‖) + 2 / ‖x‖) := by
              gcongr
              · exact hM0 y
              · exact norm_Phi_far hy hx
          _ = M0 * ((2 * Real.pi * ‖x‖)⁻¹ * (|k| * (2 * ρ / ‖x‖) + 2 / ‖x‖)) := by ring
      · intro y hy
        rw [hnot y hy]; simp
    -- assemble
    set V := conv k h
    have hre : ∀ v, fderiv ℝ (fun z => (V z).re) x v = (fderiv ℝ V x v).re := fun v => by
      rw [show (fun z => (V z).re) = reCLM ∘ V from rfl, fderiv_comp x reCLM.differentiableAt hdiff]
      simp
    have him : ∀ v, fderiv ℝ (fun z => (V z).im) x v = (fderiv ℝ V x v).im := fun v => by
      rw [show (fun z => (V z).im) = imCLM ∘ V from rfl, fderiv_comp x imCLM.differentiableAt hdiff]
      simp
    set X : Fin (finrank ℝ E) → ℂ := fun i => fderiv ℝ V x (bas E i) -
      I * k * ((⟪x, bas E i⟫_ℝ / ‖x‖ : ℝ) : ℂ) * V x
    have hXre : ∀ i, ⟪gradv (fun z => (V z).re) x + (k * (V x).im / ‖x‖) • x, bas E i⟫_ℝ =
        (X i).re := fun i => by
      rw [inner_add_left, real_inner_comm, inner_gradv, hre, real_inner_smul_left]
      simp only [X, sub_re, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
      ring
    have hXim : ∀ i, ⟪gradv (fun z => (V z).im) x - (k * (V x).re / ‖x‖) • x, bas E i⟫_ℝ =
        (X i).im := fun i => by
      rw [inner_sub_left, real_inner_comm, inner_gradv, him, real_inner_smul_left]
      simp only [X, sub_im, mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im]
      ring
    rw [norm_sq_eq_sum_inner, norm_sq_eq_sum_inner]
    simp_rw [hXre, hXim]
    rw [← Finset.sum_add_distrib]
    have hXb : ∀ i, (X i).re ^ 2 + (X i).im ^ 2 ≤ (β / ‖x‖ ^ 2) ^ 2 := fun i => by
      have h1 := hX (bas E i) (by simp)
      have e : (X i).re ^ 2 + (X i).im ^ 2 = ‖X i‖ ^ 2 := by
        rw [← Complex.sq_norm_sub_sq_re, Complex.sq_norm]; ring_nf
      rw [e]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc ∑ i, ((X i).re ^ 2 + (X i).im ^ 2) ≤ ∑ _i : Fin (finrank ℝ E), (β / ‖x‖ ^ 2) ^ 2 :=
          Finset.sum_le_sum fun i _ => hXb i
      _ = 3 * β ^ 2 / ‖x‖ ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hd, nsmul_eq_mul]
          field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

end InverseProblemsLean.PDE
