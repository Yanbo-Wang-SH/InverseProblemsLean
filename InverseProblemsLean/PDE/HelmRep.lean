import InverseProblemsLean.PDE.HelmKernel

/-!
# The Helmholtz fundamental solution and the representation formula

`Φ_k(y) = e^{ik‖y‖}/(4π‖y‖)`.  For compactly supported `g ∈ C²(ℝ³; ℂ)`,
`g(x₀) = −∫ Φ_k(y − x₀) (Δ + k²) g(y) dy` (`helm_rep`).
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Complex

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- the outgoing fundamental solution `e^{ik‖y‖}/(4π‖y‖)` -/
noncomputable def Phi (k : ℝ) (y : E) : ℂ :=
  (((4 * Real.pi * ‖y‖)⁻¹ * Real.cos (k * ‖y‖) : ℝ) : ℂ) +
    (((4 * Real.pi * ‖y‖)⁻¹ * Real.sin (k * ‖y‖) : ℝ) : ℂ) * I

/-- the Laplacian commutes with a continuous linear map -/
lemma laplacian_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {g : E → F}
    (hg : ContDiff ℝ 2 g) (x : E) : Δ (fun y => L (g y)) x = L (Δ g x) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun y => L (g y)) = L ∘ g from rfl,
    L.iteratedFDeriv_comp_left hg.contDiffAt (by norm_num)]
  rfl

lemma laplacian_re {g : E → ℂ} (hg : ContDiff ℝ 2 g) (x : E) :
    Δ (fun y => (g y).re) x = (Δ g x).re :=
  laplacian_clm_comp reCLM hg x

lemma laplacian_im {g : E → ℂ} (hg : ContDiff ℝ 2 g) (x : E) :
    Δ (fun y => (g y).im) x = (Δ g x).im :=
  laplacian_clm_comp imCLM hg x


variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

lemma integrable_kernel_mul (hd : finrank ℝ E = 3) {c : ℝ → ℝ} (hc : Continuous c)
    (hcb : ∀ t, |c t| ≤ 1) {h : E → ℝ} (hh : Continuous h) (hhs : HasCompactSupport h) (x0 : E) :
    Integrable (fun y => c ‖y - x0‖ * ‖y - x0‖⁻¹ * h y) μ := by
  obtain ⟨Mh, hMh⟩ := hh.bounded_above_of_compact_support hhs
  obtain ⟨R, hR⟩ := hhs.isCompact.isBounded.subset_ball (0 : E)
  refine Integrable.mono' (((integrableOn_inv_norm_sub_ball μ hd x0 R).integrable_indicator
    measurableSet_ball).const_mul Mh) ?_ (Eventually.of_forall fun y => ?_)
  · exact (((hc.comp (continuous_norm.comp (continuous_id.sub continuous_const))).measurable.mul
      (continuous_norm.comp (continuous_id.sub continuous_const)).measurable.inv).mul
      hh.measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_norm]
    by_cases hy : y ∈ ball (0 : E) R
    · rw [indicator_of_mem hy]
      have hMy : |h y| ≤ Mh := by simpa using hMh y
      calc |c ‖y - x0‖| * ‖y - x0‖⁻¹ * |h y| ≤ 1 * ‖y - x0‖⁻¹ * Mh := by gcongr; exact hcb _
        _ = Mh * ‖y - x0‖⁻¹ := by ring
    · have : h y = 0 := image_eq_zero_of_notMem_tsupport fun h' => hy (hR h')
      rw [this, abs_zero, mul_zero, indicator_of_notMem hy, mul_zero]

lemma hasDerivAt_cos_mul (k t : ℝ) :
    HasDerivAt (fun t => Real.cos (k * t)) (-(k * Real.sin (k * t))) t := by
  have h := (Real.hasDerivAt_cos (k * t)).comp t ((hasDerivAt_id t).const_mul k)
  have e : -Real.sin (k * t) * (k * 1) = -(k * Real.sin (k * t)) := by ring
  rw [e] at h; exact h

lemma hasDerivAt_sin_mul (k t : ℝ) :
    HasDerivAt (fun t => Real.sin (k * t)) (k * Real.cos (k * t)) t := by
  have h := (Real.hasDerivAt_sin (k * t)).comp t ((hasDerivAt_id t).const_mul k)
  have e : Real.cos (k * t) * (k * 1) = k * Real.cos (k * t) := by ring
  rw [e] at h; exact h

lemma abs_mul_trig_le (k s : ℝ) (hs : |s| ≤ 1) : |k * s| ≤ |k| := by
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hs

/-- the `cos` profile: `∫ cos(k r)/r (Δ + k²) h = −4π h(x₀)` -/
lemma rep_cos (hd : finrank ℝ E = 3) (k : ℝ) {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    (hhs : HasCompactSupport h) (x0 : E) :
    ∫ y, Real.cos (k * ‖y - x0‖) * ‖y - x0‖⁻¹ * (Δ h y + k ^ 2 * h y) =
      -(4 * Real.pi) * h x0 := by
  have h2 : ∀ t, HasDerivAt (fun t => -(k * Real.sin (k * t))) (-(k * (k * Real.cos (k * t)))) t :=
    fun t => ((hasDerivAt_sin_mul k t).const_mul k).neg
  have hb : ∀ t, |-(k * Real.sin (k * t))| ≤ |k| := fun t => by
    rw [abs_neg]; exact abs_mul_trig_le k _ (Real.abs_sin_le_one _)
  have := helm_rep_profile (volume : Measure E) hd (c := fun t => Real.cos (k * t))
    (c' := fun t => -(k * Real.sin (k * t))) (c'' := fun t => -(k * (k * Real.cos (k * t))))
    (k := k) (B := |k|) (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    (hasDerivAt_cos_mul k) h2 (fun t => by ring) (fun t => Real.abs_cos_le_one _) hb hh hhs x0
  rw [this, toSphere_volume_three hd]
  simp

/-- the `sin` profile: `∫ sin(k r)/r (Δ + k²) h = 0` -/
lemma rep_sin (hd : finrank ℝ E = 3) (k : ℝ) {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    (hhs : HasCompactSupport h) (x0 : E) :
    ∫ y, Real.sin (k * ‖y - x0‖) * ‖y - x0‖⁻¹ * (Δ h y + k ^ 2 * h y) = 0 := by
  have h2 : ∀ t, HasDerivAt (fun t => k * Real.cos (k * t)) (-(k * (k * Real.sin (k * t)))) t :=
    fun t => by
      have := (hasDerivAt_cos_mul k t).const_mul k
      have e : k * -(k * Real.sin (k * t)) = -(k * (k * Real.sin (k * t))) := by ring
      rw [e] at this; exact this
  have hb : ∀ t, |k * Real.cos (k * t)| ≤ |k| := fun t =>
    abs_mul_trig_le k _ (Real.abs_cos_le_one _)
  have := helm_rep_profile (volume : Measure E) hd (c := fun t => Real.sin (k * t))
    (c' := fun t => k * Real.cos (k * t)) (c'' := fun t => -(k * (k * Real.sin (k * t))))
    (k := k) (B := |k|) (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    (hasDerivAt_sin_mul k) h2 (fun t => by ring) (fun t => Real.abs_sin_le_one _) hb hh hhs x0
  rw [this]
  simp


/-- **the Helmholtz representation formula** for compactly supported `g ∈ C²`:
`g(x₀) = −∫ Φ_k(y − x₀) (Δ + k²) g(y) dy` -/
theorem helm_rep (hd : finrank ℝ E = 3) (k : ℝ) {g : E → ℂ} (hg : ContDiff ℝ 2 g)
    (hgs : HasCompactSupport g) (x0 : E) :
    ∫ y, Phi k (y - x0) * (Δ g y + (k : ℂ) ^ 2 * g y) = -g x0 := by
  set a : E → ℝ := fun y => (g y).re
  set b : E → ℝ := fun y => (g y).im
  have ha : ContDiff ℝ 2 a := reCLM.contDiff.comp hg
  have hb : ContDiff ℝ 2 b := imCLM.contDiff.comp hg
  have has : HasCompactSupport a := hgs.comp_left (by simp)
  have hbs : HasCompactSupport b := hgs.comp_left (by simp)
  set Ha : E → ℝ := fun y => Δ a y + k ^ 2 * a y
  set Hb : E → ℝ := fun y => Δ b y + k ^ 2 * b y
  have hre : ∀ y, (Δ g y + (k : ℂ) ^ 2 * g y).re = Ha y := fun y => by
    have e := laplacian_re hg y
    simp only [Ha, add_re]
    rw [e]
    simp [a, ← ofReal_pow, re_ofReal_mul]
  have him : ∀ y, (Δ g y + (k : ℂ) ^ 2 * g y).im = Hb y := fun y => by
    have e := laplacian_im hg y
    simp only [Hb, add_im]
    rw [e]
    simp [b, ← ofReal_pow, im_ofReal_mul]
  have hHa : Continuous Ha := (laplacian_continuous ha).add (continuous_const.mul ha.continuous)
  have hHb : Continuous Hb := (laplacian_continuous hb).add (continuous_const.mul hb.continuous)
  have hHas : HasCompactSupport Ha := hasCompactSupport_helm has k
  have hHbs : HasCompactSupport Hb := hasCompactSupport_helm hbs k
  have ic := fun {h : E → ℝ} (hh : Continuous h) (hhs : HasCompactSupport h) =>
    integrable_kernel_mul (volume : Measure E) hd (c := fun t => Real.cos (k * t))
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      (fun t => Real.abs_cos_le_one _) hh hhs x0
  have is := fun {h : E → ℝ} (hh : Continuous h) (hhs : HasCompactSupport h) =>
    integrable_kernel_mul (volume : Measure E) hd (c := fun t => Real.sin (k * t))
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      (fun t => Real.abs_sin_le_one _) hh hhs x0
  have ePhi : ∀ y, Phi k (y - x0) = (((4 * Real.pi)⁻¹ * (Real.cos (k * ‖y - x0‖) * ‖y - x0‖⁻¹) : ℝ) : ℂ) +
      (((4 * Real.pi)⁻¹ * (Real.sin (k * ‖y - x0‖) * ‖y - x0‖⁻¹) : ℝ) : ℂ) * I := fun y => by
    simp only [Phi, mul_inv]; push_cast; ring
  have fre : ∀ y, (Phi k (y - x0) * (Δ g y + (k : ℂ) ^ 2 * g y)).re =
      (4 * Real.pi)⁻¹ * (Real.cos (k * ‖y - x0‖) * ‖y - x0‖⁻¹ * Ha y) -
        (4 * Real.pi)⁻¹ * (Real.sin (k * ‖y - x0‖) * ‖y - x0‖⁻¹ * Hb y) := fun y => by
    rw [mul_re, hre, him, ePhi]; simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero, zero_sub]; ring
  have fim : ∀ y, (Phi k (y - x0) * (Δ g y + (k : ℂ) ^ 2 * g y)).im =
      (4 * Real.pi)⁻¹ * (Real.cos (k * ‖y - x0‖) * ‖y - x0‖⁻¹ * Hb y) +
        (4 * Real.pi)⁻¹ * (Real.sin (k * ‖y - x0‖) * ‖y - x0‖⁻¹ * Ha y) := fun y => by
    rw [mul_im, hre, him, ePhi]; simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero, zero_sub]; ring
  have i1 := (ic hHa hHas).const_mul (4 * Real.pi)⁻¹
  have i2 := (is hHb hHbs).const_mul (4 * Real.pi)⁻¹
  have i3 := (ic hHb hHbs).const_mul (4 * Real.pi)⁻¹
  have i4 := (is hHa hHas).const_mul (4 * Real.pi)⁻¹
  have hint : Integrable (fun y => Phi k (y - x0) * (Δ g y + (k : ℂ) ^ 2 * g y)) := by
    refine Integrable.re_im_iff.1 ?_
    exact ⟨(i1.sub i2).congr (Eventually.of_forall fun y => (fre y).symm),
      (i3.add i4).congr (Eventually.of_forall fun y => (fim y).symm)⟩
  apply Complex.ext
  · change RCLike.re (∫ y, Phi k (y - x0) * (Δ g y + (k : ℂ) ^ 2 * g y)) = _
    rw [← integral_re hint]
    change ∫ y, (Phi k (y - x0) * (Δ g y + (k : ℂ) ^ 2 * g y)).re = _
    simp_rw [fre]
    rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, rep_cos hd k ha has x0,
      rep_sin hd k hb hbs x0]
    simp only [neg_re, a]
    field_simp
    ring
  · change RCLike.im (∫ y, Phi k (y - x0) * (Δ g y + (k : ℂ) ^ 2 * g y)) = _
    rw [← integral_im hint]
    change ∫ y, (Phi k (y - x0) * (Δ g y + (k : ℂ) ^ 2 * g y)).im = _
    simp_rw [fim]
    rw [integral_add i3 i4, integral_const_mul, integral_const_mul, rep_cos hd k hb hbs x0,
      rep_sin hd k ha has x0]
    simp only [neg_im, b]
    field_simp
    ring

end InverseProblemsLean.PDE
