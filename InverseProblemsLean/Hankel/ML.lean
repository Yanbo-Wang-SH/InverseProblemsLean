import InverseProblemsLean.Hankel.Gamma
import InverseProblemsLean.Fractional.MittagLeffler

/-! # The Hankel representation of the Mittag-Leffler function

In logarithmic coordinates `t = e^w`, with `Φ(w) = exp(e^w) e^{αw}/(e^{αw} - z)`:
for `|z| < e^{αb}` the Hankel integral of `Φ` over the boundary of `{Re w > b, |Im w| < π}`
equals `2πi E_α(z)` (geometric series + Hankel's formula for `1/Γ`). -/

open Complex MeasureTheory Set Filter Topology intervalIntegral

namespace InverseProblemsLean.Hankel

/-- `Φ(w) = exp(e^w) e^{αw}/(e^{αw} - z)`. -/
noncomputable def Phi (α : ℝ) (z w : ℂ) : ℂ := cexp (cexp w) * cexp (α * w) / (cexp (α * w) - z)

/-- The Hankel integral of `Φ`. -/
noncomputable def HIntPhi (α : ℝ) (z : ℂ) (a : ℝ) : ℂ :=
  -(∫ v in Ioi a, Phi α z (v + ((-Real.pi : ℝ) : ℂ) * I)) +
    I * (∫ y in (-Real.pi)..Real.pi, Phi α z (a + y * I)) +
    ∫ v in Ioi a, Phi α z (v + (Real.pi : ℂ) * I)

/-- The exponents `s_n = αn + 1`. -/
noncomputable def sN (α : ℝ) (n : ℕ) : ℂ := ((α * n + 1 : ℝ) : ℂ)

lemma norm_HF_sN (α : ℝ) (n : ℕ) (w : ℂ) :
    ‖HF (sN α n) w‖ = Real.exp (cexp w).re * Real.exp (-(α * n) * w.re) := by
  rw [norm_HF, exp_re, ← Real.exp_add]
  congr 1
  simp [sN, mul_re]

lemma Phi_hasSum {α b : ℝ} (hα : 0 < α) {z : ℂ} (hz : ‖z‖ < Real.exp (α * b)) {w : ℂ}
    (hw : b ≤ w.re) : HasSum (fun n : ℕ => z ^ n * HF (sN α n) w) (Phi α z w) := by
  set q := z * cexp (-(α * w))
  have hq : ‖q‖ < 1 := by
    rw [norm_mul, norm_exp]
    have h1 : (-(↑α * w)).re = -(α * w.re) := by simp
    rw [h1]
    calc ‖z‖ * Real.exp (-(α * w.re)) ≤ ‖z‖ * Real.exp (-(α * b)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (norm_nonneg _)
      _ < Real.exp (α * b) * Real.exp (-(α * b)) :=
          mul_lt_mul_of_pos_right hz (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have hg := (hasSum_geometric_of_norm_lt_one hq).mul_left (cexp (cexp w))
  have hE : cexp (α * w) ≠ 0 := exp_ne_zero _
  have hEz : cexp (α * w) - z ≠ 0 := by
    intro h
    have : ‖cexp (α * w)‖ = ‖z‖ := by rw [sub_eq_zero.1 h]
    rw [norm_exp] at this
    have h2 : (↑α * w).re = α * w.re := by simp
    rw [h2] at this
    have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hw hα.le)
    linarith
  convert hg using 1
  · funext n
    unfold HF sN
    rw [mul_pow, ← exp_nat_mul]
    push_cast
    rw [show (1 - (↑α * ↑n + 1)) * w = ↑n * -(↑α * w) by ring]
    ring
  · unfold Phi
    have h1 : 1 - q = (cexp (α * w) - z) / cexp (α * w) := by
      simp only [q]; rw [exp_neg]; field_simp
    rw [h1, inv_div]; ring

/-- One piece of the Hankel integral as a series. -/
lemma piece_hasSum {α b : ℝ} (hα : 0 < α) {z : ℂ} (hz : ‖z‖ < Real.exp (α * b))
    {μ : Measure ℝ} {ℓ : ℝ → ℂ} (hℓ : Continuous ℓ) (hb : ∀ᵐ v ∂μ, b ≤ (ℓ v).re)
    (hC : Integrable (fun v => Real.exp (cexp (ℓ v)).re) μ) :
    HasSum (fun n : ℕ => z ^ n * ∫ v, HF (sN α n) (ℓ v) ∂μ) (∫ v, Phi α z (ℓ v) ∂μ) := by
  set q0 := ‖z‖ * Real.exp (-(α * b))
  have hbound : ∀ n : ℕ, ∀ᵐ v ∂μ, ‖z ^ n * HF (sN α n) (ℓ v)‖ ≤
      q0 ^ n * Real.exp (cexp (ℓ v)).re := fun n => hb.mono fun v hv => by
    rw [norm_mul, norm_pow, norm_HF_sN, mul_pow, mul_comm (Real.exp _), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have : 0 ≤ α * n := by positivity
    nlinarith
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun v => z ^ n * HF (sN α n) (ℓ v)) μ := fun n =>
    (continuous_const.mul ((continuous_HF _).comp hℓ)).aestronglyMeasurable
  have hint : ∀ n : ℕ, Integrable (fun v => z ^ n * HF (sN α n) (ℓ v)) μ := fun n =>
    (hC.const_mul (q0 ^ n)).mono' (hmeas n) (hbound n)
  have hq0 : q0 < 1 := by
    simp only [q0]
    calc ‖z‖ * Real.exp (-(α * b)) < Real.exp (α * b) * Real.exp (-(α * b)) :=
          mul_lt_mul_of_pos_right hz (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have hq00 : 0 ≤ q0 := by positivity
  have hsum : Summable fun n : ℕ => ∫ v, ‖z ^ n * HF (sN α n) (ℓ v)‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun v => norm_nonneg _)
      (fun n => ?_) ((summable_geometric_of_lt_one hq00 hq0).mul_right
        (∫ v, Real.exp (cexp (ℓ v)).re ∂μ))
    rw [← MeasureTheory.integral_const_mul]
    exact integral_mono_ae (hint n).norm (hC.const_mul _) (hbound n)
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  convert h using 1
  · funext n; rw [MeasureTheory.integral_const_mul]
  · refine integral_congr_ae (hb.mono fun v hv => ?_)
    exact (Phi_hasSum hα hz hv).tsum_eq.symm

lemma ray_hyps (b c : ℝ) (hc : Real.cos c = -1) :
    (∀ᵐ (v : ℝ) ∂(volume.restrict (Ioi b)), b ≤ ((v : ℂ) + c * I).re) ∧
      Integrable (fun v : ℝ => Real.exp (cexp ((v : ℂ) + c * I)).re) (volume.restrict (Ioi b)) := by
  refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun v hv => by simp; exact le_of_lt hv, ?_⟩
  refine (integrableOn_gexp 0 b).congr_fun (fun v _ => ?_) measurableSet_Ioi
  simp [exp_re, hc]

lemma vert_hyps (b : ℝ) :
    (∀ᵐ (y : ℝ) ∂(volume.restrict (Ioc (-Real.pi) Real.pi)), b ≤ ((b : ℂ) + y * I).re) ∧
      Integrable (fun y : ℝ => Real.exp (cexp ((b : ℂ) + y * I)).re)
        (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
  refine ⟨Eventually.of_forall fun y => by simp, ?_⟩
  exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self

/-- **Hankel representation, large-contour form**: for `|z| < e^{αb}`,
`HIntPhi α z b = 2πi E_α(z)`. -/
theorem HIntPhi_eq_ML {α b : ℝ} (hα : 0 < α) {z : ℂ} (hz : ‖z‖ < Real.exp (α * b)) :
    HIntPhi α z b = 2 * Real.pi * I * InverseProblemsLean.Fractional.mittagLeffler α 1 z := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hB := piece_hasSum hα hz (μ := volume.restrict (Ioi b)) (by fun_prop)
    (ray_hyps b _ cos_neg_pi').1 (ray_hyps b _ cos_neg_pi').2
  have hT := piece_hasSum hα hz (μ := volume.restrict (Ioi b)) (by fun_prop)
    (ray_hyps b _ Real.cos_pi).1 (ray_hyps b _ Real.cos_pi).2
  have hV := piece_hasSum hα hz (μ := volume.restrict (Ioc (-Real.pi) Real.pi)) (by fun_prop)
    (vert_hyps b).1 (vert_hyps b).2
  have hsum := (hB.neg.add (hV.mul_left I)).add hT
  have hsum' : HasSum (fun n : ℕ => z ^ n * HInt (sN α n) b) (HIntPhi α z b) := by
    convert hsum using 1
    · funext n; unfold HInt; rw [integral_of_le hpi]; ring
    · unfold HIntPhi; rw [integral_of_le hpi]
  have hML : HasSum (fun n : ℕ => z ^ n * HInt (sN α n) b)
      (2 * Real.pi * I * InverseProblemsLean.Fractional.mittagLeffler α 1 z) := by
    rw [InverseProblemsLean.Fractional.mittagLeffler_eq_tsum]
    convert ((InverseProblemsLean.Fractional.summable_mlCoeff_mul_pow hα one_pos z).hasSum).mul_left
      (2 * Real.pi * I) using 1
    funext n
    rw [HInt_eq, sN, Gamma_ofReal, InverseProblemsLean.Fractional.mlCoeff]
    push_cast
    ring
  exact hsum'.unique hML

/-! ## The pole and the shift of the contour -/

section pole

variable {α : ℝ} {z : ℂ}

/-- The only solution of `e^{αw} = z` in the closed strip `|Im w| ≤ π`. -/
lemma exp_eq_iff_strip (hα : 0 < α) (hα1 : α < 1) (hz : z ≠ 0)
    (harg : |arg z| < α * Real.pi) {w : ℂ} (hw : |w.im| ≤ Real.pi) (h : cexp (α * w) = z) :
    w = log z / α := by
  have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  rw [← exp_log hz, exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have him := congrArg Complex.im hn
  simp [log_im] at him
  have hn0 : n = 0 := by
    have h1 : |(n : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      have : (n : ℝ) * (2 * Real.pi) = α * w.im - arg z := by linarith
      rw [this]
      calc |α * w.im - arg z| ≤ |α * w.im| + |arg z| := abs_sub _ _
        _ = α * |w.im| + |arg z| := by rw [abs_mul, abs_of_pos hα]
        _ < α * Real.pi + α * Real.pi := by nlinarith [abs_nonneg w.im]
        _ ≤ 2 * Real.pi := by nlinarith [Real.pi_pos]
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at h1
    have : |(n : ℝ)| < 1 := by
      by_contra hc; push_neg at hc; nlinarith [Real.pi_pos]
    have : |n| < 1 := by exact_mod_cast this
    have := abs_lt.1 this
    omega
  rw [hn0] at hn; simp at hn
  rw [eq_div_iff hα0, ← hn]; ring

/-- Uniform lower bound for the denominator on the rays `Im w = ±π`. -/
lemma den_lower (hα : 0 < α) (hα1 : α < 1) (hz : z ≠ 0) (harg : |arg z| < α * Real.pi)
    {c : ℝ} (hc : |c| = Real.pi) :
    ∃ δ > 0, ∀ v : ℝ, δ ≤ ‖cexp (α * ((v : ℂ) + c * I)) - z‖ := by
  set u := z * cexp (-(α * c * I))
  have hu : ¬ (u.im = 0 ∧ 0 ≤ u.re) := by
    rintro ⟨h1, h2⟩
    have hu0 : u ≠ 0 := mul_ne_zero hz (exp_ne_zero _)
    have h2' : 0 < u.re := by
      rcases h2.lt_or_eq with h | h
      · exact h
      · exact absurd (Complex.ext h.symm h1) hu0
    have hue : u = (u.re : ℂ) := Complex.ext (by simp) (by simp [h1])
    have heq : cexp (α * (((Real.log u.re / α : ℝ) : ℂ) + c * I)) = z := by
      have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
      rw [show (α : ℂ) * (((Real.log u.re / α : ℝ) : ℂ) + c * I) = (Real.log u.re : ℂ) + α * c * I by
        push_cast; field_simp, exp_add, ← ofReal_exp, Real.exp_log h2', ← hue]
      simp only [u]; rw [mul_assoc, ← exp_add]; simp
    have := exp_eq_iff_strip hα hα1 hz harg (by simp [hc]) heq
    have him : c = arg z / α := by
      have h := congrArg Complex.im this
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
        Complex.div_ofReal_im, log_im] at h
      linarith
    have : |arg z| = α * Real.pi := by
      rw [← hc, him, abs_div, abs_of_pos hα]; field_simp
    linarith
  have hδ : ∃ δ > 0, ∀ ρ : ℝ, 0 ≤ ρ → δ ≤ ‖(ρ : ℂ) - u‖ := by
    by_cases hre : u.re ≤ 0
    · have hu0 : u ≠ 0 := mul_ne_zero hz (exp_ne_zero _)
      refine ⟨‖u‖, norm_pos_iff.2 hu0, fun ρ hρ => ?_⟩
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        normSq_apply, normSq_apply]
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, zero_sub]
      nlinarith
    · push_neg at hre
      have him : u.im ≠ 0 := fun h => hu ⟨h, hre.le⟩
      refine ⟨|u.im|, abs_pos.2 him, fun ρ _ => ?_⟩
      calc |u.im| = |((ρ : ℂ) - u).im| := by simp
        _ ≤ ‖(ρ : ℂ) - u‖ := abs_im_le_norm _
  obtain ⟨δ, hδ0, hδ⟩ := hδ
  refine ⟨δ, hδ0, fun v => ?_⟩
  have e : cexp (α * ((v : ℂ) + c * I)) - z =
      cexp (α * c * I) * (((Real.exp (α * v) : ℝ) : ℂ) - u) := by
    simp only [u]
    rw [mul_sub, ofReal_exp, ← exp_add, mul_left_comm, ← exp_add]
    push_cast
    ring_nf
    simp
  have h0 : ((α : ℂ) * c * I).re = 0 := by simp
  rw [e, norm_mul, norm_exp, h0, Real.exp_zero, one_mul]
  have := hδ _ (Real.exp_pos (α * v)).le
  convert this using 2

lemma norm_Phi_ray (c : ℝ) (hc : Real.cos c = -1) (v : ℝ) :
    ‖Phi α z ((v : ℂ) + c * I)‖ =
      Real.exp (-Real.exp v + α * v) / ‖cexp (α * ((v : ℂ) + c * I)) - z‖ := by
  unfold Phi
  rw [norm_div, norm_mul, norm_exp, norm_exp, exp_re, ← Real.exp_add]
  congr 2
  simp [hc, mul_re]

lemma continuous_Phi_ray (hα : 0 < α) (hα1 : α < 1) (hz : z ≠ 0) (harg : |arg z| < α * Real.pi)
    {c : ℝ} (hc : |c| = Real.pi) : Continuous fun v : ℝ => Phi α z ((v : ℂ) + c * I) := by
  obtain ⟨δ, hδ, hδb⟩ := den_lower hα hα1 hz harg hc
  have hf : Continuous fun v : ℝ => cexp (cexp ((v : ℂ) + c * I)) * cexp (α * ((v : ℂ) + c * I)) := by
    fun_prop
  have hg : Continuous fun v : ℝ => cexp (α * ((v : ℂ) + c * I)) - z := by fun_prop
  have hne : ∀ v : ℝ, cexp (α * ((v : ℂ) + c * I)) - z ≠ 0 := fun v h => by
    have := hδb v; simp only [h, norm_zero] at this; linarith
  exact hf.div hg hne

lemma bound_Phi_ray (hα : 0 < α) (hα1 : α < 1) (hz : z ≠ 0) (harg : |arg z| < α * Real.pi)
    {c : ℝ} (hc : |c| = Real.pi) (hc' : Real.cos c = -1) :
    ∃ δ > 0, ∀ v : ℝ, ‖Phi α z ((v : ℂ) + c * I)‖ ≤ Real.exp (-Real.exp v + α * v) / δ := by
  obtain ⟨δ, hδ, hδb⟩ := den_lower hα hα1 hz harg hc
  refine ⟨δ, hδ, fun v => ?_⟩
  rw [norm_Phi_ray c hc' v]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hδ (hδb v)

lemma integrableOn_Phi_ray (hα : 0 < α) (hα1 : α < 1) (hz : z ≠ 0)
    (harg : |arg z| < α * Real.pi) {c : ℝ} (hc : |c| = Real.pi) (hc' : Real.cos c = -1) (a : ℝ) :
    IntegrableOn (fun v : ℝ => Phi α z ((v : ℂ) + c * I)) (Ioi a) := by
  obtain ⟨δ, hδ, hb⟩ := bound_Phi_ray hα hα1 hz harg hc hc'
  refine ((integrableOn_gexp α a).div_const δ).mono'
    (continuous_Phi_ray hα hα1 hz harg hc).aestronglyMeasurable (Eventually.of_forall hb)

lemma integrable_Phi_ray (hα : 0 < α) (hα1 : α < 1) (hz : z ≠ 0)
    (harg : |arg z| < α * Real.pi) {c : ℝ} (hc : |c| = Real.pi) (hc' : Real.cos c = -1) :
    Integrable (fun v : ℝ => Phi α z ((v : ℂ) + c * I)) := by
  obtain ⟨δ, hδ, hb⟩ := bound_Phi_ray hα hα1 hz harg hc hc'
  refine ((integrable_gexp hα).div_const δ).mono'
    (continuous_Phi_ray hα hα1 hz harg hc).aestronglyMeasurable (Eventually.of_forall hb)

lemma abs_neg_pi : |(-Real.pi)| = Real.pi := by rw [abs_neg, abs_of_pos Real.pi_pos]
lemma abs_pi : |Real.pi| = Real.pi := abs_of_pos Real.pi_pos

/-- The residue factorisation `Φ = h/(w - w₀)`. -/
noncomputable def hres (α : ℝ) (z : ℂ) (w : ℂ) : ℂ :=
  cexp (cexp w) * cexp (α * w) / dslope (fun w : ℂ => cexp (α * w)) (log z / α) w

/-- **Shift of the contour across the pole** `w₀ = log z / α`. -/
theorem HIntPhi_shift (hα : 0 < α) (hα1 : α < 1) (hz : z ≠ 0) (harg : |arg z| < α * Real.pi)
    {a b : ℝ} (ha : Real.exp (α * a) < ‖z‖) (hb : ‖z‖ < Real.exp (α * b)) :
    HIntPhi α z a = HIntPhi α z b - 2 * Real.pi * I * (cexp (cexp (log z / α)) / α) := by
  have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  set w₀ := log z / α with hw₀
  have hE : ∀ w : ℂ, |w.im| ≤ Real.pi → cexp (α * w) = z → w = w₀ := fun w hw h =>
    exp_eq_iff_strip hα hα1 hz harg hw h
  have hEw₀ : cexp (α * w₀) = z := by
    rw [hw₀, mul_div_cancel₀ _ hα0, exp_log hz]
  have hw₀re : w₀.re = Real.log ‖z‖ / α := by
    rw [hw₀, div_ofReal_re, log_re]
  have hw₀im : w₀.im = arg z / α := by rw [hw₀, div_ofReal_im, log_im]
  have hlz : α * a < Real.log ‖z‖ := by
    rw [← Real.log_exp (α * a)]; exact Real.log_lt_log (Real.exp_pos _) ha
  have hlz' : Real.log ‖z‖ < α * b := by
    rw [← Real.log_exp (α * b)]; exact Real.log_lt_log (norm_pos_iff.2 hz) hb
  set za : ℂ := ⟨a, -Real.pi⟩
  set zb : ℂ := ⟨b, Real.pi⟩
  have h1 : za.re < w₀.re := by
    show a < w₀.re; rw [hw₀re, lt_div_iff₀ hα]; linarith
  have h2 : w₀.re < zb.re := by
    show w₀.re < b; rw [hw₀re, div_lt_iff₀ hα]; linarith
  have h3 : za.im < w₀.im := by
    show -Real.pi < w₀.im; rw [hw₀im, lt_div_iff₀ hα]
    have := neg_abs_le (arg z); nlinarith [Real.pi_pos]
  have h4 : w₀.im < zb.im := by
    show w₀.im < Real.pi; rw [hw₀im, div_lt_iff₀ hα]
    have := le_abs_self (arg z); nlinarith [Real.pi_pos]
  -- points of the rectangle have `|Im| ≤ π`
  have hrim : ∀ u ∈ Rct za zb, |u.im| ≤ Real.pi := fun u hu => by
    have := hu.2
    simp only [mem_preimage, za, zb] at this
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at this
    exact abs_le.2 ⟨this.1, this.2⟩
  -- the factorisation
  set E : ℂ → ℂ := fun w => cexp (α * w)
  have hEd : Differentiable ℂ E := by fun_prop
  have hds : DifferentiableOn ℂ (dslope E w₀) univ :=
    (Complex.differentiableOn_dslope univ_mem).2 hEd.differentiableOn
  have hderiv : deriv E w₀ = α * z := by
    have : HasDerivAt E (cexp (α * w₀) * α) w₀ := by
      simpa using ((hasDerivAt_id w₀).const_mul (α : ℂ)).cexp
    rw [this.deriv, hEw₀]; ring
  have hdsne : ∀ u ∈ Rct za zb, dslope E w₀ u ≠ 0 := fun u hu => by
    by_cases hu' : u = w₀
    · rw [hu', dslope_same, hderiv]; exact mul_ne_zero hα0 hz
    · rw [dslope_of_ne _ hu', slope_def_field]
      refine div_ne_zero (fun h => hu' (hE u (hrim u hu) ?_)) (sub_ne_zero.2 hu')
      rw [sub_eq_zero] at h; simp only [E] at h; rw [h, hEw₀]
  have hhd : DifferentiableOn ℂ (hres α z) (Rct za zb) := by
    unfold hres
    exact ((by fun_prop : Differentiable ℂ fun w : ℂ => cexp (cexp w) * cexp (α * w)).differentiableOn).div
      (hds.mono (subset_univ _)) hdsne
  have hres_w₀ : hres α z w₀ = cexp (cexp w₀) / α := by
    unfold hres
    rw [dslope_same]
    change cexp (cexp w₀) * cexp (α * w₀) / deriv E w₀ = _
    rw [hderiv, hEw₀]; field_simp
  have hpole := rectInt_pole h1 h2 h3 h4 hhd
  have hcongr : rectInt (Phi α z) za zb = rectInt (fun u => hres α z u / (u - w₀)) za zb := by
    have hc : ContinuousOn (fun u => hres α z u / (u - w₀)) (Rct za zb \ {w₀}) :=
      (hhd.continuousOn.mono diff_subset).div (by fun_prop) fun u hu => sub_ne_zero.2 hu.2
    rw [rectInt_add (g₁ := fun u => hres α z u / (u - w₀)) (g₂ := fun _ => 0) h3 h4 h1 h2 hc
      continuousOn_const]
    · simp [rectInt]
    · intro u hu hne
      simp only [add_zero, hres, Phi]
      have hden : cexp (α * u) - z ≠ 0 := fun h =>
        hne (hE u (hrim u hu) (sub_eq_zero.1 h))
      rw [dslope_of_ne _ hne, slope_def_field]
      change _ = _ / ((E u - E w₀) / (u - w₀)) / (u - w₀)
      simp only [E]; rw [hEw₀]
      field_simp [sub_ne_zero.2 hne]
  have hR : rectInt (Phi α z) za zb = 2 * Real.pi * I * (cexp (cexp w₀) / α) := by
    rw [hcongr, hpole, hres_w₀]
  unfold rectInt at hR
  simp only [za, zb, smul_eq_mul] at hR
  have hB := integral_interval_add_Ioi
    (integrableOn_Phi_ray hα hα1 hz harg abs_neg_pi cos_neg_pi' a)
    (integrableOn_Phi_ray hα hα1 hz harg abs_neg_pi cos_neg_pi' b)
  have hT := integral_interval_add_Ioi
    (integrableOn_Phi_ray hα hα1 hz harg abs_pi Real.cos_pi a)
    (integrableOn_Phi_ray hα hα1 hz harg abs_pi Real.cos_pi b)
  unfold HIntPhi
  rw [← hB, ← hT]
  linear_combination -hR

lemma tendsto_vert_Phi (hα : 0 < α) (hz : z ≠ 0) :
    Tendsto (fun a : ℝ => I * ∫ y in (-Real.pi)..Real.pi, Phi α z (a + y * I)) atBot (𝓝 0) := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  set K := 2 * Real.pi * (Real.exp 1 * (2 / ‖z‖))
  have hlim : Tendsto (fun a : ℝ => K * Real.exp (α * a)) atBot (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hα)
    simpa using this.const_mul K
  have hev : ∀ᶠ a : ℝ in atBot, Real.exp (α * a) ≤ ‖z‖ / 2 := by
    have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hα)).eventually
      (eventually_le_nhds (show (0:ℝ) < ‖z‖ / 2 by positivity))
    exact this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_le_atBot 0, hev] with a ha hea
  rw [norm_mul, norm_I, one_mul]
  have hb : ∀ y ∈ uIoc (-Real.pi) Real.pi, ‖Phi α z (a + y * I)‖ ≤
      Real.exp 1 * (2 / ‖z‖) * Real.exp (α * a) := by
    intro y _
    unfold Phi
    have hn1 : ‖cexp (α * ((a : ℂ) + y * I))‖ = Real.exp (α * a) := by
      rw [norm_exp]; congr 1; simp
    have hden : ‖z‖ / 2 ≤ ‖cexp (α * ((a : ℂ) + y * I)) - z‖ := by
      have := norm_sub_norm_le z (cexp (α * ((a : ℂ) + y * I)))
      rw [norm_sub_rev] at this; rw [hn1] at this; linarith
    have hn0 : ‖cexp (cexp ((a : ℂ) + y * I))‖ ≤ Real.exp 1 := by
      rw [norm_exp, exp_re]; apply Real.exp_le_exp.2
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      calc Real.exp a * Real.cos y ≤ Real.exp a * 1 :=
            mul_le_mul_of_nonneg_left (Real.cos_le_one y) (Real.exp_pos a).le
        _ ≤ 1 := by rw [mul_one]; exact Real.exp_le_one_iff.2 ha
    rw [norm_div, norm_mul, hn1, div_le_iff₀ (by linarith)]
    calc ‖cexp (cexp ((a : ℂ) + y * I))‖ * Real.exp (α * a)
        ≤ Real.exp 1 * Real.exp (α * a) :=
          mul_le_mul_of_nonneg_right hn0 (Real.exp_pos _).le
      _ = Real.exp 1 * (2 / ‖z‖) * Real.exp (α * a) * (‖z‖ / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
  rw [abs_of_pos (show (0:ℝ) < Real.pi - -Real.pi by linarith [Real.pi_pos])]
  simp only [K]; ring

/-- **Hankel representation, collapsed form** (before the change of variables `r = e^v`). -/
theorem ML_collapsed (hα : 0 < α) (hα1 : α < 1) (hz : z ≠ 0) (harg : |arg z| < α * Real.pi) :
    InverseProblemsLean.Fractional.mittagLeffler α 1 z = cexp (cexp (log z / α)) / α +
      (2 * Real.pi * I)⁻¹ * (-(∫ v : ℝ, Phi α z (v + ((-Real.pi : ℝ) : ℂ) * I)) +
        ∫ v : ℝ, Phi α z (v + (Real.pi : ℂ) * I)) := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ‖z‖ < Real.exp (α * b) := by
    refine ⟨(Real.log ‖z‖ + 1) / α, ?_⟩
    rw [mul_div_cancel₀ _ hα.ne', Real.exp_add, Real.exp_log hz0]
    linarith [Real.add_one_le_exp (1:ℝ), mul_lt_mul_of_pos_left
      (show (1:ℝ) < Real.exp 1 by linarith [Real.add_one_le_exp (1:ℝ)]) hz0]
  -- the limit of the Hankel integral as `a → -∞`
  have hT : Tendsto (fun a => HIntPhi α z a) atBot
      (𝓝 (-(∫ v : ℝ, Phi α z (v + ((-Real.pi : ℝ) : ℂ) * I)) + 0 +
        ∫ v : ℝ, Phi α z (v + (Real.pi : ℂ) * I))) := by
    have hr1 := (aecover_Ioi (μ := volume) (l := atBot) (a := id) tendsto_id).integral_tendsto_of_countably_generated
      (integrable_Phi_ray hα hα1 hz harg abs_neg_pi cos_neg_pi')
    have hr2 := (aecover_Ioi (μ := volume) (l := atBot) (a := id) tendsto_id).integral_tendsto_of_countably_generated
      (integrable_Phi_ray hα hα1 hz harg abs_pi Real.cos_pi)
    exact ((hr1.neg.add (tendsto_vert_Phi hα hz)).add hr2)
  -- eventually the Hankel integral is constant
  have hev : ∀ᶠ a : ℝ in atBot, HIntPhi α z a =
      2 * Real.pi * I * InverseProblemsLean.Fractional.mittagLeffler α 1 z -
        2 * Real.pi * I * (cexp (cexp (log z / α)) / α) := by
    have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hα)).eventually
      (eventually_lt_nhds hz0)
    filter_upwards [this] with a ha
    have ha' : Real.exp (α * a) < ‖z‖ := ha
    rw [HIntPhi_shift hα hα1 hz harg ha' hb, HIntPhi_eq_ML hα hb]
  have hc := tendsto_nhds_unique (hT.congr' hev) tendsto_const_nhds
  rw [add_zero] at hc
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  rw [hc]; field_simp; ring

end pole

end InverseProblemsLean.Hankel
