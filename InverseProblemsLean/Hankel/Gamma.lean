import InverseProblemsLean.Hankel.Rect
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Hankel's formula for `1/Γ` (in logarithmic coordinates)

With `t = e^w`, the Hankel contour around `(-∞,0]` becomes the boundary of the half strip
`{Re w > a, |Im w| < π}`. For every `s ∈ ℂ` and `a ∈ ℝ`,
`-∫_a^∞ F(v-iπ) dv + i∫_{-π}^{π} F(a+iy) dy + ∫_a^∞ F(v+iπ) dv = 2πi/Γ(s)`,
`F(w) = exp(e^w) e^{(1-s)w}`. Proof: independence of `a` (Cauchy on rectangles), the limit
`a → -∞` for `0 < Re s < 1` (reflection formula), and the identity theorem in `s`. -/

open Complex MeasureTheory Set Filter Topology intervalIntegral

namespace InverseProblemsLean.Hankel

/-- The integrand `F(w) = exp(e^w) e^{(1-s)w}`. -/
noncomputable def HF (s w : ℂ) : ℂ := cexp (cexp w) * cexp ((1 - s) * w)

/-- The Hankel integral in logarithmic coordinates. -/
noncomputable def HInt (s : ℂ) (a : ℝ) : ℂ :=
  -(∫ v in Ioi a, HF s (v + ((-Real.pi : ℝ) : ℂ) * I)) +
    I * (∫ y in (-Real.pi)..Real.pi, HF s (a + y * I)) +
    ∫ v in Ioi a, HF s (v + (Real.pi : ℂ) * I)

lemma differentiable_HF (s : ℂ) : Differentiable ℂ (HF s) := by
  unfold HF; fun_prop

lemma continuous_HF (s : ℂ) : Continuous (HF s) := (differentiable_HF s).continuous

lemma norm_HF (s w : ℂ) :
    ‖HF s w‖ = Real.exp (Real.exp w.re * Real.cos w.im + ((1 - s) * w).re) := by
  unfold HF
  rw [norm_mul, norm_exp, norm_exp, exp_re, ← Real.exp_add]

lemma norm_HF_ray (s : ℂ) (v c : ℝ) (hc : Real.cos c = -1) :
    ‖HF s (v + c * I)‖ = Real.exp (-Real.exp v + (1 - s.re) * v + s.im * c) := by
  rw [norm_HF]
  congr 1
  simp [hc, mul_re, mul_im]
  ring

lemma integrable_gexp {B : ℝ} (hB : 0 < B) :
    Integrable fun v : ℝ => Real.exp (-Real.exp v + B * v) := by
  have h := (integrable_comp_exp (fun t : ℝ => Real.exp (-t) * t ^ (B - 1))).2
    (Real.GammaIntegral_convergent hB)
  refine h.congr (Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul]
  rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
  ring_nf

lemma integrableOn_gexp (β a : ℝ) :
    IntegrableOn (fun v : ℝ => Real.exp (-Real.exp v + β * v)) (Ioi a) := by
  set B := |β| + 1
  have hB : 0 < B := by positivity
  refine ((integrable_gexp hB).const_mul (Real.exp ((β - B) * a))).integrableOn.mono' ?_ ?_
  · exact (by fun_prop : Continuous fun v : ℝ => Real.exp (-Real.exp v + β * v)).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (β - B) * v ≤ (β - B) * a :=
      mul_le_mul_of_nonpos_left (le_of_lt hv) (by simp only [B]; linarith [le_abs_self β])
    linarith

lemma integrableOn_HF_ray (s : ℂ) (a c : ℝ) (hc : Real.cos c = -1) :
    IntegrableOn (fun v : ℝ => HF s (v + c * I)) (Ioi a) := by
  refine ((integrableOn_gexp (1 - s.re) a).const_mul (Real.exp (s.im * c))).mono' ?_ ?_
  · exact ((continuous_HF s).comp (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun v => ?_
    rw [norm_HF_ray s v c hc, ← Real.exp_add]
    exact le_of_eq (by ring_nf)

lemma integrable_HF_ray (s : ℂ) (hs : s.re < 1) (c : ℝ) (hc : Real.cos c = -1) :
    Integrable (fun v : ℝ => HF s (v + c * I)) := by
  refine ((integrable_gexp (B := 1 - s.re) (by linarith)).const_mul
    (Real.exp (s.im * c))).mono' ?_ ?_
  · exact ((continuous_HF s).comp (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun v => ?_
    rw [norm_HF_ray s v c hc, ← Real.exp_add]
    exact le_of_eq (by ring_nf)

lemma cos_neg_pi' : Real.cos (-Real.pi) = -1 := by rw [Real.cos_neg, Real.cos_pi]

/-- The Hankel integral does not depend on `a`. -/
theorem HInt_const (s : ℂ) (a b : ℝ) : HInt s a = HInt s b := by
  have hR := integral_boundary_rect_eq_zero_of_differentiableOn (HF s)
    (⟨a, -Real.pi⟩ : ℂ) (⟨b, Real.pi⟩ : ℂ) (differentiable_HF s).differentiableOn
  simp only at hR
  have hB := integral_interval_add_Ioi (integrableOn_HF_ray s a (-Real.pi) cos_neg_pi')
    (integrableOn_HF_ray s b (-Real.pi) cos_neg_pi')
  have hT := integral_interval_add_Ioi (integrableOn_HF_ray s a Real.pi Real.cos_pi)
    (integrableOn_HF_ray s b Real.pi Real.cos_pi)
  unfold HInt
  rw [← hB, ← hT]
  simp only [smul_eq_mul] at hR
  linear_combination -hR

/-- The line integral `∫_ℝ exp(-e^v) e^{(1-s)v} dv = Γ(1-s)` for `Re s < 1`. -/
lemma integral_line_eq_Gamma {s : ℂ} (hs : s.re < 1) :
    ∫ v : ℝ, cexp (-(Real.exp v : ℂ)) * cexp ((1 - s) * v) = Gamma (1 - s) := by
  rw [Gamma_eq_integral (by simp; linarith), GammaIntegral, ← integral_comp_exp]
  congr 1; funext v
  rw [real_smul, ofReal_exp, ofReal_exp, cpow_def_of_ne_zero (exp_ne_zero _), log_exp (by simp [Real.pi_pos])
    (by simp [Real.pi_pos.le])]
  rw [← exp_add, ← exp_add, ← exp_add]
  congr 1; push_cast; ring

/-- The ray integrands expressed through the line integrand. -/
lemma HF_ray_eq (s : ℂ) (v : ℝ) (c : ℝ) (hc : cexp (c * I) = -1) :
    HF s (v + c * I) = cexp ((1 - s) * (c * I)) *
      (cexp (-(Real.exp v : ℂ)) * cexp ((1 - s) * v)) := by
  unfold HF
  rw [exp_add (v : ℂ), hc, ← ofReal_exp, show (1 - s) * (v + c * I) = (1 - s) * v + (1 - s) * (c * I)
    by ring, exp_add]
  ring_nf

lemma exp_pi_I' : cexp ((Real.pi : ℂ) * I) = -1 := by rw [exp_pi_mul_I]
lemma exp_neg_pi_I' : cexp (((-Real.pi : ℝ) : ℂ) * I) = -1 := by
  push_cast; rw [neg_mul, exp_neg, exp_pi_mul_I]; norm_num

/-- Value of the collapsed contour for `0 < Re s < 1`. -/
lemma collapsed_value {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    -(∫ v : ℝ, HF s (v + ((-Real.pi : ℝ) : ℂ) * I)) + ∫ v : ℝ, HF s (v + (Real.pi : ℂ) * I) =
      2 * Real.pi * I / Gamma s := by
  simp_rw [HF_ray_eq s _ _ exp_neg_pi_I', HF_ray_eq s _ _ exp_pi_I']
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_line_eq_Gamma hs1]
  have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs0
  have hsin : Complex.sin (Real.pi * s) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    have := congrArg Complex.re hk
    simp at this
    have hk' : s.re = k := by
      have hp := Real.pi_pos
      field_simp at this; linarith [this]
    rw [hk'] at hs0 hs1
    have h0 : (0 : ℤ) < k := by exact_mod_cast hs0
    have h1 : k < (1 : ℤ) := by exact_mod_cast hs1
    omega
  have hrefl := Gamma_mul_Gamma_one_sub s
  rw [eq_div_iff hsin] at hrefl
  have h2 := Complex.two_sin ((Real.pi : ℂ) * s)
  rw [show -((Real.pi : ℂ) * s) * I = -((Real.pi * s) * I) by ring] at h2
  have e1 : cexp ((1 - s) * (((-Real.pi : ℝ) : ℂ) * I)) = -cexp ((Real.pi * s) * I) := by
    push_cast
    rw [show (1 - s) * (-(Real.pi : ℂ) * I) = -(Real.pi * I) + (Real.pi * s) * I by ring, exp_add,
      exp_neg, exp_pi_mul_I]; ring
  have e2 : cexp ((1 - s) * ((Real.pi : ℂ) * I)) = -cexp (-((Real.pi * s) * I)) := by
    rw [show (1 - s) * ((Real.pi : ℂ) * I) = (Real.pi * I) + -((Real.pi * s) * I) by ring, exp_add,
      exp_pi_mul_I]; ring
  rw [e1, e2, eq_div_iff hG]
  linear_combination (-I * Gamma (1 - s) * Gamma s) * h2 +
    (cexp ((Real.pi * s) * I) - cexp (-((Real.pi * s) * I))) * Gamma (1 - s) * Gamma s * I_sq +
    (2 * I) * hrefl

lemma tendsto_ray (s : ℂ) (hs : s.re < 1) (c : ℝ) (hc : Real.cos c = -1) :
    Tendsto (fun a : ℝ => ∫ v in Ioi a, HF s (v + c * I)) atBot
      (𝓝 (∫ v : ℝ, HF s (v + c * I))) :=
  (aecover_Ioi (μ := volume) (l := atBot) (a := id) tendsto_id).integral_tendsto_of_countably_generated
    (integrable_HF_ray s hs c hc)

lemma tendsto_vert (s : ℂ) (hs : s.re < 1) :
    Tendsto (fun a : ℝ => I * ∫ y in (-Real.pi)..Real.pi, HF s (a + y * I)) atBot (𝓝 0) := by
  set K := 2 * Real.pi * Real.exp (1 + |s.im| * Real.pi)
  have hlim : Tendsto (fun a : ℝ => K * Real.exp ((1 - s.re) * a)) atBot (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (show 0 < 1 - s.re by linarith))
    simpa using this.const_mul K
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_le_atBot 0] with a ha
  rw [norm_mul, norm_I, one_mul]
  have hb : ∀ y ∈ uIoc (-Real.pi) Real.pi, ‖HF s (a + y * I)‖ ≤
      Real.exp (1 + |s.im| * Real.pi) * Real.exp ((1 - s.re) * a) := by
    intro y hy
    have hy' : |y| ≤ Real.pi := by
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hy
      exact abs_le.2 ⟨hy.1.le, hy.2⟩
    rw [norm_HF, ← Real.exp_add]
    apply Real.exp_le_exp.2
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, sub_re, one_re, sub_im, one_im, zero_sub]
    have h1 : Real.exp a * Real.cos y ≤ 1 := by
      calc Real.exp a * Real.cos y ≤ Real.exp a * 1 :=
            mul_le_mul_of_nonneg_left (Real.cos_le_one y) (Real.exp_pos a).le
        _ ≤ 1 := by rw [mul_one]; exact Real.exp_le_one_iff.2 ha
    have h2 : s.im * y ≤ |s.im| * Real.pi := by
      calc s.im * y ≤ |s.im * y| := le_abs_self _
        _ = |s.im| * |y| := abs_mul _ _
        _ ≤ |s.im| * Real.pi := mul_le_mul_of_nonneg_left hy' (abs_nonneg _)
    nlinarith
  refine (norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
  rw [abs_of_pos (show (0:ℝ) < Real.pi - -Real.pi by linarith [Real.pi_pos])]
  simp only [K]; ring

theorem HInt_eq_of_strip {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) (a : ℝ) :
    HInt s a = 2 * Real.pi * I / Gamma s := by
  have hT : Tendsto (fun a => HInt s a) atBot
      (𝓝 (-(∫ v : ℝ, HF s (v + ((-Real.pi : ℝ) : ℂ) * I)) + 0 +
        ∫ v : ℝ, HF s (v + (Real.pi : ℂ) * I))) :=
    (((tendsto_ray s hs1 _ cos_neg_pi').neg).add (tendsto_vert s hs1)).add
      (tendsto_ray s hs1 _ Real.cos_pi)
  rw [add_zero, collapsed_value hs0 hs1] at hT
  have hc : Tendsto (fun b => HInt s b) atBot (𝓝 (HInt s a)) := by
    simp_rw [HInt_const s _ a]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hc hT

/-- Holomorphy of `s ↦ ∫ G(v) e^{-s ℓ(v)} dμ` under exponential-moment bounds. -/
theorem differentiable_integral_exp {μ : Measure ℝ} {G ℓ : ℝ → ℂ}
    (hG : AEStronglyMeasurable G μ) (hℓ : Continuous ℓ)
    (hint : ∀ R : ℝ, 0 ≤ R → Integrable (fun v => ‖G v‖ * Real.exp (R * ‖ℓ v‖)) μ) :
    Differentiable ℂ fun s : ℂ => ∫ v, G v * cexp (-s * ℓ v) ∂μ := by
  intro s₀
  have hm : ∀ s : ℂ, AEStronglyMeasurable (fun v => G v * cexp (-s * ℓ v)) μ := fun s =>
    hG.mul (Continuous.aestronglyMeasurable ((continuous_const.mul hℓ).cexp))
  have hm' : AEStronglyMeasurable (fun v => G v * (-ℓ v * cexp (-s₀ * ℓ v))) μ :=
    hG.mul (Continuous.aestronglyMeasurable (hℓ.neg.mul (continuous_const.mul hℓ).cexp))
  have hexp : ∀ s : ℂ, ∀ v, ‖cexp (-s * ℓ v)‖ ≤ Real.exp (‖s‖ * ‖ℓ v‖) := fun s v => by
    rw [norm_exp]; apply Real.exp_le_exp.2
    refine (re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_neg]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s v => G v * cexp (-s * ℓ v)) (F' := fun s v => G v * (-ℓ v * cexp (-s * ℓ v)))
    (x₀ := s₀) (bound := fun v => ‖G v‖ * Real.exp ((‖s₀‖ + 2) * ‖ℓ v‖))
    (Metric.ball_mem_nhds s₀ one_pos) (Eventually.of_forall hm)
    ((hint ‖s₀‖ (norm_nonneg _)).mono' (hm s₀) (Eventually.of_forall fun v => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hexp s₀ v) (norm_nonneg _)))
    hm' ?_ (hint _ (by positivity)) ?_
  · exact key.2.differentiableAt
  · refine Eventually.of_forall fun v s hs => ?_
    have hs' : ‖s‖ ≤ ‖s₀‖ + 1 := by
      have := norm_sub_norm_le s s₀
      rw [Metric.mem_ball, dist_eq_norm] at hs; linarith
    rw [norm_mul, norm_mul, norm_neg]
    have h1 := hexp s v
    have h2 : Real.exp (‖s‖ * ‖ℓ v‖) ≤ Real.exp ((‖s₀‖ + 1) * ‖ℓ v‖) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hs' (norm_nonneg _))
    have h3 : ‖ℓ v‖ ≤ Real.exp ‖ℓ v‖ := by linarith [Real.add_one_le_exp ‖ℓ v‖]
    have h4 : Real.exp ((‖s₀‖ + 2) * ‖ℓ v‖) = Real.exp ‖ℓ v‖ * Real.exp ((‖s₀‖ + 1) * ‖ℓ v‖) := by
      rw [← Real.exp_add]; ring_nf
    rw [h4]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact mul_le_mul h3 (h1.trans h2) (norm_nonneg _) (Real.exp_pos _).le
  · refine Eventually.of_forall fun v s _ => ?_
    have h : HasDerivAt (fun s : ℂ => -s * ℓ v) (-ℓ v) s := by
      simpa using ((hasDerivAt_id s).neg.mul_const (ℓ v))
    convert h.cexp.const_mul (G v) using 1
    ring

/-- `G(w) = exp(e^w) e^w`, so that `HF s w = G w · e^{-s w}`. -/
noncomputable def HG (w : ℂ) : ℂ := cexp (cexp w) * cexp w

lemma HF_eq (s w : ℂ) : HF s w = HG w * cexp (-s * w) := by
  unfold HF HG
  rw [show (1 - s) * w = w + (-s * w) by ring, exp_add]; ring

lemma differentiable_ray (c : ℝ) (hc : Real.cos c = -1) (hc' : |c| ≤ Real.pi) :
    Differentiable ℂ fun s : ℂ => ∫ v in Ioi (0:ℝ), HF s (v + c * I) := by
  simp_rw [HF_eq]
  refine differentiable_integral_exp (ℓ := fun v : ℝ => (v : ℂ) + c * I)
    (G := fun v : ℝ => HG (v + c * I))
    (Continuous.aestronglyMeasurable (by unfold HG; fun_prop)) (by fun_prop) fun R hR => ?_
  refine ((integrableOn_gexp (1 + R) 0).const_mul (Real.exp (R * Real.pi))).mono' ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by unfold HG; fun_prop))
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_
    have hv : (0:ℝ) < v := hv
    have hn : ‖HG (v + c * I)‖ = Real.exp (-Real.exp v + v) := by
      unfold HG
      rw [norm_mul, norm_exp, norm_exp, exp_re, ← Real.exp_add]
      congr 1; simp [hc]
    have hl : ‖(v : ℂ) + c * I‖ ≤ v + Real.pi := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_real, Real.norm_eq_abs, abs_of_pos hv, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_eq_abs]
      linarith
    rw [Real.norm_of_nonneg (by positivity), hn, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith

lemma differentiable_vert :
    Differentiable ℂ fun s : ℂ => ∫ y in (-Real.pi)..Real.pi, HF s ((0:ℝ) + y * I) := by
  simp_rw [integral_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos]), HF_eq]
  refine differentiable_integral_exp (ℓ := fun y : ℝ => ((0:ℝ) : ℂ) + y * I)
    (G := fun y : ℝ => HG ((0:ℝ) + y * I))
    (Continuous.aestronglyMeasurable (by unfold HG; fun_prop)) (by fun_prop) fun R _ => ?_
  exact (Continuous.integrableOn_Icc (by unfold HG; fun_prop)).mono_set Ioc_subset_Icc_self

/-- **Hankel's formula for `1/Γ`**, for all `s ∈ ℂ`. -/
theorem HInt_eq (s : ℂ) (a : ℝ) : HInt s a = 2 * Real.pi * I / Gamma s := by
  rw [HInt_const s a 0]
  have hf : Differentiable ℂ fun s => HInt s 0 := by
    unfold HInt
    exact (((differentiable_ray _ cos_neg_pi' (by simp [abs_neg, abs_of_pos Real.pi_pos])).neg.add
      (differentiable_vert.const_mul I)).add
      (differentiable_ray _ Real.cos_pi (by simp [abs_of_pos Real.pi_pos])))
  have hg : Differentiable ℂ fun s : ℂ => 2 * Real.pi * I * (Gamma s)⁻¹ :=
    differentiable_one_div_Gamma.const_mul _
  have hU : {s : ℂ | 0 < s.re ∧ s.re < 1} ∈ 𝓝 ((1:ℂ) / 2) := by
    refine IsOpen.mem_nhds ?_ (by norm_num)
    exact (isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0:ℝ)) continuous_re).inter
      (isOpen_lt continuous_re (continuous_const : Continuous fun _ : ℂ => (1:ℝ)))
  have hfg : (fun s => HInt s 0) =ᶠ[𝓝 ((1:ℂ) / 2)] fun s => 2 * Real.pi * I * (Gamma s)⁻¹ :=
    Filter.mem_of_superset hU fun s hs => by
      show HInt s 0 = _
      rw [HInt_eq_of_strip hs.1 hs.2, div_eq_mul_inv]
  have hfa : AnalyticOnNhd ℂ (fun s => HInt s 0) univ := fun z _ => hf.analyticAt z
  have hga : AnalyticOnNhd ℂ (fun s : ℂ => 2 * Real.pi * I * (Gamma s)⁻¹) univ :=
    fun z _ => hg.analyticAt z
  have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hfa hga
    isPreconnected_univ (mem_univ _) hfg (mem_univ s)
  rw [div_eq_mul_inv]; exact this

end InverseProblemsLean.Hankel
