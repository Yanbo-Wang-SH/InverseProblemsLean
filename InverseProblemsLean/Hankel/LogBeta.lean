import InverseProblemsLean.Hankel.Rect
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # A Beta-type integral by residues

For `0 < Re c < 1` and `|φ| < π`:
`∫_ℝ e^{cx}/(e^x + e^{iφ}) dx = 2πi e^{i(c-1)(π+φ)}/(1 - e^{2πic})`.
For `φ = 0` this is `∫₀^∞ u^{c-1}/(1+u) du = π/sin(πc)`. Proof: residue at `w = i(π+φ)` in the
rectangle `[-R,R] × [0,2π]`, periodicity of the denominator, and `R → ∞`. -/

open Complex MeasureTheory Set Filter Topology intervalIntegral

namespace InverseProblemsLean.Hankel

lemma integrable_exp_div_one_add {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Integrable fun x : ℝ => Real.exp (a * x) / (1 + Real.exp x) := by
  have hc : Continuous fun x : ℝ => Real.exp (a * x) / (1 + Real.exp x) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div
      (continuous_const.add Real.continuous_exp) fun x => (add_pos one_pos (Real.exp_pos x)).ne'
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic ha0 0).mono' hc.aestronglyMeasurable.restrict
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (a * x), Real.exp_pos x]
  · refine (integrableOn_exp_mul_Ioi (show a - 1 < 0 by linarith) 0).mono'
      hc.aestronglyMeasurable.restrict (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity),
      show (a - 1) * x = a * x - x by ring, Real.exp_sub]
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos x)]
    nlinarith [Real.exp_pos (a * x), Real.exp_pos x, mul_pos (Real.exp_pos (a * x)) (Real.exp_pos x)]

/-- `|e^x + e^{iφ}|² = e^{2x} + 2e^x cos φ + 1`. -/
lemma norm_sq_exp_add (x φ : ℝ) :
    ‖cexp x + cexp (φ * I)‖ ^ 2 = Real.exp x ^ 2 + 2 * Real.exp x * Real.cos φ + 1 := by
  rw [Complex.sq_norm, normSq_apply]
  simp only [add_re, add_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, ← ofReal_exp, ofReal_re,
    ofReal_im]
  have := Real.sin_sq_add_cos_sq φ
  nlinarith

lemma one_add_cos_pos {φ : ℝ} (hφ : |φ| < Real.pi) : 0 < 1 + Real.cos φ := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := |φ|) (y := Real.pi) (abs_nonneg _) le_rfl hφ
  rw [Real.cos_pi, Real.cos_abs] at this; linarith

lemma norm_exp_add_ge {φ : ℝ} (hφ : |φ| < Real.pi) (x : ℝ) :
    Real.sqrt ((1 + Real.cos φ) / 2) * (1 + Real.exp x) ≤ ‖cexp x + cexp (φ * I)‖ := by
  have hm := one_add_cos_pos hφ
  have hc1 := Real.cos_le_one φ
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, Real.sq_sqrt (by linarith),
    norm_sq_exp_add]
  nlinarith [sq_nonneg (Real.exp x - 1), Real.exp_pos x]

lemma norm_cexp_cw (c w : ℂ) : ‖cexp (c * w)‖ = Real.exp (c.re * w.re - c.im * w.im) := by
  rw [norm_exp]; simp [mul_re]

lemma integrable_exp_div_exp_add {c : ℂ} (hc0 : 0 < c.re) (hc1 : c.re < 1) {φ : ℝ}
    (hφ : |φ| < Real.pi) :
    Integrable fun x : ℝ => cexp (c * x) / (cexp x + cexp (φ * I)) := by
  set m := Real.sqrt ((1 + Real.cos φ) / 2)
  have hm : 0 < m := Real.sqrt_pos.2 (by linarith [one_add_cos_pos hφ])
  have hden : ∀ x : ℝ, cexp x + cexp (φ * I) ≠ 0 := fun x h => by
    have := norm_exp_add_ge hφ x; rw [h, norm_zero] at this
    have : 0 < m * (1 + Real.exp x) := by positivity
    linarith
  refine ((integrable_exp_div_one_add hc0 hc1).div_const m).mono' ?_
    (Eventually.of_forall fun x => ?_)
  · exact (Continuous.div (by fun_prop) (by fun_prop) hden).aestronglyMeasurable
  · rw [norm_div, norm_cexp_cw, div_div]
    simp only [ofReal_re, ofReal_im, mul_zero, sub_zero]
    have hb := norm_exp_add_ge hφ x
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by rw [mul_comm]; exact hb)

theorem int_exp_div_exp_add {c : ℂ} (hc0 : 0 < c.re) (hc1 : c.re < 1) {φ : ℝ}
    (hφ : |φ| < Real.pi) :
    ∫ x : ℝ, cexp (c * x) / (cexp x + cexp (φ * I)) =
      2 * Real.pi * I * cexp (I * (c - 1) * (Real.pi + φ)) / (1 - cexp (2 * Real.pi * I * c)) := by
  have hpi := Real.pi_pos
  have hφ' := abs_lt.1 hφ
  set f : ℂ → ℂ := fun w => cexp (c * w) / (cexp w + cexp (φ * I)) with hf
  set m := Real.sqrt ((1 + Real.cos φ) / 2)
  have hm : 0 < m := Real.sqrt_pos.2 (by linarith [one_add_cos_pos hφ])
  -- integrability on the real line
  have hden : ∀ x : ℝ, cexp x + cexp (φ * I) ≠ 0 := fun x h => by
    have := norm_exp_add_ge hφ x; rw [h, norm_zero] at this
    have : 0 < m * (1 + Real.exp x) := by positivity
    linarith
  have hint : Integrable fun x : ℝ => f x := by
    refine ((integrable_exp_div_one_add hc0 hc1).div_const m).mono' ?_
      (Eventually.of_forall fun x => ?_)
    · exact (Continuous.div (by fun_prop) (by fun_prop) hden).aestronglyMeasurable
    · simp only [hf]
      rw [norm_div, norm_cexp_cw, div_div]
      simp only [ofReal_re, ofReal_im, mul_zero, sub_zero]
      have hb := norm_exp_add_ge hφ x
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by rw [mul_comm]; exact hb)
  -- the pole
  set p : ℂ := ((Real.pi + φ : ℝ) : ℂ) * I with hp
  set E : ℂ → ℂ := fun w => cexp w + cexp (φ * I) with hE
  have hEp : E p = 0 := by
    simp only [hE, hp]; push_cast
    rw [add_mul, exp_add, exp_pi_mul_I]; ring
  have hzero : ∀ w : ℂ, 0 ≤ w.im → w.im ≤ 2 * Real.pi → E w = 0 → w = p := by
    intro w h0 h2 hw
    have : cexp w = cexp p := by
      have := hEp; simp only [hE] at this hw; linear_combination hw - this
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 this
    have him := congrArg Complex.im hn
    have hre := congrArg Complex.re hn
    simp [hp] at him hre
    have hn0 : n = 0 := by
      have h1 : (n : ℝ) * (2 * Real.pi) = w.im - (Real.pi + φ) := by linarith
      have h3 : -1 < (n : ℝ) ∧ (n : ℝ) < 1 := by
        constructor <;> nlinarith
      have : -1 < n ∧ n < 1 := ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
      omega
    rw [hn0] at hn; simpa using hn
  have hderiv : deriv E p = cexp p := by
    have : HasDerivAt E (cexp p) p := by
      simpa [hE] using (hasDerivAt_exp p).add_const (cexp (φ * I))
    exact this.deriv
  -- the residue identity on each rectangle
  have hrect : ∀ R : ℝ, 0 < R → rectInt f ⟨-R, 0⟩ ⟨R, 2 * Real.pi⟩ =
      2 * Real.pi * I * (cexp (c * p) / cexp p) := by
    intro R hR
    set za : ℂ := ⟨-R, 0⟩
    set zb : ℂ := ⟨R, 2 * Real.pi⟩
    have h1 : za.re < p.re := by simp [za, hp]; linarith
    have h2 : p.re < zb.re := by simp [zb, hp]; linarith
    have h3 : za.im < p.im := by simp [za, hp]; linarith
    have h4 : p.im < zb.im := by simp [zb, hp]; linarith
    have hrim : ∀ u ∈ Rct za zb, 0 ≤ u.im ∧ u.im ≤ 2 * Real.pi := fun u hu => by
      have := hu.2; simp only [mem_preimage, za, zb] at this
      rw [uIcc_of_le (by linarith)] at this; exact this
    have hds : DifferentiableOn ℂ (dslope E p) univ :=
      (Complex.differentiableOn_dslope univ_mem).2 (by simp only [hE]; fun_prop)
    have hdsne : ∀ u ∈ Rct za zb, dslope E p u ≠ 0 := fun u hu => by
      by_cases hu' : u = p
      · rw [hu', dslope_same, hderiv]; exact exp_ne_zero _
      · rw [dslope_of_ne _ hu', slope_def_field, hEp, sub_zero]
        exact div_ne_zero (fun h => hu' (hzero u (hrim u hu).1 (hrim u hu).2 h)) (sub_ne_zero.2 hu')
    set h : ℂ → ℂ := fun w => cexp (c * w) / dslope E p w
    have hhd : DifferentiableOn ℂ h (Rct za zb) :=
      ((by fun_prop : Differentiable ℂ fun w : ℂ => cexp (c * w)).differentiableOn).div
        (hds.mono (subset_univ _)) hdsne
    have hpole := rectInt_pole h1 h2 h3 h4 hhd
    have hhp : h p = cexp (c * p) / cexp p := by
      simp only [h]; rw [dslope_same, hderiv]
    have hcongr : rectInt f za zb = rectInt (fun u => h u / (u - p)) za zb := by
      have hc : ContinuousOn (fun u => h u / (u - p)) (Rct za zb \ {p}) :=
        (hhd.continuousOn.mono diff_subset).div (by fun_prop) fun u hu => sub_ne_zero.2 hu.2
      rw [rectInt_add (g₁ := fun u => h u / (u - p)) (g₂ := fun _ => 0) h3 h4 h1 h2 hc
        continuousOn_const]
      · simp [rectInt]
      · intro u hu hne
        simp only [add_zero, h, hf]
        have hEu : E u ≠ 0 := fun h0 => hne (hzero u (hrim u hu).1 (hrim u hu).2 h0)
        rw [dslope_of_ne _ hne, slope_def_field, hEp, sub_zero]
        simp only [hE] at hEu ⊢
        field_simp [sub_ne_zero.2 hne]
    rw [hcongr, hpole, hhp]
  set K := Real.exp (2 * Real.pi * |c.im|)
  -- bound for `|e^{c(x+iy)}|` with `0 ≤ y ≤ 2π`
  have hnum : ∀ x y : ℝ, y ∈ uIoc 0 (2 * Real.pi) →
      ‖cexp (c * ((x : ℂ) + y * I))‖ ≤ K * Real.exp (c.re * x) := by
    intro x y hy
    rw [uIoc_of_le (by positivity)] at hy
    rw [norm_cexp_cw, ← Real.exp_add]
    apply Real.exp_le_exp.2
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    have : -(c.im * y) ≤ |c.im| * (2 * Real.pi) := by
      have h1 : -(c.im * y) ≤ |c.im * y| := neg_le_abs _
      rw [abs_mul, abs_of_pos hy.1] at h1
      nlinarith [abs_nonneg c.im, hy.2]
    linarith
  have hVR : Tendsto (fun R : ℝ => I * ∫ y in (0:ℝ)..(2 * Real.pi), f (R + y * I)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun R : ℝ => 2 * Real.pi * (2 * K * Real.exp ((c.re - 1) * R))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (show c.re - 1 < 0 by linarith))).const_mul (2 * Real.pi * (2 * K))
      simp only [mul_zero] at this
      refine this.congr fun R => ?_
      simp only [Function.comp_apply, id]; ring
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    rw [norm_mul, norm_I, one_mul]
    have hb : ∀ y ∈ uIoc (0:ℝ) (2 * Real.pi), ‖f (R + y * I)‖ ≤ 2 * K * Real.exp ((c.re - 1) * R) := by
      intro y hy
      simp only [hf]
      have hR2 : 2 ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
      have hd : Real.exp R / 2 ≤ ‖cexp ((R : ℂ) + y * I) + cexp (φ * I)‖ := by
        have h1 : ‖cexp ((R : ℂ) + y * I)‖ = Real.exp R := by rw [norm_exp]; simp
        have h2 : ‖cexp ((φ : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I φ
        have := norm_sub_le (cexp ((R : ℂ) + y * I) + cexp (φ * I)) (cexp (φ * I))
        rw [add_sub_cancel_right, h1, h2] at this
        linarith
      rw [norm_div]
      calc ‖cexp (c * ((R : ℂ) + y * I))‖ / ‖cexp ((R : ℂ) + y * I) + cexp (φ * I)‖
          ≤ K * Real.exp (c.re * R) / (Real.exp R / 2) :=
            div_le_div₀ (by positivity) (hnum R y hy) (by positivity) hd
        _ = 2 * K * Real.exp ((c.re - 1) * R) := by
            rw [show (c.re - 1) * R = c.re * R - R by ring, Real.exp_sub]; field_simp
    refine (norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
    rw [sub_zero, abs_of_pos (by positivity)]; ring
  have hVL : Tendsto (fun R : ℝ => I * ∫ y in (0:ℝ)..(2 * Real.pi), f (((-R : ℝ) : ℂ) + y * I)) atTop
      (𝓝 0) := by
    have hlim : Tendsto (fun R : ℝ => 2 * Real.pi * (2 * K * Real.exp (-(c.re * R)))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (show -c.re < 0 by linarith))).const_mul (2 * Real.pi * (2 * K))
      simp only [mul_zero] at this
      refine this.congr fun R => ?_
      simp only [Function.comp_apply, id]; ring_nf
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    rw [norm_mul, norm_I, one_mul]
    have hb : ∀ y ∈ uIoc (0:ℝ) (2 * Real.pi), ‖f (((-R : ℝ) : ℂ) + y * I)‖ ≤
        2 * K * Real.exp (-(c.re * R)) := by
      intro y hy
      simp only [hf]
      have hR2 : Real.exp (-R) ≤ 1 / 2 := by
        have := Real.add_one_le_exp R
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos R) (by norm_num)]; linarith
      have hd : 1 / 2 ≤ ‖cexp (((-R : ℝ) : ℂ) + y * I) + cexp (φ * I)‖ := by
        have h1 : ‖cexp (((-R : ℝ) : ℂ) + y * I)‖ = Real.exp (-R) := by rw [norm_exp]; simp
        have h2 : ‖cexp ((φ : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I φ
        have := norm_sub_le (cexp (((-R : ℝ) : ℂ) + y * I) + cexp (φ * I)) (cexp (((-R : ℝ) : ℂ) + y * I))
        rw [add_sub_cancel_left, h1, h2] at this
        linarith
      rw [norm_div]
      calc ‖cexp (c * (((-R : ℝ) : ℂ) + y * I))‖ / ‖cexp (((-R : ℝ) : ℂ) + y * I) + cexp (φ * I)‖
          ≤ K * Real.exp (c.re * (-R)) / (1 / 2) :=
            div_le_div₀ (by positivity) (hnum (-R) y hy) (by norm_num) hd
        _ = 2 * K * Real.exp (-(c.re * R)) := by ring_nf
    refine (norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
    rw [sub_zero, abs_of_pos (by positivity)]; ring
  have hB := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hshift : ∀ x : ℝ, f ((x : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I) = cexp (2 * Real.pi * I * c) * f x := by
    intro x
    simp only [hf]
    rw [show c * ((x : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I) = c * x + 2 * Real.pi * I * c by push_cast; ring,
      exp_add, exp_add, show ((2 * Real.pi : ℝ) : ℂ) * I = 2 * Real.pi * I by push_cast; ring,
      exp_two_pi_mul_I, mul_one]
    ring
  have hlimit : Tendsto (fun R : ℝ => (1 - cexp (2 * Real.pi * I * c)) * (∫ x in (-R)..R, f x) +
      (I * ∫ y in (0:ℝ)..(2 * Real.pi), f (R + y * I)) -
      (I * ∫ y in (0:ℝ)..(2 * Real.pi), f (((-R : ℝ) : ℂ) + y * I))) atTop
      (𝓝 ((1 - cexp (2 * Real.pi * I * c)) * (∫ x : ℝ, f x) + 0 - 0)) :=
    ((hB.const_mul _).add hVR).sub hVL
  have hev : ∀ᶠ R : ℝ in atTop, (1 - cexp (2 * Real.pi * I * c)) * (∫ x in (-R)..R, f x) +
      (I * ∫ y in (0:ℝ)..(2 * Real.pi), f (R + y * I)) -
      (I * ∫ y in (0:ℝ)..(2 * Real.pi), f (((-R : ℝ) : ℂ) + y * I)) =
      2 * Real.pi * I * (cexp (c * p) / cexp p) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    have h := hrect R hR
    unfold rectInt at h
    simp only [smul_eq_mul, ofReal_zero, zero_mul, add_zero] at h
    simp_rw [hshift] at h
    rw [intervalIntegral.integral_const_mul] at h
    linear_combination h
  have hfin := tendsto_nhds_unique (hlimit.congr' hev) tendsto_const_nhds
  rw [add_zero, sub_zero] at hfin
  have hne : 1 - cexp (2 * Real.pi * I * c) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (sub_eq_zero.1 h).symm
    have him := congrArg Complex.im hn
    simp at him
    have : c.re = n :=
      mul_left_cancel₀ (show (2 * Real.pi) ≠ 0 by positivity) (by linarith [him])
    have h0 : (0:ℤ) < n := by exact_mod_cast (this ▸ hc0)
    have h1 : n < (1:ℤ) := by exact_mod_cast (this ▸ hc1)
    omega
  rw [eq_div_iff hne, mul_comm]
  rw [hfin]
  have : cexp (c * p) / cexp p = cexp (I * (c - 1) * (Real.pi + φ)) := by
    rw [← exp_sub]; congr 1; simp only [hp]; push_cast; ring
  rw [this]

end InverseProblemsLean.Hankel
