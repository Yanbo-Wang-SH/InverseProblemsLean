import InverseProblemsLean.Hankel.MellinML2
import InverseProblemsLean.Hankel.Sector

/-! # The Mellin transform of `E_α(-av)` for complex `a`

For `0 < α < 1`, `0 < Re s < 1`, `a ≠ 0` with `|arg a| < π - απ/2`:
`∫₀^∞ v^{s-1} E_α(-av) dv = Γ(s)Γ(1-s)/Γ(1-αs) · a^{-s}`.
In logarithmic variables the path of integration is shifted from `ℝ` to `ℝ - i arg a`
(Cauchy on long rectangles, decay from `norm_ML_sector'`). -/

open Complex MeasureTheory Set Filter Topology intervalIntegral

namespace InverseProblemsLean.Hankel

variable {α : ℝ}

/-- `|arg(-(r e^{iθ}))| = π - |θ|` for `r > 0`, `|θ| < π`. -/
lemma abs_arg_neg {r θ : ℝ} (hr : 0 < r) (hθ : |θ| < Real.pi) :
    |arg (-((r : ℂ) * cexp (θ * I)))| = Real.pi - |θ| := by
  have hθ' := abs_lt.1 hθ
  rcases lt_or_ge 0 θ with h | h
  · have e : -((r : ℂ) * cexp (θ * I)) = r * (Complex.cos ((θ - Real.pi : ℝ)) +
        Complex.sin ((θ - Real.pi : ℝ)) * I) := by
      rw [← exp_mul_I]; push_cast
      rw [sub_mul, exp_sub, exp_pi_mul_I]; field_simp
    rw [e, arg_mul_cos_add_sin_mul_I hr ⟨by linarith, by linarith⟩, abs_of_pos h,
      abs_of_neg (by linarith)]
    ring
  · have e : -((r : ℂ) * cexp (θ * I)) = r * (Complex.cos ((θ + Real.pi : ℝ)) +
        Complex.sin ((θ + Real.pi : ℝ)) * I) := by
      rw [← exp_mul_I]; push_cast
      rw [add_mul, exp_add, exp_pi_mul_I]; ring
    rw [e, arg_mul_cos_add_sin_mul_I hr ⟨by linarith, by linarith⟩, abs_of_nonpos h,
      abs_of_pos (by linarith)]
    ring

/-- **Mellin transform of `E_α(-a v)`**: `∫_ℝ e^{sx} E_α(-a e^x) dx = Γ(s)Γ(1-s)/Γ(1-αs) · a^{-s}`. -/
theorem mellin_ML_a (hα0 : 0 < α) (hα1 : α < 1) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    {a : ℂ} (ha : a ≠ 0) (harg : |arg a| < Real.pi - α * Real.pi / 2) :
    ∫ x : ℝ, cexp (s * x) * InverseProblemsLean.Fractional.mittagLeffler α 1 (-(a * ((Real.exp x : ℝ) : ℂ))) =
      Gamma s * Gamma (1 - s) / Gamma (1 - α * s) * a ^ (-s) := by
  have hpi := Real.pi_pos
  set φ := arg a
  set ρ := ‖a‖
  have hρ : 0 < ρ := norm_pos_iff.2 ha
  have hφπ : |φ| < Real.pi := by nlinarith [abs_nonneg φ]
  set δ := min (Real.pi - α * Real.pi / 2 - |φ|) (α * Real.pi)
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  obtain ⟨C, hC⟩ := norm_ML_sector' hα0 hα1 hδ0 (min_le_right _ _)
  have hC0 : 0 ≤ C := by
    have h := hC (-1) (by
      rw [arg_neg_one, abs_of_pos hpi]
      have := min_le_left (Real.pi - α * Real.pi / 2 - |φ|) (α * Real.pi)
      linarith [abs_nonneg φ])
    have := norm_nonneg (InverseProblemsLean.Fractional.mittagLeffler α 1 (-1))
    have hp : 0 < 1 + ‖(-1 : ℂ)‖ := by positivity
    rw [le_div_iff₀ hp] at h
    nlinarith
  set K := C * Real.exp (|s.im| * |φ|)
  set f : ℂ → ℂ := fun w => cexp (s * w) * InverseProblemsLean.Fractional.mittagLeffler α 1 (-(a * cexp w))
    with hf
  have hfd : Differentiable ℂ f := by
    simp only [hf]
    exact (by fun_prop : Differentiable ℂ fun w : ℂ => cexp (s * w)).mul
      ((InverseProblemsLean.Fractional.differentiable_mittagLeffler hα0 one_pos).comp (by fun_prop))
  have ha_eq : a = ρ * cexp (φ * I) := (norm_mul_exp_arg_mul_I a).symm
  -- the key bound
  have hb : ∀ x y : ℝ, |φ + y| ≤ |φ| → |y| ≤ |φ| →
      ‖f (x + y * I)‖ ≤ K * (Real.exp (s.re * x) / (1 + ρ * Real.exp x)) := by
    intro x y h1 h2
    simp only [hf]
    have hz : -(a * cexp ((x : ℂ) + y * I)) = -(((ρ * Real.exp x : ℝ) : ℂ) * cexp (((φ + y : ℝ) : ℂ) * I)) := by
      rw [ha_eq, exp_add, ← ofReal_exp]; push_cast
      rw [show ((φ : ℂ) + y) * I = φ * I + y * I by ring, exp_add]; ring
    have hrx : 0 < ρ * Real.exp x := by positivity
    have harg' : α * Real.pi / 2 + δ ≤ |arg (-(a * cexp ((x : ℂ) + y * I)))| := by
      rw [hz, abs_arg_neg hrx (lt_of_le_of_lt h1 hφπ)]
      have := min_le_left (Real.pi - α * Real.pi / 2 - |φ|) (α * Real.pi)
      linarith
    have hE := hC _ harg'
    have hnz : ‖-(a * cexp ((x : ℂ) + y * I))‖ = ρ * Real.exp x := by
      rw [hz, norm_neg, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos hrx]
    rw [hnz] at hE
    rw [norm_mul, norm_cexp_cw]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    have hexp : Real.exp (s.re * x - s.im * y) ≤ Real.exp (s.re * x) * Real.exp (|s.im| * |φ|) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      have : -(s.im * y) ≤ |s.im| * |φ| := by
        calc -(s.im * y) ≤ |s.im * y| := neg_le_abs _
          _ = |s.im| * |y| := abs_mul _ _
          _ ≤ |s.im| * |φ| := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      linarith
    calc Real.exp (s.re * x - s.im * y) * ‖InverseProblemsLean.Fractional.mittagLeffler α 1
          (-(a * cexp ((x : ℂ) + y * I)))‖
        ≤ (Real.exp (s.re * x) * Real.exp (|s.im| * |φ|)) * (C / (1 + ρ * Real.exp x)) :=
          mul_le_mul hexp hE (norm_nonneg _) (by positivity)
      _ = K * (Real.exp (s.re * x) / (1 + ρ * Real.exp x)) := by simp only [K]; ring
  -- integrability on horizontal lines
  set m := min 1 ρ
  have hm : 0 < m := lt_min one_pos hρ
  have hline : ∀ y : ℝ, |φ + y| ≤ |φ| → |y| ≤ |φ| → Integrable fun x : ℝ => f (x + y * I) := by
    intro y h1 h2
    refine ((integrable_exp_div_one_add hs0 hs1).const_mul (K / m)).mono'
      (Continuous.aestronglyMeasurable (hfd.continuous.comp (by fun_prop)))
      (Eventually.of_forall fun x => (hb x y h1 h2).trans ?_)
    have h1' : m * (1 + Real.exp x) ≤ 1 + ρ * Real.exp x := by
      have := min_le_left 1 ρ; have := min_le_right 1 ρ
      nlinarith [Real.exp_pos x]
    rw [show K / m * (Real.exp (s.re * x) / (1 + Real.exp x)) =
      K * (Real.exp (s.re * x) / (m * (1 + Real.exp x))) by field_simp]
    have hK : 0 ≤ K := by positivity
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) h1') hK
  have hmem : ∀ y ∈ uIoc (-φ) 0, |φ + y| ≤ |φ| ∧ |y| ≤ |φ| := by
    intro y hy
    have hy' := uIoc_subset_uIcc hy
    rcases le_total 0 φ with h | h
    · rw [uIcc_of_le (by linarith)] at hy'
      rw [abs_of_nonneg h, abs_of_nonneg (by linarith [hy'.1]), abs_of_nonpos hy'.2]
      constructor <;> linarith [hy'.1, hy'.2]
    · rw [uIcc_of_ge (by linarith)] at hy'
      rw [abs_of_nonpos h, abs_of_nonpos (by linarith [hy'.2]), abs_of_nonneg hy'.1]
      constructor <;> linarith [hy'.1, hy'.2]
  have hK : 0 ≤ K := by positivity
  have hVR : Tendsto (fun R : ℝ => I * ∫ y in (-φ)..0, f (R + y * I)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun R : ℝ => |φ| * (K / ρ) * Real.exp ((s.re - 1) * R)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (show s.re - 1 < 0 by linarith))).const_mul (|φ| * (K / ρ))
      simpa using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards with R
    rw [norm_mul, norm_I, one_mul]
    refine (norm_integral_le_of_norm_le_const (C := K / ρ * Real.exp ((s.re - 1) * R))
      fun y hy => ?_).trans (le_of_eq ?_)
    · obtain ⟨h1, h2⟩ := hmem y hy
      refine (hb R y h1 h2).trans ?_
      rw [show (s.re - 1) * R = s.re * R - R by ring, Real.exp_sub]
      have hR := Real.exp_pos R
      have : Real.exp (s.re * R) / (1 + ρ * Real.exp R) ≤ Real.exp (s.re * R) / (ρ * Real.exp R) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      calc K * (Real.exp (s.re * R) / (1 + ρ * Real.exp R))
          ≤ K * (Real.exp (s.re * R) / (ρ * Real.exp R)) := mul_le_mul_of_nonneg_left this hK
        _ = K / ρ * (Real.exp (s.re * R) / Real.exp R) := by field_simp
    · rw [show (0:ℝ) - -φ = φ by ring]; ring
  have hVL : Tendsto (fun R : ℝ => I * ∫ y in (-φ)..0, f (((-R : ℝ) : ℂ) + y * I)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun R : ℝ => |φ| * K * Real.exp (-(s.re * R))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (show -s.re < 0 by linarith))).const_mul (|φ| * K)
      simp only [mul_zero] at this
      refine this.congr fun R => ?_
      simp only [Function.comp_apply, id]; ring_nf
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards with R
    rw [norm_mul, norm_I, one_mul]
    refine (norm_integral_le_of_norm_le_const (C := K * Real.exp (-(s.re * R)))
      fun y hy => ?_).trans (le_of_eq ?_)
    · obtain ⟨h1, h2⟩ := hmem y hy
      refine (hb (-R) y h1 h2).trans ?_
      have : Real.exp (s.re * -R) / (1 + ρ * Real.exp (-R)) ≤ Real.exp (-(s.re * R)) := by
        rw [div_le_iff₀ (by positivity), show s.re * -R = -(s.re * R) by ring]
        nlinarith [Real.exp_pos (-(s.re * R)), Real.exp_pos (-R), mul_pos hρ (Real.exp_pos (-R))]
      exact mul_le_mul_of_nonneg_left this hK
    · rw [show (0:ℝ) - -φ = φ by ring]; ring
  -- the shift
  have hshift : ∫ x : ℝ, f (x + ((-φ : ℝ) : ℂ) * I) = ∫ x : ℝ, f x := by
    have hi1 := hline (-φ) (by simp) (by rw [abs_neg])
    have hi0 := hline 0 (by simp) (by simp)
    simp only [ofReal_zero, zero_mul, add_zero] at hi0
    have hB1 := intervalIntegral_tendsto_integral hi1 tendsto_neg_atTop_atBot tendsto_id
    have hB0 := intervalIntegral_tendsto_integral hi0 tendsto_neg_atTop_atBot tendsto_id
    have hlimit := ((hB1.sub hB0).add hVR).sub hVL
    have hev : ∀ᶠ R : ℝ in atTop, (∫ x in (-R)..R, f (x + ((-φ : ℝ) : ℂ) * I)) -
        (∫ x in (-R)..R, f x) + (I * ∫ y in (-φ)..0, f (R + y * I)) -
        (I * ∫ y in (-φ)..0, f (((-R : ℝ) : ℂ) + y * I)) = 0 := by
      filter_upwards with R
      have h := integral_boundary_rect_eq_zero_of_differentiableOn f ⟨-R, -φ⟩ ⟨R, 0⟩
        hfd.differentiableOn
      simp only [smul_eq_mul, ofReal_zero, zero_mul, add_zero] at h
      linear_combination h
    have := tendsto_nhds_unique (hlimit.congr' hev) tendsto_const_nhds
    rw [add_zero, sub_zero] at this
    linear_combination this
  -- assemble
  have hreal : ∀ x : ℝ, f (x + ((-φ : ℝ) : ℂ) * I) = cexp (-(s * φ * I)) *
      (cexp (s * x) * InverseProblemsLean.Fractional.mittagLeffler α 1
        (-((Real.exp (x + Real.log ρ) : ℝ) : ℂ))) := by
    intro x
    simp only [hf]
    have e : a * cexp ((x : ℂ) + ((-φ : ℝ) : ℂ) * I) = ((Real.exp (x + Real.log ρ) : ℝ) : ℂ) := by
      rw [ha_eq, Real.exp_add, Real.exp_log hρ, exp_add]; push_cast
      rw [mul_comm (cexp (↑x)), mul_assoc, ← mul_assoc (cexp _), ← exp_add,
        show (φ : ℂ) * I + -↑φ * I = 0 by ring, exp_zero, ← ofReal_exp]; ring
    rw [e, show s * ((x : ℂ) + ((-φ : ℝ) : ℂ) * I) = -(s * φ * I) + s * x by push_cast; ring,
      exp_add]
    ring
  have htr : ∫ x : ℝ, cexp (s * x) * InverseProblemsLean.Fractional.mittagLeffler α 1
      (-((Real.exp (x + Real.log ρ) : ℝ) : ℂ)) =
      cexp (-(s * Real.log ρ)) * (Gamma s * Gamma (1 - s) / Gamma (1 - α * s)) := by
    have hg : ∀ x : ℝ, cexp (s * x) * InverseProblemsLean.Fractional.mittagLeffler α 1
        (-((Real.exp (x + Real.log ρ) : ℝ) : ℂ)) =
        (fun u : ℝ => cexp (-(s * Real.log ρ)) * (cexp (s * u) *
          InverseProblemsLean.Fractional.mittagLeffler α 1 (-((Real.exp u : ℝ) : ℂ)))) (x + Real.log ρ) := by
      intro x
      simp only
      rw [show s * ((x + Real.log ρ : ℝ) : ℂ) = s * Real.log ρ + s * x by push_cast; ring, exp_add,
        ← mul_assoc, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    simp_rw [hg]
    rw [integral_add_right_eq_self (fun u : ℝ => cexp (-(s * Real.log ρ)) * (cexp (s * u) *
      InverseProblemsLean.Fractional.mittagLeffler α 1 (-((Real.exp u : ℝ) : ℂ)))) (Real.log ρ),
      MeasureTheory.integral_const_mul, mellin_ML hα0 hα1 hs0 hs1]
  have hfx : ∀ x : ℝ, f x = cexp (s * x) *
      InverseProblemsLean.Fractional.mittagLeffler α 1 (-(a * ((Real.exp x : ℝ) : ℂ))) := by
    intro x; simp only [hf, ofReal_exp]
  simp_rw [← hfx]
  rw [← hshift]
  simp_rw [hreal]
  rw [MeasureTheory.integral_const_mul, htr]
  rw [cpow_def_of_ne_zero ha]
  have hlog : log a = (Real.log ρ : ℂ) + φ * I := by
    apply Complex.ext <;> simp [log_re, log_im, ρ, φ]
  rw [hlog, ← mul_assoc, mul_comm, ← exp_add]
  congr 2
  ring


end InverseProblemsLean.Hankel
