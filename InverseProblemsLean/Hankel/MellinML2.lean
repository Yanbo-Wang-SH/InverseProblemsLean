import InverseProblemsLean.Hankel.MellinML

/-! # The Mellin transform of `E_α(-v)`: assembly

`∫_ℝ e^{sx} E_α(-e^x) dx = Γ(s)Γ(1-s)/Γ(1-αs)` for `0 < α < 1`, `0 < Re s < 1`. -/

open Complex MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Hankel

variable {α : ℝ}

/-- `D(y) = y² + 2y cos θ + 1 ≥ ((1 + cos θ)/2)(1 + y)` for `y ≥ 0`. -/
lemma D_ge {θ y : ℝ} (hy : 0 ≤ y) :
    (1 + Real.cos θ) / 2 * (1 + y) ≤ y ^ 2 + 2 * y * Real.cos θ + 1 := by
  have hc1 := Real.cos_le_one θ
  have hc2 := Real.neg_one_le_cos θ
  nlinarith [sq_nonneg (y - 1), mul_nonneg hy (sub_nonneg.2 hc1)]

/-- The outer majorant `σ ↦ K(σ) σ^{-αr}` is integrable on `(0,∞)` (`0 < r < 1`). -/
lemma integrableOn_Kp_rpow (hα0 : 0 < α) (hα1 : α < 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn (fun σ : ℝ => Kp α σ * σ ^ (-(α * r))) (Ioi 0) := by
  set θ := α * Real.pi
  have hpi := Real.pi_pos
  have hθπ : θ < Real.pi := by simp only [θ]; nlinarith
  have hm : 0 < (1 + Real.cos θ) / 2 := by
    have := one_add_cos_pos (φ := θ) (by rw [abs_of_pos (by positivity)]; exact hθπ); linarith
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hθπ.le
  set C := Real.sin θ / Real.pi / ((1 + Real.cos θ) / 2)
  rw [← integrable_comp_exp]
  have h1 := ((integrable_exp_div_one_add (a := 1 - r) (by linarith) (by linarith)).comp_mul_left'
    hα0.ne').const_mul C
  refine h1.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((Real.continuous_exp.measurable).smul ((measurable_Kp.comp Real.continuous_exp.measurable).mul
      ((Real.continuous_exp.measurable).pow_const _))).aestronglyMeasurable
  · simp only [smul_eq_mul, Kp, Dt]
    have e1 : Real.exp x ^ (α - 1) = Real.exp (α * x) / Real.exp x := by
      rw [← Real.exp_mul, ← Real.exp_sub]; ring_nf
    have e2 : Real.exp x ^ α = Real.exp (α * x) := by rw [← Real.exp_mul]; ring_nf
    have e3 : Real.exp x ^ (-(α * r)) = Real.exp (-(α * r * x)) := by rw [← Real.exp_mul]; ring_nf
    rw [e1, e2, e3]
    have hD := D_ge (θ := θ) (Real.exp_pos (α * x)).le
    have hDpos : 0 < Real.exp (α * x) ^ 2 + 2 * Real.exp (α * x) * Real.cos θ + 1 :=
      lt_of_lt_of_le (by have := Real.exp_pos (α * x); positivity) hD
    have hx := Real.exp_pos x
    have hA := Real.exp_pos (α * x)
    have hB := Real.exp_pos (α * r * x)
    simp only [C, mul_one, one_pow]
    rw [show (1 - r) * (α * x) = α * x - α * r * x by ring, Real.exp_sub, Real.exp_neg]
    simp only [θ] at hD hDpos hm hsin ⊢
    generalize Real.exp x = X at *
    generalize Real.exp (α * x) = A at *
    generalize Real.exp (α * r * x) = B at *
    generalize Real.sin (α * Real.pi) = S at *
    generalize Real.cos (α * Real.pi) = c at *
    have e1 : X * (S / Real.pi * (A / X) / (A ^ 2 + 2 * A * c + 1) * B⁻¹) =
        S * A / (Real.pi * B) * (1 / (A ^ 2 + 2 * A * c + 1)) := by field_simp
    have e2 : S / Real.pi / ((1 + c) / 2) * (A / B / (1 + A)) =
        S * A / (Real.pi * B) * (1 / ((1 + c) / 2 * (1 + A))) := by field_simp
    rw [e1, e2, Real.norm_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg hsin hA.le) (by positivity))
      (one_div_nonneg.2 hDpos.le))]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hD)
      (div_nonneg (mul_nonneg hsin hA.le) (by positivity))

/-- `∫_ℝ e^{sx} E_α(-e^x) dx = α Γ(αs) ∫_ℝ e^x K(e^x) e^{-αsx} dx` (Pollard + Fubini). -/
theorem mellin_one_K (hα0 : 0 < α) (hα1 : α < 1) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ∫ x : ℝ, cexp (s * x) * InverseProblemsLean.Fractional.mittagLeffler α 1 (-((Real.exp x : ℝ) : ℂ)) =
      α * Gamma (α * s) *
        ∫ x : ℝ, ((Real.exp x * Kp α (Real.exp x) : ℝ) : ℂ) * cexp (-(α * s) * x) := by
  set F : ℝ → ℝ → ℂ := fun x σ =>
    cexp (s * x) * ((Real.exp (-(σ * Real.exp (x / α))) * Kp α σ : ℝ) : ℂ) with hF
  -- Pollard inside
  have hP : ∀ x : ℝ, cexp (s * x) * InverseProblemsLean.Fractional.mittagLeffler α 1 (-((Real.exp x : ℝ) : ℂ)) =
      ∫ σ in Ioi (0:ℝ), F x σ := by
    intro x
    have h := pollard hα0 hα1 (Real.exp_pos (x / α))
    rw [← Real.exp_mul, div_mul_cancel₀ _ hα0.ne'] at h
    rw [h, ← integral_complex_ofReal, ← MeasureTheory.integral_const_mul]
  simp_rw [hP]
  -- Fubini
  have hmeas : AEStronglyMeasurable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    apply Measurable.aestronglyMeasurable
    have h1 : Measurable fun p : ℝ × ℝ => cexp (s * p.1) := by fun_prop
    have h2 : Measurable fun p : ℝ × ℝ => Real.exp (-(p.2 * Real.exp (p.1 / α))) := by fun_prop
    exact h1.mul (Complex.measurable_ofReal.comp (h2.mul (measurable_Kp.comp measurable_snd)))
  have hnorm : ∀ x σ : ℝ, 0 < σ → ‖F x σ‖ =
      Real.exp (s.re * x) * Real.exp (-(σ * Real.exp (x / α))) * Kp α σ := by
    intro x σ hσ
    simp only [hF]
    rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (Kp_nonneg hα0 hα1 hσ).le)]
    simp [mul_re]; ring
  have hint : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff' hmeas]
    constructor
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun σ hσ => ?_
      have hσ0 : (0:ℝ) < σ := hσ
      refine ((integrable_inner_real hα0 hs0 hσ0).mul_const (Kp α σ)).mono'
        (Continuous.aestronglyMeasurable (by
          have : Continuous fun x : ℝ =>
              cexp (s * x) * ((Real.exp (-(σ * Real.exp (x / α))) * Kp α σ : ℝ) : ℂ) := by fun_prop
          exact this))
        (Eventually.of_forall fun x => le_of_eq ?_)
      exact hnorm x σ hσ0
    · have h := (integrableOn_Kp_rpow hα0 hα1 hs0 hs1).const_mul (α * Real.Gamma (α * s.re))
      refine Integrable.congr h ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
      have hσ0 : (0:ℝ) < σ := hσ
      simp only [Function.uncurry_apply_pair]
      rw [integral_congr_ae (Eventually.of_forall fun x => hnorm x σ hσ0),
        MeasureTheory.integral_mul_const, integral_inner_real hα0 hs0 hσ0]
      ring
  have hswap := integral_integral_swap (f := F) hint
  rw [hswap]
  -- inner integral
  have hin : ∀ σ ∈ Ioi (0:ℝ), ∫ x : ℝ, F x σ =
      α * Gamma (α * s) * (((Kp α σ : ℝ) : ℂ) * (1 / (σ : ℂ)) ^ (α * s)) := by
    intro σ hσ
    have hσ0 : (0:ℝ) < σ := hσ
    simp only [hF]
    have : ∀ x : ℝ, cexp (s * x) * ((Real.exp (-(σ * Real.exp (x / α))) * Kp α σ : ℝ) : ℂ) =
        cexp (s * x) * ((Real.exp (-(σ * Real.exp (x / α))) : ℝ) : ℂ) * ((Kp α σ : ℝ) : ℂ) := by
      intro x; push_cast; ring
    simp_rw [this]
    rw [MeasureTheory.integral_mul_const, integral_inner hα0 hs0 hσ0]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hin, MeasureTheory.integral_const_mul]
  congr 1
  rw [← integral_comp_exp]
  congr 1; funext x
  rw [real_smul]
  have e : (1 / ((Real.exp x : ℝ) : ℂ)) ^ ((α : ℂ) * s) = cexp (-(α * s) * x) := by
    rw [show (1 / ((Real.exp x : ℝ) : ℂ)) = ((Real.exp (-x) : ℝ) : ℂ) by
      rw [Real.exp_neg]; push_cast; ring]
    rw [ofReal_exp, cpow_def_of_ne_zero (exp_ne_zero _), log_exp (by simp [Real.pi_pos])
      (by simp [Real.pi_pos.le])]
    congr 1; push_cast; ring
  rw [e]; push_cast; ring

lemma sin_ne_zero_of_re {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) : Complex.sin (Real.pi * z) ≠ 0 := by
  rw [Complex.sin_ne_zero_iff]
  intro k hk
  have := congrArg Complex.re hk
  simp at this
  have hz : z.re = k := by
    have hp := Real.pi_pos
    have : Real.pi * z.re = Real.pi * k := by linarith
    exact mul_left_cancel₀ hp.ne' this
  have h0' : (0:ℤ) < k := by exact_mod_cast (hz ▸ h0)
  have h1' : k < (1:ℤ) := by exact_mod_cast (hz ▸ h1)
  omega

lemma ratio_eq (hα0 : 0 < α) (hα1 : α < 1) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    (cexp (I * (1 - s - 1) * (Real.pi + (-(α * Real.pi)))) -
        cexp (I * (1 - s - 1) * (Real.pi + α * Real.pi))) / (1 - cexp (2 * Real.pi * I * (1 - s))) =
      Complex.sin (Real.pi * (α * s)) / Complex.sin (Real.pi * s) := by
  set u := cexp (Real.pi * s * I)
  set v := cexp (Real.pi * (α * s) * I)
  have hu : u ≠ 0 := exp_ne_zero _
  have hv : v ≠ 0 := exp_ne_zero _
  have e1 : cexp (I * (1 - s - 1) * (Real.pi + (-(α * Real.pi)))) = v * u⁻¹ := by
    rw [← exp_neg, ← exp_add]; congr 1; push_cast; ring
  have e2 : cexp (I * (1 - s - 1) * (Real.pi + α * Real.pi)) = (u * v)⁻¹ := by
    rw [← exp_add, ← exp_neg]; congr 1; push_cast; ring
  have e3 : cexp (2 * Real.pi * I * (1 - s)) = (u ^ 2)⁻¹ := by
    rw [← exp_nat_mul, ← exp_neg, show (2 * Real.pi * I * (1 - s)) = 2 * Real.pi * I +
      -(((2:ℕ) : ℂ) * (Real.pi * s * I)) by push_cast; ring, exp_add, exp_two_pi_mul_I, one_mul]
  have hS1 := sin_ne_zero_of_re hs0 hs1
  have hS2 : Complex.sin (Real.pi * (α * s)) ≠ 0 := sin_ne_zero_of_re (by simp; positivity)
    (by simp; nlinarith)
  have t1 := two_sin ((Real.pi : ℂ) * s)
  have t2 := two_sin ((Real.pi : ℂ) * (α * s))
  rw [show -((Real.pi : ℂ) * s) * I = -(Real.pi * s * I) by ring, exp_neg] at t1
  rw [show -((Real.pi : ℂ) * (α * s)) * I = -(Real.pi * (α * s) * I) by ring, exp_neg] at t2
  have hu2 : 1 - (u ^ 2)⁻¹ ≠ 0 := by
    intro h
    have : u⁻¹ - u = 0 := by
      have : u ^ 2 = 1 := by field_simp at h; linear_combination h
      field_simp; linear_combination -this
    apply hS1
    have h2 : 2 * Complex.sin (Real.pi * s) = 0 := by rw [t1, this, zero_mul]
    linear_combination h2 / 2
  rw [e1, e2, e3, div_eq_div_iff hu2 hS1]
  have h1 : Complex.sin (Real.pi * s) = (u⁻¹ - u) * I / 2 := by linear_combination t1 / 2
  have h2 : Complex.sin (Real.pi * (α * s)) = (v⁻¹ - v) * I / 2 := by linear_combination t2 / 2
  rw [h1, h2]
  field_simp
  ring

/-- **Mellin transform of `E_α(-v)`**: `∫₀^∞ v^{s-1} E_α(-v) dv = Γ(s)Γ(1-s)/Γ(1-αs)`, in logarithmic
variables. -/
theorem mellin_ML (hα0 : 0 < α) (hα1 : α < 1) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ∫ x : ℝ, cexp (s * x) * InverseProblemsLean.Fractional.mittagLeffler α 1 (-((Real.exp x : ℝ) : ℂ)) =
      Gamma s * Gamma (1 - s) / Gamma (1 - α * s) := by
  rw [mellin_one_K hα0 hα1 hs0 hs1, Ts_eq hα0 hα1 hs0 hs1, ratio_eq hα0 hα1 hs0 hs1]
  have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα0.ne'
  have hS1 := sin_ne_zero_of_re hs0 hs1
  have hS2 : Complex.sin (Real.pi * (α * s)) ≠ 0 := sin_ne_zero_of_re (by simp; positivity)
    (by simp; nlinarith)
  have hG : Gamma (1 - α * s) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; nlinarith)
  have r1 := Gamma_mul_Gamma_one_sub s
  have r2 := Gamma_mul_Gamma_one_sub (α * s)
  rw [r1, eq_div_iff hG]
  rw [eq_div_iff hS2] at r2
  generalize Complex.sin (Real.pi * s) = A at *
  generalize Complex.sin (Real.pi * (α * s)) = B at *
  field_simp
  linear_combination r2

end InverseProblemsLean.Hankel
