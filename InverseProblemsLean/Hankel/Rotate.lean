import InverseProblemsLean.Hankel.ML

/-! # Rotating the rays of the Hankel contour

On a half strip `{Re w ≥ b, θ₁ ≤ Im w ≤ θ₂}` where `f` is holomorphic and decays as
`Re w → ∞`, the integrals along the two horizontal rays differ by the vertical segment. -/

open Complex MeasureTheory Set Filter Topology intervalIntegral

namespace InverseProblemsLean.Hankel

theorem rotate_rays {f : ℂ → ℂ} {b θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) {G : ℝ → ℝ}
    (hd : ∀ R, b ≤ R → DifferentiableOn ℂ f (Rct ⟨b, θ₁⟩ ⟨R, θ₂⟩))
    (hG : IntegrableOn G (Ioi b)) (hG0 : Tendsto G atTop (𝓝 0))
    (hb : ∀ x : ℝ, b ≤ x → ∀ y ∈ Icc θ₁ θ₂, ‖f (x + y * I)‖ ≤ G x)
    (hc : ContinuousOn f {w | b ≤ w.re ∧ θ₁ ≤ w.im ∧ w.im ≤ θ₂}) :
    (∫ x in Ioi b, f (x + θ₁ * I)) - (∫ x in Ioi b, f (x + θ₂ * I)) -
      I * ∫ y in θ₁..θ₂, f (b + y * I) = 0 := by
  have hmem : ∀ x : ℝ, b ≤ x → ∀ y ∈ Icc θ₁ θ₂,
      (x : ℂ) + y * I ∈ {w : ℂ | b ≤ w.re ∧ θ₁ ≤ w.im ∧ w.im ≤ θ₂} := fun x hx y hy => by
    simp only [mem_setOf_eq, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨hx, hy.1, hy.2⟩
  have hray : ∀ y ∈ Icc θ₁ θ₂, IntegrableOn (fun x : ℝ => f (x + y * I)) (Ioi b) := fun y hy => by
    refine hG.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => hb x (le_of_lt hx) y hy)
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact hc.comp (by fun_prop) fun x hx => hmem x (le_of_lt hx) y hy
  have hT1 := intervalIntegral_tendsto_integral_Ioi b (hray θ₁ ⟨le_rfl, hθ⟩) tendsto_id
  have hT2 := intervalIntegral_tendsto_integral_Ioi b (hray θ₂ ⟨hθ, le_rfl⟩) tendsto_id
  have hV : Tendsto (fun R : ℝ => I * ∫ y in θ₁..θ₂, f (R + y * I)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun R => (θ₂ - θ₁) * G R) atTop (𝓝 0) := by
      simpa using hG0.const_mul (θ₂ - θ₁)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop b] with R hR
    rw [norm_mul, norm_I, one_mul]
    refine (norm_integral_le_of_norm_le_const fun y hy => hb R hR y ?_).trans (le_of_eq ?_)
    · rw [uIoc_of_le hθ] at hy; exact ⟨le_of_lt hy.1, hy.2⟩
    · rw [abs_of_nonneg (by linarith)]; ring
  have hlimit := ((hT1.sub hT2).add hV).sub
    (tendsto_const_nhds (x := I * ∫ y in θ₁..θ₂, f (b + y * I)))
  have hzero : ∀ᶠ R in atTop, (∫ x in b..R, f (x + θ₁ * I)) - (∫ x in b..R, f (x + θ₂ * I)) +
      I * (∫ y in θ₁..θ₂, f (R + y * I)) - I * (∫ y in θ₁..θ₂, f (b + y * I)) = 0 := by
    filter_upwards [eventually_ge_atTop b] with R hR
    have := integral_boundary_rect_eq_zero_of_differentiableOn f ⟨b, θ₁⟩ ⟨R, θ₂⟩ (hd R hR)
    simpa [smul_eq_mul] using this
  have := tendsto_nhds_unique (hlimit.congr' hzero) tendsto_const_nhds
  rw [add_zero] at this
  exact this

/-- The Hankel integral with rays at height `±θ`. -/
noncomputable def HIntθ (f : ℂ → ℂ) (θ a : ℝ) : ℂ :=
  -(∫ v in Ioi a, f (v + ((-θ : ℝ) : ℂ) * I)) + I * (∫ y in (-θ)..θ, f (a + y * I)) +
    ∫ v in Ioi a, f (v + (θ : ℂ) * I)

section rot

variable {α : ℝ} {z : ℂ}

lemma den_ne_of_re (hα : 0 < α) {b : ℝ} (hz : ‖z‖ < Real.exp (α * b)) {w : ℂ} (hw : b ≤ w.re) :
    cexp (α * w) - z ≠ 0 := by
  intro h
  have : ‖cexp (α * w)‖ = ‖z‖ := by rw [sub_eq_zero.1 h]
  rw [norm_exp] at this
  have h2 : ((α : ℂ) * w).re = α * w.re := by simp
  rw [h2] at this
  have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hw hα.le)
  linarith

lemma differentiableOn_Phi {S : Set ℂ} (hS : ∀ w ∈ S, cexp (α * w) - z ≠ 0) :
    DifferentiableOn ℂ (Phi α z) S := by
  have h1 : Differentiable ℂ fun w : ℂ => cexp (cexp w) * cexp ((α : ℂ) * w) := by fun_prop
  have h2 : Differentiable ℂ fun w : ℂ => cexp ((α : ℂ) * w) - z := by fun_prop
  intro w hw
  unfold Phi
  exact ((h1 w).div (h2 w) (hS w hw)).differentiableWithinAt

lemma den_lower_re (hα : 0 < α) {b : ℝ} (hz : ‖z‖ < Real.exp (α * b)) {w : ℂ} (hw : b ≤ w.re) :
    Real.exp (α * w.re) - ‖z‖ ≤ ‖cexp (α * w) - z‖ := by
  have h := norm_sub_norm_le (cexp (α * w)) z
  rw [norm_exp] at h
  have h2 : ((α : ℂ) * w).re = α * w.re := by simp
  rwa [h2] at h

/-- `HIntPhi` equals the contour with rays at `±θ` (for `π/2 < θ ≤ π`, large `b`). -/
theorem HIntPhi_eq_HIntθ (hα : 0 < α) {b θ : ℝ} (hz : ‖z‖ < Real.exp (α * b))
    (hθ1 : Real.pi / 2 < θ) (hθ2 : θ ≤ Real.pi) :
    HIntPhi α z b = HIntθ (Phi α z) θ b := by
  set κ := -Real.cos θ
  have hκ : 0 < κ := by
    simp only [κ]
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hθ2 hθ1
    rw [Real.cos_pi_div_two] at this; linarith
  set C := Real.exp (α * b) / (Real.exp (α * b) - ‖z‖)
  have hC0 : 0 < Real.exp (α * b) - ‖z‖ := by linarith
  set G : ℝ → ℝ := fun x => C / κ * Real.exp (-x)
  have hG : IntegrableOn G (Ioi b) := (integrableOn_exp_neg_Ioi b).const_mul (C / κ)
  have hG0 : Tendsto G atTop (𝓝 0) := by
    simpa [G] using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (C / κ)
  have hdOn : ∀ S : Set ℂ, (∀ w ∈ S, b ≤ w.re) → DifferentiableOn ℂ (Phi α z) S := fun S hS =>
    differentiableOn_Phi fun w hw => den_ne_of_re hα hz (hS w hw)
  have hbound : ∀ y₁ y₂ : ℝ, (∀ y ∈ Icc y₁ y₂, Real.cos y ≤ -κ) →
      ∀ x : ℝ, b ≤ x → ∀ y ∈ Icc y₁ y₂, ‖Phi α z (x + y * I)‖ ≤ G x := by
    intro y₁ y₂ hcos x hx y hy
    unfold Phi
    have hre : ((x : ℂ) + y * I).re = x := by simp
    have hden := den_lower_re hα hz (w := (x : ℂ) + y * I) (by rw [hre]; exact hx)
    rw [hre] at hden
    have hpos : 0 < Real.exp (α * x) - ‖z‖ := by
      have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx hα.le); linarith
    rw [norm_div, norm_mul, norm_exp, norm_exp, exp_re]
    have e1 : ((↑α : ℂ) * (↑x + ↑y * I)).re = α * x := by simp
    rw [e1, div_le_iff₀ (lt_of_lt_of_le hpos hden)]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    -- exp(e^x cos y) ≤ e^{-x}/κ
    have h1 : Real.exp (Real.exp x * Real.cos y) ≤ Real.exp (-x) / κ := by
      have hc := hcos y hy
      have ht : 0 < κ * Real.exp x := by positivity
      have hle1 : Real.exp (Real.exp x * Real.cos y) ≤ Real.exp (-(κ * Real.exp x)) :=
        Real.exp_le_exp.2 (by nlinarith [Real.exp_pos x])
      have hle2 : Real.exp (-(κ * Real.exp x)) ≤ (κ * Real.exp x)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ ht (by linarith [Real.add_one_le_exp (κ * Real.exp x)])
      have he : (κ * Real.exp x)⁻¹ = Real.exp (-x) / κ := by
        rw [Real.exp_neg]; field_simp
      linarith
    have h2 : Real.exp (α * x) ≤ C * (Real.exp (α * x) - ‖z‖) := by
      simp only [C]
      rw [div_mul_eq_mul_div, le_div_iff₀ hC0]
      have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx hα.le)
      nlinarith [norm_nonneg z]
    calc Real.exp (Real.exp x * Real.cos y) * Real.exp (α * x)
        ≤ Real.exp (-x) / κ * (C * (Real.exp (α * x) - ‖z‖)) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ ≤ G x * ‖cexp (↑α * (↑x + ↑y * I)) - z‖ := by
          simp only [G]
          rw [show C / κ * Real.exp (-x) * ‖cexp (↑α * (↑x + ↑y * I)) - z‖ =
            Real.exp (-x) / κ * (C * ‖cexp (↑α * (↑x + ↑y * I)) - z‖) by ring]
          gcongr
  have hcont : ∀ y₁ y₂ : ℝ, ContinuousOn (Phi α z) {w | b ≤ w.re ∧ y₁ ≤ w.im ∧ w.im ≤ y₂} :=
    fun y₁ y₂ => (hdOn _ fun w (hw : w ∈ {w : ℂ | b ≤ w.re ∧ y₁ ≤ w.im ∧ w.im ≤ y₂}) =>
      hw.1).continuousOn
  have hrect : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → ∀ R, b ≤ R →
      DifferentiableOn ℂ (Phi α z) (Rct ⟨b, y₁⟩ ⟨R, y₂⟩) := fun y₁ y₂ hy R hR =>
    hdOn _ fun w hw => by
      have := hw.1; simp only [mem_preimage] at this
      rw [uIcc_of_le hR] at this; exact this.1
  -- upper half strip `θ ≤ Im ≤ π`
  have hup := rotate_rays (f := Phi α z) (b := b) hθ2 (hrect θ Real.pi hθ2) hG hG0
    (hbound θ Real.pi fun y hy => by
      have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hy.1]) hy.2 hy.1
      simp only [κ]; linarith) (hcont _ _)
  -- lower half strip `-π ≤ Im ≤ -θ`
  have hlo := rotate_rays (f := Phi α z) (b := b) (show -Real.pi ≤ -θ by linarith)
    (hrect (-Real.pi) (-θ) (by linarith)) hG hG0
    (hbound (-Real.pi) (-θ) fun y hy => by
      have h := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hy.2]) (by linarith [hy.1])
        (show θ ≤ -y by linarith [hy.2])
      rw [Real.cos_neg] at h; simp only [κ]; linarith) (hcont _ _)
  -- vertical additivity
  have hvc : Continuous fun y : ℝ => Phi α z (b + y * I) := by
    have : ContinuousOn (Phi α z) {w | b ≤ w.re} := (hdOn _ fun w hw => hw).continuousOn
    exact this.comp_continuous (by fun_prop) fun y => by simp
  have hii : ∀ u v : ℝ, IntervalIntegrable (fun y : ℝ => Phi α z (b + y * I)) volume u v :=
    fun u v => hvc.intervalIntegrable u v
  have hadd : ∫ y in (-Real.pi)..Real.pi, Phi α z (b + y * I) =
      (∫ y in (-Real.pi)..(-θ), Phi α z (b + y * I)) + (∫ y in (-θ)..θ, Phi α z (b + y * I)) +
        ∫ y in θ..Real.pi, Phi α z (b + y * I) := by
    rw [integral_add_adjacent_intervals (hii _ _) (hii _ _),
      integral_add_adjacent_intervals (hii _ _) (hii _ _)]
  unfold HIntPhi HIntθ
  rw [hadd]
  push_cast at hup hlo ⊢
  linear_combination (-1 : ℂ) * hlo - hup

end rot

end InverseProblemsLean.Hankel
