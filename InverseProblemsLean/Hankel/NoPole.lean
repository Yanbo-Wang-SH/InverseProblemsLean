import InverseProblemsLean.Hankel.SmallAlpha

/-! # Collapsed Hankel representation when the strip contains no pole

If `|e^{αw} - z| ≥ c > 0` on the strip `|Im w| ≤ θ` (`π/2 < θ ≤ π`), then
`2πi E_α(z) = -∫_ℝ Φ(v - iθ) dv + ∫_ℝ Φ(v + iθ) dv`. -/

open Complex MeasureTheory Set Filter Topology intervalIntegral

namespace InverseProblemsLean.Hankel

variable {α : ℝ} {z : ℂ}

theorem ML_nopole (hα : 0 < α) {θ c : ℝ} (hθ1 : Real.pi / 2 < θ) (hθ2 : θ ≤ Real.pi) (hc : 0 < c)
    (hden : ∀ w : ℂ, |w.im| ≤ θ → c ≤ ‖cexp (α * w) - z‖) :
    2 * Real.pi * I * InverseProblemsLean.Fractional.mittagLeffler α 1 z =
      -(∫ v : ℝ, Phi α z (v + ((-θ : ℝ) : ℂ) * I)) + ∫ v : ℝ, Phi α z (v + (θ : ℂ) * I) := by
  set κ := -Real.cos θ
  have hκ : 0 < κ := by
    simp only [κ]
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hθ2 hθ1
    rw [Real.cos_pi_div_two] at this; linarith
  have hθ0 : 0 < θ := by linarith [Real.pi_pos]
  set g : ℝ → ℝ := fun v => Real.exp (-κ * Real.exp v + α * v)
  have hg : Integrable g := integrable_gκ hα hκ
  have hθ : |θ| = θ := abs_of_pos hθ0
  have hθ' : |(-θ)| = θ := by rw [abs_neg, hθ]
  have hnorm : ∀ w : ℂ, |w.im| ≤ θ →
      ‖Phi α z w‖ ≤ Real.exp (Real.exp w.re * Real.cos w.im) * Real.exp (α * w.re) / c := by
    intro w hw
    unfold Phi
    rw [norm_div, norm_mul, norm_exp, norm_exp, exp_re]
    have e1 : ((α : ℂ) * w).re = α * w.re := by simp
    rw [e1]
    exact div_le_div_of_nonneg_left (by positivity) hc (hden w hw)
  have hcont : ∀ {ℓ : ℝ → ℂ}, Continuous ℓ → (∀ v, |(ℓ v).im| ≤ θ) →
      Continuous fun v => Phi α z (ℓ v) := by
    intro ℓ hℓ hℓim
    have h1 : Continuous fun v => cexp (cexp (ℓ v)) * cexp ((α : ℂ) * ℓ v) := by fun_prop
    have h2 : Continuous fun v => cexp ((α : ℂ) * ℓ v) - z := by fun_prop
    refine h1.div h2 fun v h => ?_
    have := hden _ (hℓim v); rw [h, norm_zero] at this; linarith
  have hray_b : ∀ c' : ℝ, |c'| = θ → ∀ v : ℝ, ‖Phi α z (v + c' * I)‖ ≤ g v / c := by
    intro c' hc' v
    have h := hnorm ((v : ℂ) + c' * I) (by simp [hc'])
    have hcos : Real.cos c' = -κ := by
      rcases abs_eq hθ0.le |>.1 hc' with h' | h'
      · rw [h']; simp only [κ, neg_neg]
      · rw [h', Real.cos_neg]; simp only [κ, neg_neg]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, hcos] at h
    refine h.trans (le_of_eq ?_)
    simp only [g]; rw [← Real.exp_add]; ring_nf
  have hray_i : ∀ c' : ℝ, |c'| = θ → Integrable fun v : ℝ => Phi α z (v + c' * I) := by
    intro c' hc'
    refine (hg.div_const c).mono' ?_ (Eventually.of_forall (hray_b c' hc'))
    exact (hcont (by fun_prop) fun v => by simp [hc']).aestronglyMeasurable
  -- constancy in `a`
  have hconst : ∀ a b : ℝ, HIntθ (Phi α z) θ a = HIntθ (Phi α z) θ b := by
    intro a b
    have hd : DifferentiableOn ℂ (Phi α z) (Rct ⟨a, -θ⟩ ⟨b, θ⟩) := by
      refine differentiableOn_Phi fun w hw h => ?_
      have hw2 := hw.2; simp only [mem_preimage] at hw2
      rw [uIcc_of_le (by linarith)] at hw2
      have := hden w (abs_le.2 ⟨hw2.1, hw2.2⟩)
      rw [h, norm_zero] at this; linarith
    have hR := integral_boundary_rect_eq_zero_of_differentiableOn (Phi α z) ⟨a, -θ⟩ ⟨b, θ⟩ hd
    simp only [smul_eq_mul] at hR
    have hB := integral_interval_add_Ioi ((hray_i _ hθ').integrableOn (s := Ioi a))
      ((hray_i _ hθ').integrableOn (s := Ioi b))
    have hT := integral_interval_add_Ioi ((hray_i _ hθ).integrableOn (s := Ioi a))
      ((hray_i _ hθ).integrableOn (s := Ioi b))
    unfold HIntθ
    rw [← hB, ← hT]
    linear_combination -hR
  -- vertical piece → 0
  have hvert : Tendsto (fun a : ℝ => I * ∫ y in (-θ)..θ, Phi α z (a + y * I)) atBot (𝓝 0) := by
    have hlim : Tendsto (fun a : ℝ => (2 * θ) * (Real.exp 1 * Real.exp (α * a) / c)) atBot (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hα)).const_mul
        (2 * θ * (Real.exp 1 / c))
      simp only [mul_zero] at this
      refine this.congr fun a => ?_
      simp only [Function.comp_apply, id]; ring
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_le_atBot 0] with a ha
    rw [norm_mul, norm_I, one_mul]
    have hb : ∀ y ∈ uIoc (-θ) θ, ‖Phi α z (a + y * I)‖ ≤ Real.exp 1 * Real.exp (α * a) / c := by
      intro y hy
      rw [uIoc_of_le (by linarith)] at hy
      have h := hnorm ((a : ℂ) + y * I) (by simp; exact abs_le.2 ⟨hy.1.le, hy.2⟩)
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at h
      refine h.trans (div_le_div_of_nonneg_right ?_ hc.le)
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      calc Real.exp a * Real.cos y ≤ Real.exp a * 1 :=
            mul_le_mul_of_nonneg_left (Real.cos_le_one y) (Real.exp_pos a).le
        _ ≤ 1 := by rw [mul_one]; exact Real.exp_le_one_iff.2 ha
    refine (norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
    rw [abs_of_pos (show (0:ℝ) < θ - -θ by linarith)]
    ring
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ‖z‖ < Real.exp (α * b) := by
    refine ⟨(Real.log (‖z‖ + 1)) / α, ?_⟩
    rw [mul_div_cancel₀ _ hα.ne', Real.exp_log (by positivity)]; linarith
  have hT : Tendsto (fun a => HIntθ (Phi α z) θ a) atBot
      (𝓝 (-(∫ v : ℝ, Phi α z (v + ((-θ : ℝ) : ℂ) * I)) + 0 +
        ∫ v : ℝ, Phi α z (v + (θ : ℂ) * I))) := by
    have hr1 := (aecover_Ioi (μ := volume) (l := atBot) (a := id) tendsto_id).integral_tendsto_of_countably_generated
      (hray_i _ hθ')
    have hr2 := (aecover_Ioi (μ := volume) (l := atBot) (a := id) tendsto_id).integral_tendsto_of_countably_generated
      (hray_i _ hθ)
    exact (hr1.neg.add hvert).add hr2
  have hc' : Tendsto (fun a => HIntθ (Phi α z) θ a) atBot (𝓝 (HIntθ (Phi α z) θ b)) := by
    simp_rw [hconst _ b]; exact tendsto_const_nhds
  have := tendsto_nhds_unique hc' hT
  rw [add_zero] at this
  rw [← this, ← HIntPhi_eq_HIntθ hα hb hθ1 hθ2, HIntPhi_eq_ML hα hb]

end InverseProblemsLean.Hankel
