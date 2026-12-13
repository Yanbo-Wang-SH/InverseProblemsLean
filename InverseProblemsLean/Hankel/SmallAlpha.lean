import InverseProblemsLean.Hankel.Rotate

/-! # `E_α(-ix) → 0` for `0 < α ≤ 1/2`

With rays at height `±θ`, `θ = 3π/4`, the strip `|Im w| ≤ θ` contains no pole of `Φ`, and
`|e^{αw} + ix| ≥ c x` there; the collapsed contour gives `|E_α(-ix)| ≤ C/x`. -/

open Complex MeasureTheory Set Filter Topology intervalIntegral

namespace InverseProblemsLean.Hankel

section small

variable {α x : ℝ}

/-- The angle `θ = 3π/4`. -/
noncomputable def θs : ℝ := 3 * Real.pi / 4

lemma αθ_lt (hα : 0 < α) (hα2 : α ≤ 1 / 2) : α * θs < Real.pi / 2 := by
  unfold θs; nlinarith [Real.pi_pos]

/-- `|e^{αw} + ix|² ≥ (1 - sin(αθ)) x²` in the strip `|Im w| ≤ θ`. -/
lemma den_strip (hα : 0 < α) (hα2 : α ≤ 1 / 2) (hx : 0 < x) {w : ℂ} (hw : |w.im| ≤ θs) :
    Real.sqrt (1 - Real.sin (α * θs)) * x ≤ ‖cexp (α * w) - (⟨0, -x⟩ : ℂ)‖ := by
  set s0 := Real.sin (α * θs)
  set ρ := Real.exp (α * w.re)
  set φ := α * w.im
  have hφ : |φ| ≤ α * θs := by
    simp only [φ]; rw [abs_mul, abs_of_pos hα]; exact mul_le_mul_of_nonneg_left hw hα.le
  have hπ2 := αθ_lt hα hα2
  have hsin : -s0 ≤ Real.sin φ := by
    have h1 := (abs_le.1 hφ).1
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [(abs_le.1 hφ).2]) h1
    rw [Real.sin_neg] at this; exact this
  have hs01 : s0 ≤ 1 := Real.sin_le_one _
  have hre : (cexp (α * w) - (⟨0, -x⟩ : ℂ)).re = ρ * Real.cos φ := by
    simp [exp_re, ρ, φ, mul_re]
  have him : (cexp (α * w) - (⟨0, -x⟩ : ℂ)).im = ρ * Real.sin φ + x := by
    simp [exp_im, ρ, φ, mul_im]
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, Real.sq_sqrt (by linarith),
    Complex.sq_norm, normSq_apply, hre, him]
  have hρ := Real.exp_pos (α * w.re)
  have hcs := Real.sin_sq_add_cos_sq φ
  have hs00 : 0 ≤ s0 := Real.sin_nonneg_of_nonneg_of_le_pi (by unfold θs; positivity)
    (by linarith [Real.pi_pos])
  have e : ρ * Real.cos φ * (ρ * Real.cos φ) + (ρ * Real.sin φ + x) * (ρ * Real.sin φ + x) =
      ρ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + 2 * ρ * x * Real.sin φ + x ^ 2 := by ring
  rw [e, hcs]
  nlinarith [mul_nonneg hs00 (sq_nonneg (ρ - x)), mul_nonneg (sub_nonneg.2 hs01) (sq_nonneg ρ),
    mul_le_mul_of_nonneg_left hsin (mul_nonneg hρ.le hx.le)]

lemma κs_pos : 0 < -Real.cos θs := by
  have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := θs) (by unfold θs; linarith [Real.pi_pos])
    (by unfold θs; linarith [Real.pi_pos])
  linarith

lemma s0_lt_one (hα : 0 < α) (hα2 : α ≤ 1 / 2) : Real.sin (α * θs) < 1 := by
  have h := αθ_lt hα hα2
  have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := α * θs) (y := Real.pi / 2)
    (by have : 0 < α * θs := by unfold θs; positivity
        linarith [Real.pi_pos]) le_rfl h
  rwa [Real.sin_pi_div_two] at this

/-- The ray majorant `g(v) = exp(-κ e^v + αv)` is integrable on `ℝ`. -/
lemma integrable_gκ (hα : 0 < α) {κ : ℝ} (hκ : 0 < κ) :
    Integrable fun v : ℝ => Real.exp (-κ * Real.exp v + α * v) := by
  have h := ((integrable_gexp hα).comp_add_right (Real.log κ)).const_mul
    (Real.exp (-(α * Real.log κ)))
  refine h.congr (Eventually.of_forall fun v => ?_)
  simp only
  rw [← Real.exp_add, Real.exp_add v, Real.exp_log hκ]
  congr 1; ring

/-- Pointwise bound in the strip. -/
lemma norm_Phi_strip (hα : 0 < α) (hα2 : α ≤ 1 / 2) (hx : 0 < x) {w : ℂ} (hw : |w.im| ≤ θs) :
    ‖Phi α (⟨0, -x⟩ : ℂ) w‖ ≤ Real.exp (Real.exp w.re * Real.cos w.im) * Real.exp (α * w.re) /
      (Real.sqrt (1 - Real.sin (α * θs)) * x) := by
  have hc : 0 < Real.sqrt (1 - Real.sin (α * θs)) * x :=
    mul_pos (Real.sqrt_pos.2 (by linarith [s0_lt_one hα hα2])) hx
  unfold Phi
  rw [norm_div, norm_mul, norm_exp, norm_exp, exp_re]
  have e1 : ((α : ℂ) * w).re = α * w.re := by simp
  rw [e1]
  exact div_le_div_of_nonneg_left (by positivity) hc (den_strip hα hα2 hx hw)

lemma continuous_Phi_strip (hα : 0 < α) (hα2 : α ≤ 1 / 2) (hx : 0 < x) {ℓ : ℝ → ℂ}
    (hℓ : Continuous ℓ) (hℓim : ∀ v, |(ℓ v).im| ≤ θs) :
    Continuous fun v => Phi α (⟨0, -x⟩ : ℂ) (ℓ v) := by
  have hc : 0 < Real.sqrt (1 - Real.sin (α * θs)) * x :=
    mul_pos (Real.sqrt_pos.2 (by linarith [s0_lt_one hα hα2])) hx
  have h1 : Continuous fun v => cexp (cexp (ℓ v)) * cexp ((α : ℂ) * ℓ v) := by fun_prop
  have h2 : Continuous fun v => cexp ((α : ℂ) * ℓ v) - (⟨0, -x⟩ : ℂ) := by fun_prop
  refine h1.div h2 fun v h => ?_
  have := den_strip hα hα2 hx (hℓim v)
  rw [h, norm_zero] at this; linarith

/-- **`|E_α(-ix)| ≤ K/x`** for `0 < α ≤ 1/2`. -/
theorem norm_ML_small (hα : 0 < α) (hα2 : α ≤ 1 / 2) :
    ∃ K : ℝ, ∀ x : ℝ, 0 < x →
      ‖InverseProblemsLean.Fractional.mittagLeffler α 1 (⟨0, -x⟩ : ℂ)‖ ≤ K / x := by
  have hα1 : α < 1 := by linarith
  set κ := -Real.cos θs
  have hκ : 0 < κ := κs_pos
  set s0 := Real.sin (α * θs)
  have hs0 : 0 < 1 - s0 := by linarith [s0_lt_one hα hα2]
  set g : ℝ → ℝ := fun v => Real.exp (-κ * Real.exp v + α * v)
  have hg : Integrable g := integrable_gκ hα hκ
  set K0 := ∫ v, g v
  refine ⟨K0 / (Real.pi * Real.sqrt (1 - s0)), fun x hx => ?_⟩
  set z : ℂ := ⟨0, -x⟩
  set c := Real.sqrt (1 - s0) * x
  have hc : 0 < c := mul_pos (Real.sqrt_pos.2 hs0) hx
  have hθ : |θs| = θs := abs_of_pos (by unfold θs; positivity)
  have hθ' : |(-θs)| = θs := by rw [abs_neg, hθ]
  -- ray bounds
  have hray_b : ∀ c' : ℝ, |c'| = θs → ∀ v : ℝ, ‖Phi α z (v + c' * I)‖ ≤ g v / c := by
    intro c' hc' v
    have h := norm_Phi_strip hα hα2 hx (w := (v : ℂ) + c' * I) (by simp [hc'])
    have hcos : Real.cos c' = -κ := by
      rcases abs_eq (by unfold θs; positivity) |>.1 hc' with h' | h'
      · rw [h']; simp only [κ, neg_neg]
      · rw [h', Real.cos_neg]; simp only [κ, neg_neg]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, hcos] at h
    refine h.trans (le_of_eq ?_)
    simp only [g, c, s0]; rw [← Real.exp_add]; ring_nf
  have hray_i : ∀ c' : ℝ, |c'| = θs → Integrable fun v : ℝ => Phi α z (v + c' * I) := by
    intro c' hc'
    refine (hg.div_const c).mono' ?_ (Eventually.of_forall (hray_b c' hc'))
    exact (continuous_Phi_strip hα hα2 hx (by fun_prop) fun v => by simp [hc']).aestronglyMeasurable
  -- constancy in `a`
  have hconst : ∀ a b : ℝ, HIntθ (Phi α z) θs a = HIntθ (Phi α z) θs b := by
    intro a b
    have hd : DifferentiableOn ℂ (Phi α z) (Rct ⟨a, -θs⟩ ⟨b, θs⟩) := by
      refine differentiableOn_Phi fun w hw h => ?_
      have hw2 := hw.2; simp only [mem_preimage] at hw2
      rw [uIcc_of_le (by unfold θs; linarith [Real.pi_pos])] at hw2
      have := den_strip hα hα2 hx (w := w) (abs_le.2 ⟨hw2.1, hw2.2⟩)
      rw [h, norm_zero] at this; linarith
    have hR := integral_boundary_rect_eq_zero_of_differentiableOn (Phi α z) ⟨a, -θs⟩ ⟨b, θs⟩ hd
    simp only [smul_eq_mul] at hR
    have hB := integral_interval_add_Ioi ((hray_i _ hθ').integrableOn (s := Ioi a))
      ((hray_i _ hθ').integrableOn (s := Ioi b))
    have hT := integral_interval_add_Ioi ((hray_i _ hθ).integrableOn (s := Ioi a))
      ((hray_i _ hθ).integrableOn (s := Ioi b))
    unfold HIntθ
    rw [← hB, ← hT]
    linear_combination -hR
  -- vertical piece → 0
  have hvert : Tendsto (fun a : ℝ => I * ∫ y in (-θs)..θs, Phi α z (a + y * I)) atBot (𝓝 0) := by
    have hlim : Tendsto (fun a : ℝ => (2 * θs) * (Real.exp 1 * Real.exp (α * a) / c)) atBot (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hα)).const_mul
        (2 * θs * (Real.exp 1 / c))
      simp only [mul_zero] at this
      refine this.congr fun a => ?_
      simp only [Function.comp_apply, id]; ring
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_le_atBot 0] with a ha
    rw [norm_mul, norm_I, one_mul]
    have hb : ∀ y ∈ uIoc (-θs) θs, ‖Phi α z (a + y * I)‖ ≤ Real.exp 1 * Real.exp (α * a) / c := by
      intro y hy
      rw [uIoc_of_le (by unfold θs; linarith [Real.pi_pos])] at hy
      have h := norm_Phi_strip hα hα2 hx (w := (a : ℂ) + y * I)
        (by simp; exact abs_le.2 ⟨hy.1.le, hy.2⟩)
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at h
      refine h.trans (div_le_div_of_nonneg_right ?_ hc.le)
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      calc Real.exp a * Real.cos y ≤ Real.exp a * 1 :=
            mul_le_mul_of_nonneg_left (Real.cos_le_one y) (Real.exp_pos a).le
        _ ≤ 1 := by rw [mul_one]; exact Real.exp_le_one_iff.2 ha
    refine (norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
    rw [abs_of_pos (show (0:ℝ) < θs - -θs by unfold θs; linarith [Real.pi_pos])]
    ring
  -- the collapsed identity
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ‖z‖ < Real.exp (α * b) := by
    refine ⟨(Real.log (‖z‖ + 1)) / α, ?_⟩
    rw [mul_div_cancel₀ _ hα.ne', Real.exp_log (by positivity)]; linarith
  have hE : 2 * Real.pi * I * InverseProblemsLean.Fractional.mittagLeffler α 1 z =
      -(∫ v : ℝ, Phi α z (v + ((-θs : ℝ) : ℂ) * I)) + ∫ v : ℝ, Phi α z (v + (θs : ℂ) * I) := by
    have hT : Tendsto (fun a => HIntθ (Phi α z) θs a) atBot
        (𝓝 (-(∫ v : ℝ, Phi α z (v + ((-θs : ℝ) : ℂ) * I)) + 0 +
          ∫ v : ℝ, Phi α z (v + (θs : ℂ) * I))) := by
      have hr1 := (aecover_Ioi (μ := volume) (l := atBot) (a := id) tendsto_id).integral_tendsto_of_countably_generated
        (hray_i _ hθ')
      have hr2 := (aecover_Ioi (μ := volume) (l := atBot) (a := id) tendsto_id).integral_tendsto_of_countably_generated
        (hray_i _ hθ)
      exact (hr1.neg.add hvert).add hr2
    have hc' : Tendsto (fun a => HIntθ (Phi α z) θs a) atBot (𝓝 (HIntθ (Phi α z) θs b)) := by
      simp_rw [hconst _ b]; exact tendsto_const_nhds
    have := tendsto_nhds_unique hc' hT
    rw [add_zero] at this
    rw [← this, ← HIntPhi_eq_HIntθ hα hb (by unfold θs; linarith [Real.pi_pos])
      (by unfold θs; linarith [Real.pi_pos]), HIntPhi_eq_ML hα hb]
  -- the bound
  have hI : ∀ c' : ℝ, |c'| = θs → ‖∫ v : ℝ, Phi α z (v + c' * I)‖ ≤ K0 / c := fun c' hc' => by
    refine (norm_integral_le_of_norm_le (hg.div_const c) (Eventually.of_forall (hray_b c' hc'))).trans
      (le_of_eq ?_)
    rw [MeasureTheory.integral_div]
  have h2π : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_I, mul_one, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have key : 2 * Real.pi * ‖InverseProblemsLean.Fractional.mittagLeffler α 1 z‖ ≤ 2 * (K0 / c) := by
    rw [← h2π, ← norm_mul, hE]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    linarith [hI _ hθ', hI _ hθ]
  have hpi := Real.pi_pos
  have h1 : ‖InverseProblemsLean.Fractional.mittagLeffler α 1 z‖ ≤ K0 / c / Real.pi := by
    rw [le_div_iff₀ hpi]; linarith
  have hsq := Real.sqrt_pos.2 hs0
  calc ‖InverseProblemsLean.Fractional.mittagLeffler α 1 z‖ ≤ K0 / c / Real.pi := h1
    _ = K0 / (Real.pi * Real.sqrt (1 - s0)) / x := by simp only [c]; field_simp

end small

end InverseProblemsLean.Hankel
