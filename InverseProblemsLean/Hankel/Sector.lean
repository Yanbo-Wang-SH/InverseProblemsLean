import InverseProblemsLean.Hankel.NoPole
import InverseProblemsLean.Fractional.MLLaplace

/-! # Sector decay of the Mittag-Leffler function

For `0 < α < 1` and `0 < δ ≤ απ`, `|E_α(z)| ≤ C/|z|` whenever `|arg z| ≥ απ/2 + δ`
(Podlubny's Theorem 1.6). Proof: rotate the
rays of the Hankel contour to height `±θ`, `αθ = min(απ, |arg z| - δ/2)`, so that no pole lies in
the strip and `|e^{αw} - z| ≥ |z| sin(δ/2)` there. -/

open Complex MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Hankel

variable {α : ℝ}

/-- `|ρe^{iφ} - z|² = ρ² + r² - 2ρr cos(φ - arg z)`. -/
lemma normSq_exp_sub (α : ℝ) (w z : ℂ) :
    ‖cexp (α * w) - z‖ ^ 2 = Real.exp (α * w.re) ^ 2 + ‖z‖ ^ 2 -
      2 * Real.exp (α * w.re) * ‖z‖ * Real.cos (α * w.im - arg z) := by
  have hz : z = ‖z‖ * cexp (arg z * I) := (norm_mul_exp_arg_mul_I z).symm
  have h1 : (cexp (α * w) - z).re = Real.exp (α * w.re) * Real.cos (α * w.im) -
      ‖z‖ * Real.cos (arg z) := by
    conv_lhs => rw [hz]
    simp [exp_re, mul_re, exp_ofReal_mul_I_re]
  have h2 : (cexp (α * w) - z).im = Real.exp (α * w.re) * Real.sin (α * w.im) -
      ‖z‖ * Real.sin (arg z) := by
    conv_lhs => rw [hz]
    simp [exp_im, mul_im, exp_ofReal_mul_I_im]
  rw [Complex.sq_norm, normSq_apply, h1, h2, Real.cos_sub]
  have := Real.sin_sq_add_cos_sq (α * w.im)
  have := Real.sin_sq_add_cos_sq (arg z)
  nlinarith

/-- `cos Δ ≤ cos η` when `η ≤ |Δ| ≤ 2π - η`, `0 ≤ η ≤ π`. -/
lemma cos_le_of_abs {Δ η : ℝ} (hη0 : 0 ≤ η) (hηπ : η ≤ Real.pi) (h1 : η ≤ |Δ|)
    (h2 : |Δ| ≤ 2 * Real.pi - η) : Real.cos Δ ≤ Real.cos η := by
  rw [← Real.cos_abs Δ]
  rcases le_total |Δ| Real.pi with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hη0 h h1
  · have : Real.cos |Δ| = Real.cos (2 * Real.pi - |Δ|) := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
    rw [this]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hη0 (by linarith) (by linarith)

/-- `∫_ℝ exp(-κ e^v + αv) dv = Γ(α) κ^{-α}`. -/
lemma integral_gκ (hα : 0 < α) {κ : ℝ} (hκ : 0 < κ) :
    ∫ v : ℝ, Real.exp (-κ * Real.exp v + α * v) = Real.Gamma α * κ ^ (-α) := by
  have h := integral_comp_exp (fun t : ℝ => t ^ (α - 1) * Real.exp (-(κ * t)))
  rw [InverseProblemsLean.Fractional.integral_rpow_mul_exp_neg (by linarith) hκ] at h
  rw [show -(α - 1 + 1) = -α by ring, show α - 1 + 1 = α by ring, mul_comm] at h
  rw [← h]
  congr 1; funext v
  simp only [smul_eq_mul]
  rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

/-- **Sector decay**: for `0 < α < 1`, `0 < δ ≤ απ`, `|E_α(z)| ≤ C/|z|` when `|arg z| ≥ απ/2 + δ`. -/
theorem norm_ML_sector (hα : 0 < α) (hα1 : α < 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ α * Real.pi) :
    ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → α * Real.pi / 2 + δ ≤ |arg z| →
      ‖InverseProblemsLean.Fractional.mittagLeffler α 1 z‖ ≤ C / ‖z‖ := by
  have hpi := Real.pi_pos
  set κ0 := Real.sin (δ / (2 * α))
  have hκ0 : 0 < κ0 := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by rw [div_lt_iff₀ (by positivity)]; nlinarith)
  set s0 := Real.sin (δ / 2)
  have hs0 : 0 < s0 := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  refine ⟨Real.Gamma α * κ0 ^ (-α) / (Real.pi * s0), fun z hz hz' => ?_⟩
  set χ := arg z
  set r := ‖z‖
  have hr : 0 < r := norm_pos_iff.2 hz
  have hχ : |χ| ≤ Real.pi := abs_arg_le_pi z
  set θ := min Real.pi ((|χ| - δ / 2) / α)
  have hθlow : Real.pi / 2 + δ / (2 * α) ≤ θ := by
    refine le_min ?_ ?_
    · rw [show Real.pi / 2 + δ / (2 * α) = (α * Real.pi + δ) / (2 * α) by field_simp]
      rw [div_le_iff₀ (by positivity)]; nlinarith
    · rw [le_div_iff₀ hα]; field_simp; nlinarith
  have hθ1 : Real.pi / 2 < θ :=
    lt_of_lt_of_le (by linarith [show 0 < δ / (2 * α) by positivity]) hθlow
  have hθ2 : θ ≤ Real.pi := min_le_left _ _
  have hαθ : α * θ ≤ |χ| - δ / 2 := by
    have := min_le_right Real.pi ((|χ| - δ / 2) / α)
    calc α * θ ≤ α * ((|χ| - δ / 2) / α) := mul_le_mul_of_nonneg_left this hα.le
      _ = |χ| - δ / 2 := by field_simp
  -- the denominator in the strip
  set c := r * s0
  have hc : 0 < c := mul_pos hr hs0
  have hden : ∀ w : ℂ, |w.im| ≤ θ → c ≤ ‖cexp (α * w) - z‖ := by
    intro w hw
    have hφ : |α * w.im| ≤ |χ| - δ / 2 := by
      rw [abs_mul, abs_of_pos hα]; exact (mul_le_mul_of_nonneg_left hw hα.le).trans hαθ
    have hΔ1 : δ / 2 ≤ |α * w.im - χ| := by
      have := abs_sub_abs_le_abs_sub χ (α * w.im); rw [abs_sub_comm] at this; linarith
    have hΔ2 : |α * w.im - χ| ≤ 2 * Real.pi - δ / 2 := by
      have := abs_sub (α * w.im) χ; linarith
    have hcos := cos_le_of_abs (by positivity) (by linarith) hΔ1 hΔ2
    have hc0 : 0 ≤ Real.cos (δ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by nlinarith⟩
    have hsq := normSq_exp_sub α w z
    have hρ := Real.exp_pos (α * w.re)
    rw [← sq_le_sq₀ hc.le (norm_nonneg _), hsq]
    have hcs := Real.sin_sq_add_cos_sq (δ / 2)
    simp only [c, s0, χ, r] at *
    nlinarith [sq_nonneg (Real.exp (α * w.re) - ‖z‖ * Real.cos (δ / 2)),
      mul_le_mul_of_nonneg_left hcos (mul_nonneg hρ.le hr.le)]
  have hE := ML_nopole hα hθ1 hθ2 hc hden
  set κ := -Real.cos θ
  have hκ : κ0 ≤ κ := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hθ2 hθlow
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
    simp only [κ, κ0]; linarith
  have hκpos : 0 < κ := lt_of_lt_of_le hκ0 hκ
  have hθ0 : 0 < θ := by linarith
  -- ray bounds
  have hray : ∀ c' : ℝ, |c'| = θ → ‖∫ v : ℝ, Phi α z (v + c' * I)‖ ≤
      Real.Gamma α * κ ^ (-α) / c := by
    intro c' hc'
    have hcos : Real.cos c' = -κ := by
      rcases abs_eq hθ0.le |>.1 hc' with h' | h'
      · rw [h']; simp only [κ, neg_neg]
      · rw [h', Real.cos_neg]; simp only [κ, neg_neg]
    have hb : ∀ v : ℝ, ‖Phi α z (v + c' * I)‖ ≤ Real.exp (-κ * Real.exp v + α * v) / c := by
      intro v
      unfold Phi
      rw [norm_div, norm_mul, norm_exp, norm_exp, exp_re]
      have e1 : ((α : ℂ) * ((v : ℂ) + c' * I)).re = α * v := by simp
      have e2 : ((v : ℂ) + c' * I).re = v := by simp
      have e3 : ((v : ℂ) + c' * I).im = c' := by simp
      rw [e1, e2, e3, hcos, ← Real.exp_add]
      refine div_le_div_of_nonneg_left (by positivity) hc (hden _ (by rw [e3, hc']))
      |>.trans (le_of_eq (by ring_nf))
    refine (norm_integral_le_of_norm_le ((integrable_gκ hα hκpos).div_const c)
      (Eventually.of_forall hb)).trans (le_of_eq ?_)
    rw [MeasureTheory.integral_div, integral_gκ hα hκpos]
  have hθabs : |θ| = θ := abs_of_pos hθ0
  have hθabs' : |(-θ)| = θ := by rw [abs_neg, hθabs]
  have h2π : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_I, mul_one, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs,
      abs_of_pos hpi]
  have key : 2 * Real.pi * ‖InverseProblemsLean.Fractional.mittagLeffler α 1 z‖ ≤
      2 * (Real.Gamma α * κ ^ (-α) / c) := by
    rw [← h2π, ← norm_mul, hE]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    linarith [hray _ hθabs', hray _ hθabs]
  have hκα : κ ^ (-α) ≤ κ0 ^ (-α) := Real.rpow_le_rpow_of_nonpos hκ0 hκ (by linarith)
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have h1 : ‖InverseProblemsLean.Fractional.mittagLeffler α 1 z‖ ≤ Real.Gamma α * κ ^ (-α) / c / Real.pi := by
    rw [le_div_iff₀ hpi]; linarith
  refine h1.trans ?_
  simp only [c]
  rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity),
    show Real.pi * s0 * r = r * s0 * Real.pi by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκα hG.le) (by positivity)

/-- **Sector decay**: `|E_α(z)| ≤ C/(1+|z|)` for `|arg z| ≥ απ/2 + δ`. -/
theorem norm_ML_sector' (hα : 0 < α) (hα1 : α < 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ α * Real.pi) :
    ∃ C : ℝ, ∀ z : ℂ, α * Real.pi / 2 + δ ≤ |arg z| →
      ‖InverseProblemsLean.Fractional.mittagLeffler α 1 z‖ ≤ C / (1 + ‖z‖) := by
  obtain ⟨C, hC⟩ := norm_ML_sector hα hα1 hδ0 hδ
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (InverseProblemsLean.Fractional.continuous_mittagLeffler hα one_pos).continuousOn
  refine ⟨2 * max C M, fun z hz => ?_⟩
  have hpi := Real.pi_pos
  have hz0 : z ≠ 0 := by
    intro h; rw [h, arg_zero, abs_zero] at hz; nlinarith
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  rw [le_div_iff₀ (by positivity)]
  rcases le_total ‖z‖ 1 with h1 | h1
  · have hm := hM z (by simpa using h1)
    have hE := norm_nonneg (InverseProblemsLean.Fractional.mittagLeffler α 1 z)
    nlinarith [le_max_right C M]
  · have hc := hC z hz0 hz
    rw [le_div_iff₀ hr] at hc
    have hE := norm_nonneg (InverseProblemsLean.Fractional.mittagLeffler α 1 z)
    nlinarith [le_max_left C M]

end InverseProblemsLean.Hankel
