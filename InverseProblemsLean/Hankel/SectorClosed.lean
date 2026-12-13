import InverseProblemsLean.Hankel.Sector

/-! # `sup_{|arg z| ≥ απ/2} |E_α(z)| < ∞`

Near the boundary rays (`απ/2 ≤ |arg z| < 3απ/4`) use the collapsed Hankel representation
`E_α(z) = exp(z^{1/α})/α + (2πi)⁻¹(-∫_B Φ + ∫_T Φ)` (`ML_collapsed`): here `|exp(z^{1/α})| ≤ 1`
and the rays at height `±π` stay at angle `≥ απ/4` from `z`. Elsewhere use `norm_ML_sector'`,
and on the unit disc continuity. -/

open Complex MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Hankel

variable {α : ℝ}

theorem norm_ML_closed_sector (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, ∀ z : ℂ, α * Real.pi / 2 ≤ |arg z| →
      ‖InverseProblemsLean.Fractional.mittagLeffler α 1 z‖ ≤ C := by
  have hpi := Real.pi_pos
  set φ0 := α * Real.pi / 4
  have hφ0 : 0 < φ0 := by positivity
  obtain ⟨C1, hC1⟩ := norm_ML_sector' hα hα1 hφ0 (by simp only [φ0]; nlinarith)
  have hcont := InverseProblemsLean.Fractional.continuous_mittagLeffler hα one_pos (α := α)
  obtain ⟨C2, hC2⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont.continuousOn
  set s := Real.sin φ0
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hφ0 (by simp only [φ0]; nlinarith)
  set C3 := 1 / α + Real.Gamma α / (Real.pi * s)
  refine ⟨max |C1| (max C2 C3), fun z hz => ?_⟩
  by_cases h1 : ‖z‖ ≤ 1
  · exact (hC2 z (by simpa using h1)).trans ((le_max_left _ _).trans (le_max_right _ _))
  push_neg at h1
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
  by_cases h2 : α * Real.pi / 2 + φ0 ≤ |arg z|
  · refine (hC1 z h2).trans ?_
    refine le_trans ?_ (le_max_left _ _)
    have : 0 < 1 + ‖z‖ := by positivity
    rw [div_le_iff₀ this]
    nlinarith [le_abs_self C1, abs_nonneg C1, norm_nonneg z]
  push_neg at h2
  -- near the boundary rays
  have harg : |arg z| < α * Real.pi := by simp only [φ0] at h2; nlinarith
  have hrep := ML_collapsed hα hα1 hz0 harg
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  rw [hrep]
  -- the exponential term
  have hexp : ‖cexp (cexp (log z / α)) / α‖ ≤ 1 / α := by
    rw [norm_div, norm_exp, norm_real, Real.norm_eq_abs, abs_of_pos hα]
    refine div_le_div_of_nonneg_right ?_ hα.le
    rw [Real.exp_le_one_iff, exp_re]
    have him : (log z / α).im = arg z / α := by
      rw [div_ofReal_im, log_im]
    rw [him]
    have hc : Real.cos (arg z / α) ≤ 0 := by
      rw [← Real.cos_abs, abs_div, abs_of_pos hα]
      apply Real.cos_nonpos_of_pi_div_two_le_of_le
      · rw [le_div_iff₀ hα]; linarith
      · rw [div_le_iff₀ hα]; simp only [φ0] at h2; nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hc
  -- the denominators on the rays `Im w = ±π`
  set c := ‖z‖ * s
  have hc : 0 < c := by positivity
  have hden : ∀ c' : ℝ, |c'| = Real.pi → ∀ v : ℝ, c ≤ ‖cexp (α * ((v : ℂ) + c' * I)) - z‖ := by
    intro c' hc' v
    set w : ℂ := (v : ℂ) + c' * I
    have hwim : w.im = c' := by simp [w]
    have hχ := abs_arg_le_pi z
    have hΔ1 : φ0 ≤ |α * w.im - arg z| := by
      rw [hwim]
      rcases abs_eq hpi.le |>.1 hc' with h | h <;> rw [h] <;>
        [skip; skip] <;> (rw [abs_le] at *; rw [le_abs]) <;>
        cases abs_cases (arg z) <;> simp only [φ0] at * <;>
        first | (left; nlinarith) | (right; nlinarith)
    have hΔ2 : |α * w.im - arg z| ≤ 2 * Real.pi - φ0 := by
      rw [hwim]
      have := abs_sub (α * c') (arg z)
      rw [abs_mul, abs_of_pos hα, hc'] at this
      simp only [φ0] at *; nlinarith
    have hcos := cos_le_of_abs hφ0.le (by simp only [φ0]; nlinarith) hΔ1 hΔ2
    have hc0 : 0 ≤ Real.cos φ0 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by simp only [φ0]; nlinarith⟩
    have hsq := normSq_exp_sub α w z
    have hρ := Real.exp_pos (α * w.re)
    rw [← sq_le_sq₀ hc.le (norm_nonneg _), hsq]
    have hcs := Real.sin_sq_add_cos_sq φ0
    simp only [c, s] at *
    nlinarith [sq_nonneg (Real.exp (α * w.re) - ‖z‖ * Real.cos φ0),
      mul_le_mul_of_nonneg_left hcos (mul_nonneg hρ.le (norm_nonneg z))]
  have hray : ∀ c' : ℝ, |c'| = Real.pi → Real.cos c' = -1 →
      ‖∫ v : ℝ, Phi α z (v + c' * I)‖ ≤ Real.Gamma α / c := by
    intro c' hc' hcos
    have hb : ∀ v : ℝ, ‖Phi α z (v + c' * I)‖ ≤ Real.exp (-1 * Real.exp v + α * v) / c := by
      intro v
      rw [norm_Phi_ray c' hcos v, neg_one_mul]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le hc (hden c' hc' v)
    refine (norm_integral_le_of_norm_le ((integrable_gκ hα one_pos).div_const c)
      (Eventually.of_forall hb)).trans (le_of_eq ?_)
    rw [MeasureTheory.integral_div, integral_gκ hα one_pos, Real.one_rpow, mul_one]
  have hB := hray (-Real.pi) abs_neg_pi cos_neg_pi'
  have hT := hray Real.pi abs_pi Real.cos_pi
  have h2π : ‖((2 * Real.pi * I : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_I, mul_one, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs,
      abs_of_pos hpi]
  have hI : ‖(2 * Real.pi * I)⁻¹ * (-(∫ v : ℝ, Phi α z (v + ((-Real.pi : ℝ) : ℂ) * I)) +
      ∫ v : ℝ, Phi α z (v + (Real.pi : ℂ) * I))‖ ≤ Real.Gamma α / (Real.pi * s) := by
    rw [norm_mul, h2π]
    have hsum := (norm_add_le _ _).trans (add_le_add (le_of_eq (norm_neg _)) le_rfl) |>.trans
      (add_le_add hB hT)
    calc (2 * Real.pi)⁻¹ * ‖-(∫ v : ℝ, Phi α z (v + ((-Real.pi : ℝ) : ℂ) * I)) +
          ∫ v : ℝ, Phi α z (v + (Real.pi : ℂ) * I)‖
        ≤ (2 * Real.pi)⁻¹ * (Real.Gamma α / c + Real.Gamma α / c) :=
          mul_le_mul_of_nonneg_left (by push_cast at hsum ⊢; exact hsum) (by positivity)
      _ = Real.Gamma α / (Real.pi * s) / ‖z‖ := by simp only [c]; field_simp; ring
      _ ≤ Real.Gamma α / (Real.pi * s) := by
          have hG := Real.Gamma_pos_of_pos hα
          exact div_le_self (by positivity) h1.le
  exact (norm_add_le _ _).trans (add_le_add hexp hI)

end InverseProblemsLean.Hankel
