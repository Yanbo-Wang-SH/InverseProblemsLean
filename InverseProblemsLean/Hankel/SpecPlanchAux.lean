import InverseProblemsLean.Hankel.MellinPlancherel
import InverseProblemsLean.Hankel.MellinRot

/-! # Auxiliary estimates for the spectral Plancherel identity -/

open Complex MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Hankel

/-- `e^{x/2}/(1+λe^x) ≤ λ^{-1/2}`. -/
lemma exp_half_div_le {l : ℝ} (hl : 0 < l) (x : ℝ) :
    Real.exp (x / 2) / (1 + l * Real.exp x) ≤ l ^ (-(1 / 2 : ℝ)) := by
  have hs : 0 < l ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hl _
  have hsq : l ^ (1 / 2 : ℝ) * l ^ (1 / 2 : ℝ) = l := by
    rw [← Real.rpow_add hl]; norm_num
  have he : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add]; ring_nf
  set u := l ^ (1 / 2 : ℝ) * Real.exp (x / 2) with hu
  have huu : u * u = l * Real.exp x := by
    rw [hu, show l ^ (1 / 2 : ℝ) * Real.exp (x / 2) * (l ^ (1 / 2 : ℝ) * Real.exp (x / 2)) =
      (l ^ (1 / 2 : ℝ) * l ^ (1 / 2 : ℝ)) * (Real.exp (x / 2) * Real.exp (x / 2)) by ring, hsq, he]
  have hu1 : u ≤ 1 + l * Real.exp x := by nlinarith [sq_nonneg (u - 1)]
  rw [Real.rpow_neg hl.le, div_le_iff₀ (by positivity)]
  calc Real.exp (x / 2) = (l ^ (1 / 2 : ℝ))⁻¹ * u := by rw [hu]; field_simp
    _ ≤ (l ^ (1 / 2 : ℝ))⁻¹ * (1 + l * Real.exp x) :=
        mul_le_mul_of_nonneg_left hu1 (inv_nonneg.2 hs.le)

/-- The rescaling `e^{x/2}/(1+λe^x) = λ^{-1/2} f(x + log λ)`, `f(u) = e^{u/2}/(1+e^u)`. -/
lemma exp_half_div_eq {l : ℝ} (hl : 0 < l) (x : ℝ) :
    Real.exp (x / 2) / (1 + l * Real.exp x) =
      l ^ (-(1 / 2 : ℝ)) * (Real.exp ((1 / 2) * (x + Real.log l)) / (1 + Real.exp (x + Real.log l))) := by
  rw [Real.exp_add, Real.exp_log hl, Real.rpow_def_of_pos hl,
    show (1 / 2 : ℝ) * (x + Real.log l) = x / 2 + Real.log l * (1 / 2) by ring, Real.exp_add]
  rw [show Real.log l * -(1 / 2 : ℝ) = -(Real.log l * (1 / 2)) by ring, Real.exp_neg]
  have := Real.exp_pos (Real.log l * (1 / 2))
  field_simp

lemma integrable_exp_half_div {l : ℝ} (hl : 0 < l) :
    Integrable fun x : ℝ => Real.exp (x / 2) / (1 + l * Real.exp x) := by
  have h := ((integrable_exp_div_one_add (a := 1 / 2) (by norm_num) (by norm_num)).comp_add_right
    (Real.log l)).const_mul (l ^ (-(1 / 2 : ℝ)))
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [exp_half_div_eq hl x]

/-- `K₀ := ∫ e^{u/2}/(1+e^u)`. -/
noncomputable def K₀ : ℝ := ∫ u : ℝ, Real.exp ((1 / 2) * u) / (1 + Real.exp u)

lemma integral_exp_half_div {l : ℝ} (hl : 0 < l) :
    ∫ x : ℝ, Real.exp (x / 2) / (1 + l * Real.exp x) = l ^ (-(1 / 2 : ℝ)) * K₀ := by
  rw [integral_congr_ae (Eventually.of_forall fun x => exp_half_div_eq hl x), integral_const_mul,
    integral_add_right_eq_self (fun u => Real.exp ((1 / 2) * u) / (1 + Real.exp u)) (Real.log l)]
  rfl

/-- Uniform sector bound along a rotated ray. -/
lemma ML_ray_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {β : ℝ}
    (hβ : |β| < Real.pi - α * Real.pi / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      ‖InverseProblemsLean.Fractional.mittagLeffler α 1 (-((r : ℂ) * cexp (β * I)))‖ ≤ C / (1 + r) := by
  have hpi := Real.pi_pos
  set δ := min (Real.pi - α * Real.pi / 2 - |β|) (α * Real.pi)
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  obtain ⟨C, hC⟩ := norm_ML_sector' hα0 hα1 hδ0 (min_le_right _ _)
  have hβπ : |β| < Real.pi := by nlinarith
  have hC0 : 0 ≤ C := by
    have h := hC (-1) (by
      rw [arg_neg_one, abs_of_pos hpi]
      have := min_le_left (Real.pi - α * Real.pi / 2 - |β|) (α * Real.pi)
      linarith [abs_nonneg β])
    have := norm_nonneg (InverseProblemsLean.Fractional.mittagLeffler α 1 (-1))
    have hp : 0 < 1 + ‖(-1 : ℂ)‖ := by positivity
    rw [le_div_iff₀ hp] at h
    nlinarith
  refine ⟨C, hC0, fun r hr => ?_⟩
  have harg : α * Real.pi / 2 + δ ≤ |arg (-((r : ℂ) * cexp (β * I)))| := by
    rw [abs_arg_neg hr hβπ]
    have := min_le_left (Real.pi - α * Real.pi / 2 - |β|) (α * Real.pi)
    linarith
  have h := hC _ harg
  rwa [norm_neg, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_pos hr] at h

end InverseProblemsLean.Hankel
