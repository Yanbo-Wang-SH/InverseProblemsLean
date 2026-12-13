import InverseProblemsLean.Hankel.LogBeta
import InverseProblemsLean.Hankel.Positive

/-! # The Mellin transform of `E_α(-v)`

`∫₀^∞ v^{s-1} E_α(-v) dv = Γ(s)Γ(1-s)/Γ(1-αs)` for `0 < α < 1`, `0 < Re s < 1` (for `a = 1`). In logarithmic variables the left side is
`∫_ℝ e^{sx} E_α(-e^x) dx`. Proof: Pollard's representation and Fubini reduce it to
`α Γ(αs) ∫₀^∞ K(σ) σ^{-αs} dσ`; the last integral is computed by partial fractions and the
residue integral `int_exp_div_exp_add`. -/

open Complex MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Hankel

variable {α : ℝ}

/-- Partial fractions: `1/(e^{2y} + 2e^y cos θ + 1) = (e^{iθ}-e^{-iθ})⁻¹ (1/(e^y+e^{-iθ}) - 1/(e^y+e^{iθ}))`. -/
lemma partial_frac (y θ : ℝ) (hθ : Real.sin θ ≠ 0) :
    ((1 / (Real.exp y ^ 2 + 2 * Real.exp y * Real.cos θ + 1) : ℝ) : ℂ) =
      (cexp (θ * I) - cexp (-θ * I))⁻¹ *
        (1 / (cexp y + cexp ((-θ : ℝ) * I)) - 1 / (cexp y + cexp (θ * I))) := by
  have h1 : (cexp y + cexp (θ * I)) * (cexp y + cexp ((-θ : ℝ) * I)) =
      ((Real.exp y ^ 2 + 2 * Real.exp y * Real.cos θ + 1 : ℝ) : ℂ) := by
    have e : cexp (θ * I) * cexp (-(θ : ℂ) * I) = 1 := by rw [← exp_add]; simp
    have hc : 2 * Complex.cos θ = cexp (θ * I) + cexp (-(θ : ℂ) * I) := by rw [two_cos]
    push_cast
    rw [← ofReal_exp]
    linear_combination (-((Real.exp y : ℝ) : ℂ)) * hc + e
  have hD : ((Real.exp y ^ 2 + 2 * Real.exp y * Real.cos θ + 1 : ℝ) : ℂ) ≠ 0 := by
    have hpos : 0 < Real.exp y ^ 2 + 2 * Real.exp y * Real.cos θ + 1 := by
      have := Real.sin_sq_add_cos_sq θ
      have hs : 0 < Real.sin θ ^ 2 := by positivity
      nlinarith [sq_nonneg (Real.exp y + Real.cos θ)]
    exact_mod_cast hpos.ne'
  have ha : cexp y + cexp (θ * I) ≠ 0 := fun h => hD (by rw [← h1, h, zero_mul])
  have hb : cexp y + cexp ((-θ : ℝ) * I) ≠ 0 := fun h => hD (by rw [← h1, h, mul_zero])
  have hs : cexp (θ * I) - cexp (-θ * I) ≠ 0 := by
    intro h
    apply hθ
    have := two_sin (θ : ℂ)
    have h2 : 2 * Complex.sin θ = 0 := by
      rw [this, show -(θ : ℂ) * I = -θ * I by ring]
      linear_combination (-I) * h
    have : Complex.sin θ = 0 := by linear_combination h2 / 2
    exact_mod_cast (ofReal_sin θ ▸ this)
  rw [show ((1 / (Real.exp y ^ 2 + 2 * Real.exp y * Real.cos θ + 1) : ℝ) : ℂ) =
    1 / ((Real.exp y ^ 2 + 2 * Real.exp y * Real.cos θ + 1 : ℝ) : ℂ) by push_cast; ring, ← h1]
  simp only [neg_mul, ofReal_neg] at ha hb hs ⊢
  field_simp
  ring

/-- `∫₀^∞ K(σ) σ^{-αs} dσ` in logarithmic variables, explicitly. -/
theorem Ts_eq (hα0 : 0 < α) (hα1 : α < 1) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ∫ x : ℝ, ((Real.exp x * Kp α (Real.exp x) : ℝ) : ℂ) * cexp (-(α * s) * x) =
      (1 / α : ℂ) * ((cexp (I * (1 - s - 1) * (Real.pi + (-(α * Real.pi)))) -
        cexp (I * (1 - s - 1) * (Real.pi + α * Real.pi))) / (1 - cexp (2 * Real.pi * I * (1 - s)))) := by
  set θ := α * Real.pi with hθdef
  have hpi := Real.pi_pos
  have hθ0 : 0 < θ := by positivity
  have hθπ : θ < Real.pi := by simp only [θ]; nlinarith
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have habs : |θ| < Real.pi := by rw [abs_of_pos hθ0]; exact hθπ
  have habs' : |(-θ)| < Real.pi := by rw [abs_neg]; exact habs
  set c : ℂ := 1 - s
  have hc0 : 0 < c.re := by simp [c]; linarith
  have hc1 : c.re < 1 := by simp [c]; linarith
  set G : ℝ → ℂ := fun y => cexp (c * y) *
    ((1 / (Real.exp y ^ 2 + 2 * Real.exp y * Real.cos θ + 1) : ℝ) : ℂ)
  -- pointwise form of the integrand
  have hpt : ∀ x : ℝ, ((Real.exp x * Kp α (Real.exp x) : ℝ) : ℂ) * cexp (-(α * s) * x) =
      ((Real.sin θ / Real.pi : ℝ) : ℂ) * G (α * x) := by
    intro x
    simp only [G, Kp, Dt]
    have e1 : Real.exp x ^ (α - 1) = Real.exp (α * x) / Real.exp x := by
      rw [← Real.exp_mul, ← Real.exp_sub]; ring_nf
    have e2 : Real.exp x ^ α = Real.exp (α * x) := by rw [← Real.exp_mul]; ring_nf
    rw [e1, e2]
    have e3 : cexp (-(↑α * s) * ↑x) = cexp (c * ((α * x : ℝ) : ℂ)) / cexp ((α * x : ℝ) : ℂ) := by
      rw [← exp_sub]; congr 1; simp only [c]; push_cast; ring
    rw [e3, ← ofReal_exp]
    have hx := Real.exp_pos x
    have hax := Real.exp_pos (α * x)
    have hD : 0 < Real.exp (α * x) ^ 2 + 2 * Real.exp (α * x) * 1 * Real.cos θ + 1 ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_nonneg (Real.exp (α * x) + Real.cos θ), sq_pos_of_pos hsin]
    push_cast
    have hD' : ((Real.exp (α * x) : ℂ) ^ 2 + 2 * (Real.exp (α * x) : ℂ) * 1 * (Real.cos θ : ℂ) + 1 ^ 2) ≠ 0 := by
      exact_mod_cast hD.ne'
    have hxc : (Real.exp x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have haxc : (Real.exp (α * x) : ℂ) ≠ 0 := by exact_mod_cast hax.ne'
    have hpic : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    field_simp
    rw [hθdef]; push_cast; ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, Measure.integral_comp_mul_left (fun y => G y) α]
  -- partial fractions
  have hG : ∀ y : ℝ, G y = (cexp (θ * I) - cexp (-θ * I))⁻¹ *
      (cexp (c * y) / (cexp y + cexp ((-θ : ℝ) * I)) - cexp (c * y) / (cexp y + cexp (θ * I))) := by
    intro y
    simp only [G]
    rw [partial_frac y θ hsin.ne']
    ring
  simp_rw [hG]
  rw [MeasureTheory.integral_const_mul, integral_sub (integrable_exp_div_exp_add hc0 hc1 habs')
    (integrable_exp_div_exp_add hc0 hc1 habs), int_exp_div_exp_add hc0 hc1 habs',
    int_exp_div_exp_add hc0 hc1 habs]
  -- algebra
  have h2s : cexp (θ * I) - cexp (-θ * I) = 2 * I * Real.sin θ := by
    have h := two_sin (θ : ℂ)
    rw [ofReal_sin]
    linear_combination (-I) * h + (cexp (θ * I) - cexp (-θ * I)) * I_sq
  have hsinc : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hsin.ne'
  have hpic : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα0.ne'
  rw [h2s, abs_inv, abs_of_pos hα0]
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
  rw [Complex.real_smul]
  generalize hD : 1 - cexp (2 * ↑Real.pi * I * c) = D at hne ⊢
  simp only [hθdef] at *
  push_cast at *
  field_simp


/-! ## The inner integrals -/

lemma integrable_inner_real (hα0 : 0 < α) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    Integrable fun x : ℝ => Real.exp (r * x) * Real.exp (-(σ * Real.exp (x / α))) := by
  have h1 : Integrable fun y : ℝ => Real.exp (α * r * y) * Real.exp (-(σ * Real.exp y)) := by
    have := (integrable_comp_exp (fun t : ℝ => t ^ (α * r - 1) * Real.exp (-(σ * t)))).2
      (InverseProblemsLean.Fractional.integrableOn_rpow_mul_exp_neg (by nlinarith) hσ)
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul]
    rw [← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have h2 := h1.comp_div hα0.ne'
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp only
  congr 2; field_simp

lemma integral_inner_real (hα0 : 0 < α) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    ∫ x : ℝ, Real.exp (r * x) * Real.exp (-(σ * Real.exp (x / α))) =
      α * (σ ^ (-(α * r)) * Real.Gamma (α * r)) := by
  have h := Measure.integral_comp_mul_left
    (fun x : ℝ => Real.exp (r * x) * Real.exp (-(σ * Real.exp (x / α)))) α
  rw [abs_inv, abs_of_pos hα0, smul_eq_mul] at h
  have h2 : ∫ y : ℝ, Real.exp (r * (α * y)) * Real.exp (-(σ * Real.exp (α * y / α))) =
      σ ^ (-(α * r)) * Real.Gamma (α * r) := by
    have := integral_comp_exp (fun t : ℝ => t ^ (α * r - 1) * Real.exp (-(σ * t)))
    rw [InverseProblemsLean.Fractional.integral_rpow_mul_exp_neg (by nlinarith) hσ,
      show α * r - 1 + 1 = α * r by ring] at this
    rw [← this]
    congr 1; funext y
    simp only [smul_eq_mul]
    rw [mul_div_cancel_left₀ _ hα0.ne', ← Real.exp_mul, ← mul_assoc, ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [h2] at h
  rw [show (∫ x : ℝ, Real.exp (r * x) * Real.exp (-(σ * Real.exp (x / α)))) =
    α * (α⁻¹ * ∫ x : ℝ, Real.exp (r * x) * Real.exp (-(σ * Real.exp (x / α)))) by field_simp, ← h]

lemma integral_inner (hα0 : 0 < α) {s : ℂ} (hs0 : 0 < s.re) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, cexp (s * x) * ((Real.exp (-(σ * Real.exp (x / α))) : ℝ) : ℂ) =
      α * ((1 / (σ : ℂ)) ^ (α * s) * Gamma (α * s)) := by
  have h := Measure.integral_comp_mul_left
    (fun x : ℝ => cexp (s * x) * ((Real.exp (-(σ * Real.exp (x / α))) : ℝ) : ℂ)) α
  rw [abs_inv, abs_of_pos hα0, real_smul] at h
  have h2 : ∫ y : ℝ, cexp (s * ((α * y : ℝ) : ℂ)) * ((Real.exp (-(σ * Real.exp (α * y / α))) : ℝ) : ℂ) =
      (1 / (σ : ℂ)) ^ (α * s) * Gamma (α * s) := by
    have hre : 0 < ((α : ℂ) * s).re := by simp; positivity
    have := integral_comp_exp (fun t : ℝ => (t : ℂ) ^ ((α : ℂ) * s - 1) * cexp (-(σ * t)))
    rw [integral_cpow_mul_exp_neg_mul_Ioi hre hσ] at this
    rw [← this]
    congr 1; funext y
    rw [real_smul, mul_div_cancel_left₀ _ hα0.ne', ofReal_exp, ofReal_exp,
      cpow_def_of_ne_zero (exp_ne_zero _), log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
    rw [← mul_assoc, ← exp_add, ← exp_add, ← exp_add]
    push_cast
    congr 1; ring
  have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα0.ne'
  have key : (∫ x : ℝ, cexp (s * x) * ((Real.exp (-(σ * Real.exp (x / α))) : ℝ) : ℂ)) =
      (α : ℂ) * ∫ y : ℝ, cexp (s * ((α * y : ℝ) : ℂ)) *
        ((Real.exp (-(σ * Real.exp (α * y / α))) : ℝ) : ℂ) := by
    rw [h]; push_cast; field_simp
  rw [key, h2]

end InverseProblemsLean.Hankel
