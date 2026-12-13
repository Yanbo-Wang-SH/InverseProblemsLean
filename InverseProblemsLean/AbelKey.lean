import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Abel kernel integral

`∫_b^e p dp / (√(e²-p²) √(p²-b²)) = π/2` for `0 ≤ b < e` (an antiderivative is
`½ arcsin((2p² - e² - b²)/(e² - b²))`).  This is the identity behind the inversion of the Abel
transform and the Herglotz–Wiechert formula; here also in `lintegral` form.
-/

open Real Set MeasureTheory intervalIntegral

namespace InverseProblemsLean.Abel

/-- the kernel `p / (√(e²-p²) √(p²-b²))` -/
noncomputable def ker (b e p : ℝ) : ℝ := p / (√(e ^ 2 - p ^ 2) * √(p ^ 2 - b ^ 2))

/-- the antiderivative -/
noncomputable def Fk (b e p : ℝ) : ℝ := arcsin ((2 * p ^ 2 - e ^ 2 - b ^ 2) / (e ^ 2 - b ^ 2)) / 2

lemma alg1 {x y c p : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    1 / (2 * x * y / c) * (4 * p / c) / 2 = p / (x * y) := by
  field_simp; ring

lemma hasDerivAt_Fk {b e p : ℝ} (hb : 0 ≤ b) (hbp : b < p) (hpe : p < e) :
    HasDerivAt (Fk b e) (ker b e p) p := by
  have hp : 0 < p := lt_of_le_of_lt hb hbp
  have hAB : 0 < e ^ 2 - b ^ 2 := by nlinarith
  have h1 : 0 < e ^ 2 - p ^ 2 := by nlinarith
  have h2 : 0 < p ^ 2 - b ^ 2 := by nlinarith
  obtain ⟨u, hu⟩ : ∃ u, u = (2 * p ^ 2 - e ^ 2 - b ^ 2) / (e ^ 2 - b ^ 2) := ⟨_, rfl⟩
  have hu1 : u ≠ 1 := by
    rw [hu, Ne, div_eq_one_iff_eq hAB.ne']; intro h; linarith
  have hum : u ≠ -1 := by
    rw [hu, Ne, div_eq_iff hAB.ne']; intro h; linarith
  have hd : HasDerivAt (fun p : ℝ => (2 * p ^ 2 - e ^ 2 - b ^ 2) / (e ^ 2 - b ^ 2))
      (4 * p / (e ^ 2 - b ^ 2)) p := by
    have := (((hasDerivAt_pow 2 p).const_mul 2).sub_const (e ^ 2)).sub_const (b ^ 2)
      |>.div_const (e ^ 2 - b ^ 2)
    convert this using 1; push_cast; ring
  rw [hu] at hum hu1
  have ha := hasDerivAt_arcsin hum hu1
  have h := HasDerivAt.comp (h₂ := arcsin) (h := fun p : ℝ => (2 * p ^ 2 - e ^ 2 - b ^ 2) / (e ^ 2 - b ^ 2))
    p ha hd
  rw [← hu] at h
  have hs1 : 0 < √(e ^ 2 - p ^ 2) := sqrt_pos.2 h1
  have hs2 : 0 < √(p ^ 2 - b ^ 2) := sqrt_pos.2 h2
  have hs : √(1 - u ^ 2) = 2 * √(e ^ 2 - p ^ 2) * √(p ^ 2 - b ^ 2) / (e ^ 2 - b ^ 2) := by
    have e1 : 1 - u ^ 2 = (2 * √(e ^ 2 - p ^ 2) * √(p ^ 2 - b ^ 2) / (e ^ 2 - b ^ 2)) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, sq_sqrt h1.le, sq_sqrt h2.le, hu, div_pow]
      rw [eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
      ring
    rw [e1, sqrt_sq (by positivity)]
  have h' := h.div_const 2
  rw [hs, alg1 hs1 hs2 hAB] at h'
  exact h'

lemma ker_nonneg {b e p : ℝ} (hp : 0 ≤ p) : 0 ≤ ker b e p := by
  unfold ker; positivity

lemma cont_Fk (b e : ℝ) : Continuous (Fk b e) := by
  unfold Fk; fun_prop

/-- **the Abel kernel integral** -/
theorem integral_ker {b e : ℝ} (hb : 0 ≤ b) (hbe : b < e) :
    ∫ p in b..e, ker b e p = π / 2 ∧ IntegrableOn (ker b e) (Ioc b e) := by
  have hderiv : ∀ x ∈ Ioo b e, HasDerivAt (Fk b e) (ker b e x) x :=
    fun x hx => hasDerivAt_Fk hb hx.1 hx.2
  have hint := integrableOn_deriv_of_nonneg (cont_Fk b e).continuousOn hderiv
    (fun x hx => ker_nonneg (hb.trans hx.1.le))
  refine ⟨?_, hint⟩
  rw [integral_eq_sub_of_hasDerivAt_of_le hbe.le (cont_Fk b e).continuousOn hderiv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbe.le).2 hint)]
  have hAB : e ^ 2 - b ^ 2 ≠ 0 := by nlinarith
  have e1 : (2 * e ^ 2 - e ^ 2 - b ^ 2) / (e ^ 2 - b ^ 2) = 1 := by
    rw [div_eq_one_iff_eq hAB]; ring
  have e2 : (2 * b ^ 2 - e ^ 2 - b ^ 2) / (e ^ 2 - b ^ 2) = -1 := by
    rw [div_eq_iff hAB]; ring
  unfold Fk
  rw [e1, e2, arcsin_one, arcsin_neg, arcsin_one]; ring

/-- the `lintegral` form -/
theorem lintegral_ker {b e : ℝ} (hb : 0 ≤ b) (hbe : b < e) :
    ∫⁻ p in Ioo b e, ENNReal.ofReal (ker b e p) = ENNReal.ofReal (π / 2) := by
  obtain ⟨h1, h2⟩ := integral_ker hb hbe
  rw [← h1, intervalIntegral.integral_of_le hbe.le, ofReal_integral_eq_lintegral_ofReal h2
    (ae_restrict_of_forall_mem measurableSet_Ioc fun p hp => ker_nonneg (hb.trans hp.1.le)),
    restrict_Ioo_eq_restrict_Ioc]

end InverseProblemsLean.Abel
