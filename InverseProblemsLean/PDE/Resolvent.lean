import InverseProblemsLean.PDE.Radiation

/-!
# The resolvent estimate for nontrapping media ([GPS, Theorem 2.19(ii)])

Let `N = n²` be `C¹`, `N = 1` outside `B_{R₀}`, `N ≤ N_max` and `2N + x·∇N ≥ μ` (nontrapping).
For `k ≥ 1` and an outgoing `v = a + ib ∈ C²` with `(Δ + k²N) v = −f`, `f` continuous and
supported in `B_{R₀}`:
`∫_{B_R} |∇v|² + k² ∫_{B_R} |v|² ≤ C ∫_{B_R} |f|²`,
with `R > R₀` and `C` depending only on `μ`, `N_max`, `R₀` (`resolvent_estimate`).

Proof ([GPS]): the Morawetz identity on `B_R` with the multiplier `x·∇v − 2ikRv + ((1+c₀)/2) v`;
the boundary term on `∂B_R` is `≤ 0` (`gps_boundary`), and `(2 − c₀)N + x·∇N ≥ μ/2` for small `c₀`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma mQ_congr_N {k : ℝ} {β N N' α a b : E → ℝ} {x : E} (h : N x = N' x) :
    mQ k β N α a b x = mQ k β N' α a b x := by
  simp only [mQ, mW, h]

/-- the pointwise inequality behind the resolvent estimate -/
lemma res_pointwise {m c0 mu R k gS V FF Pa Pb fa fb K2 divQ : ℝ} (hm : 0 < m) (hmc : m ≤ c0)
    (hmu : m ≤ mu / 2) (hR : 0 < R) (hgS : 0 ≤ gS) (hV : 0 ≤ V) (hFF : FF = fa ^ 2 + fb ^ 2)
    (hP : Pa ^ 2 + Pb ^ 2 ≤ 3 * R ^ 2 * gS + 15 * R ^ 2 * k ^ 2 * V) (hK2 : mu / 2 ≤ K2)
    (hdiv : divQ = 2 * (Pa * -fa + Pb * -fb) + c0 * gS + K2 * k ^ 2 * V) :
    m / 2 * (gS + k ^ 2 * V) ≤ divQ + 30 * R ^ 2 / m * FF := by
  set ε := m / (30 * R ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  have hy1 : 2 * (Pa * fa) ≤ ε * Pa ^ 2 + fa ^ 2 / ε := by
    have := sq_nonneg (ε * Pa - fa)
    have e : ε * Pa ^ 2 + fa ^ 2 / ε - 2 * (Pa * fa) = (ε * Pa - fa) ^ 2 / ε := by
      field_simp; ring
    have : 0 ≤ (ε * Pa - fa) ^ 2 / ε := by positivity
    linarith
  have hy2 : 2 * (Pb * fb) ≤ ε * Pb ^ 2 + fb ^ 2 / ε := by
    have e : ε * Pb ^ 2 + fb ^ 2 / ε - 2 * (Pb * fb) = (ε * Pb - fb) ^ 2 / ε := by
      field_simp; ring
    have : 0 ≤ (ε * Pb - fb) ^ 2 / ε := by positivity
    linarith
  have hk2V : 0 ≤ k ^ 2 * V := by positivity
  have h1 : ε * (Pa ^ 2 + Pb ^ 2) ≤ m / 10 * gS + m / 2 * (k ^ 2 * V) := by
    have := mul_le_mul_of_nonneg_left hP hε0.le
    have e : ε * (3 * R ^ 2 * gS + 15 * R ^ 2 * k ^ 2 * V) = m / 10 * gS + m / 2 * (k ^ 2 * V) := by
      rw [hε]; field_simp; ring
    linarith
  have h2 : (fa ^ 2 + fb ^ 2) / ε = 30 * R ^ 2 / m * FF := by rw [hFF, hε]; field_simp
  have h3 : m * gS ≤ c0 * gS := mul_le_mul_of_nonneg_right hmc hgS
  have h4 : m * (k ^ 2 * V) ≤ K2 * k ^ 2 * V := by
    have : m ≤ K2 := hmu.trans hK2
    nlinarith
  have h5 : fa ^ 2 / ε + fb ^ 2 / ε = (fa ^ 2 + fb ^ 2) / ε := by ring
  nlinarith


lemma sq_add3_le (p q r : ℝ) : (p + q + r) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := by
  nlinarith [sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (p - r)]

lemma mP_bound {k R c : ℝ} {a b : E → ℝ} {x : E} (hk : 1 ≤ k) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R)
    (hc : |c| ≤ 1) :
    mPa k (fun _ => 2 * R) (fun _ => c) a b x ^ 2 + mPb k (fun _ => 2 * R) (fun _ => c) a b x ^ 2 ≤
      3 * R ^ 2 * (gradSq a x + gradSq b x) + 15 * R ^ 2 * k ^ 2 * (a x ^ 2 + b x ^ 2) := by
  have ha : |fderiv ℝ a x x| ≤ ‖gradv a x‖ * R := by
    rw [← gradv_inner]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hb : |fderiv ℝ b x x| ≤ ‖gradv b x‖ * R := by
    rw [← gradv_inner]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have ha2 : (fderiv ℝ a x x) ^ 2 ≤ R ^ 2 * gradSq a x := by
    rw [← norm_gradv_sq]
    have := sq_le_sq' (neg_le_of_abs_le ha) (le_of_abs_le ha)
    nlinarith
  have hb2 : (fderiv ℝ b x x) ^ 2 ≤ R ^ 2 * gradSq b x := by
    rw [← norm_gradv_sq]
    have := sq_le_sq' (neg_le_of_abs_le hb) (le_of_abs_le hb)
    nlinarith
  have hc2 : c ^ 2 ≤ 1 := by nlinarith [sq_abs c, abs_nonneg c]
  have hRk : 1 ≤ R ^ 2 * k ^ 2 := by
    have h1 : 1 ≤ R ^ 2 := by nlinarith
    have h2 : 1 ≤ k ^ 2 := by nlinarith
    nlinarith
  have e1 := sq_add3_le (fderiv ℝ a x x) (k * (2 * R) * b x) (c * a x)
  have e2 := sq_add3_le (fderiv ℝ b x x) (-(k * (2 * R) * a x)) (c * b x)
  simp only [mPa, mPb]
  have f1 : (fderiv ℝ b x x - k * (2 * R) * a x + c * b x) =
      fderiv ℝ b x x + -(k * (2 * R) * a x) + c * b x := by ring
  rw [f1]
  have g1 : (c * a x) ^ 2 ≤ R ^ 2 * k ^ 2 * a x ^ 2 := by
    rw [mul_pow]; nlinarith [sq_nonneg (a x)]
  have g2 : (c * b x) ^ 2 ≤ R ^ 2 * k ^ 2 * b x ^ 2 := by
    rw [mul_pow]; nlinarith [sq_nonneg (b x)]
  nlinarith

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **the resolvent estimate** ([GPS, Theorem 2.19(ii)]), for outgoing `C²` solutions -/
theorem resolvent_estimate (hd : finrank ℝ E = 3) (μ : Measure E) [μ.IsAddHaarMeasure]
    {mu Nmax R0 : ℝ} (hmu : 0 < mu) (hNmax : 0 < Nmax) (hR0 : 0 < R0) :
    ∃ R C : ℝ, R0 < R ∧ 0 ≤ C ∧ ∀ k : ℝ, 1 ≤ k → ∀ (N a b fa fb : E → ℝ), ContDiff ℝ 1 N →
    (∀ x, R0 < ‖x‖ → N x = 1) → (∀ x, N x ≤ Nmax) → (∀ x, mu ≤ 2 * N x + fderiv ℝ N x x) →
    ContDiff ℝ 2 a → ContDiff ℝ 2 b → Continuous fa → Continuous fb →
    (∀ x, Δ a x + k ^ 2 * N x * a x = -fa x) → (∀ x, Δ b x + k ^ 2 * N x * b x = -fb x) →
    (∀ x, R0 < ‖x‖ → fa x = 0 ∧ fb x = 0) → Outgoing k a b →
    ∫ x in ball (0 : E) R, (gradSq a x + gradSq b x) ∂μ +
        k ^ 2 * ∫ x in ball (0 : E) R, (a x ^ 2 + b x ^ 2) ∂μ ≤
      C * ∫ x in ball (0 : E) R, (fa x ^ 2 + fb x ^ 2) ∂μ := by
  obtain ⟨D, hD0, hD⟩ := exists_deriv_sT_bound
  set c0 := min 1 (mu / (2 * Nmax)) with hc0
  have hc0p : 0 < c0 := lt_min one_pos (by positivity)
  have hc01 : c0 ≤ 1 := min_le_left _ _
  have hc0N : c0 * Nmax ≤ mu / 2 := by
    have : c0 ≤ mu / (2 * Nmax) := min_le_right _ _
    calc c0 * Nmax ≤ mu / (2 * Nmax) * Nmax := mul_le_mul_of_nonneg_right this hNmax.le
      _ = mu / 2 := by field_simp
  set m := min c0 (mu / 2) with hm
  have hm0 : 0 < m := lt_min hc0p (by positivity)
  set R := max (2 * R0) (max 1 (D / Real.sqrt c0)) + 1 with hRdef
  have hR1 : 1 ≤ R := by have := le_max_left 1 (D / Real.sqrt c0); have := le_max_right (2 * R0) (max 1 (D / Real.sqrt c0)); linarith
  have hRR0 : R0 < R := by have := le_max_left (2 * R0) (max 1 (D / Real.sqrt c0)); linarith
  have hRD : D / Real.sqrt c0 ≤ R := by
    have := le_max_right 1 (D / Real.sqrt c0); have := le_max_right (2 * R0) (max 1 (D / Real.sqrt c0)); linarith
  have hR0' : 0 < R := by linarith
  refine ⟨R, 60 * R ^ 2 / m ^ 2, hRR0, by positivity, ?_⟩
  intro k hk N a b fa fb hN hN1 hNmax' hNT ha hb hfa hfb hLa hLb hf0 hout
  have hkR : (4 * D / (3 * R)) ^ 2 ≤ 4 * c0 * k ^ 2 := by
    have hs : 0 < Real.sqrt c0 := Real.sqrt_pos.2 hc0p
    have h1 : D ≤ R * Real.sqrt c0 := by rwa [div_le_iff₀ hs] at hRD
    have h2 : 4 * D / (3 * R) ≤ 4 / 3 * Real.sqrt c0 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h3 : 0 ≤ 4 * D / (3 * R) := by positivity
    have h4 : (4 * D / (3 * R)) ^ 2 ≤ (4 / 3 * Real.sqrt c0) ^ 2 := pow_le_pow_left₀ h3 h2 2
    have h5 : (4 / 3 * Real.sqrt c0) ^ 2 = 16 / 9 * c0 := by
      rw [mul_pow, Real.sq_sqrt hc0p.le]; norm_num
    have h6 : 1 ≤ k ^ 2 := by nlinarith
    nlinarith
  have hL : ∀ x : E, R0 < ‖x‖ → Δ a x + k ^ 2 * a x = 0 ∧ Δ b x + k ^ 2 * b x = 0 := by
    intro x hx
    have e1 := hLa x; have e2 := hLb x
    rw [hN1 x hx, mul_one, (hf0 x hx).1, neg_zero] at e1
    rw [hN1 x hx, mul_one, (hf0 x hx).2, neg_zero] at e2
    exact ⟨e1, e2⟩
  have hgb := gps_boundary μ hd hD hR0 hRR0 hc0p hc01 hkR ha hb hL hout
  set Q := mQ k (fun _ => 2 * R) N (fun _ => (1 + c0) / 2) a b with hQdef
  have hQ : ContDiff ℝ 1 Q := contDiff_mQ ha hb hN contDiff_const contDiff_const k
  have hdivQ : ∫ x in ball (0 : E) R, divg Q x ∂μ ≤ 0 := by
    rw [divergence_ballR μ hQ hR0', hd]
    norm_num
    have e : ∫ θ : sphere (0 : E) 1, ⟪Q (R • (θ : E)), θ⟫_ℝ ∂μ.toSphere =
        ∫ θ : sphere (0 : E) 1, ⟪mQ k (fun _ => 2 * R) (fun _ => 1) (fun _ => (1 + c0) / 2) a b
          (R • (θ : E)), θ⟫_ℝ ∂μ.toSphere := by
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      simp only [hQdef]
      rw [mQ_congr_N (N' := fun _ => (1:ℝ)) (hN1 _ (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0', norm_eq_of_mem_sphere θ, mul_one]
        exact hRR0))]
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hgb
  -- the pointwise inequality
  have hpt : ∀ x ∈ ball (0 : E) R, m / 2 * ((gradSq a x + gradSq b x) + k ^ 2 * (a x ^ 2 + b x ^ 2)) ≤
      divg Q x + 30 * R ^ 2 / m * (fa x ^ 2 + fb x ^ 2) := by
    intro x hx
    have hxR : ‖x‖ ≤ R := (mem_ball_zero_iff.1 hx).le
    have hα1 : |(1 + c0) / 2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    refine res_pointwise (Pa := mPa k (fun _ => 2 * R) (fun _ => (1 + c0) / 2) a b x)
      (Pb := mPb k (fun _ => 2 * R) (fun _ => (1 + c0) / 2) a b x) (fa := fa x) (fb := fb x)
      (K2 := (3 - 2 * ((1 + c0) / 2)) * N x + fderiv ℝ N x x) (c0 := c0) (mu := mu)
      hm0 (min_le_left _ _) (min_le_right _ _) hR0'
      (add_nonneg (by rw [← norm_gradv_sq]; positivity) (by rw [← norm_gradv_sq]; positivity))
      (by positivity) rfl (mP_bound hk hR1 hxR hα1) ?_ ?_
    · have := hNT x
      have h2 : c0 * N x ≤ c0 * Nmax := mul_le_mul_of_nonneg_left (hNmax' x) hc0p.le
      nlinarith
    · rw [hQdef, morawetz_identity ha hb hN contDiff_const contDiff_const k x, hd, hLa x, hLb x]
      have z : ∀ c : ℝ, fderiv ℝ (fun _ : E => c) x = 0 := fun c => fderiv_const_apply c
      rw [z, z]
      simp only [ContinuousLinearMap.zero_apply]
      push_cast
      ring
  -- integrate
  have hcont1 : Continuous fun x => gradSq a x + gradSq b x :=
    (contDiff_gradSq ha).continuous.add (contDiff_gradSq hb).continuous
  have hcont2 : Continuous fun x => a x ^ 2 + b x ^ 2 :=
    (ha.continuous.pow 2).add (hb.continuous.pow 2)
  have hcont3 : Continuous fun x => fa x ^ 2 + fb x ^ 2 := (hfa.pow 2).add (hfb.pow 2)
  have hi1 := integrableOn_ball_of_continuous μ hcont1 R
  have hi2 := integrableOn_ball_of_continuous μ hcont2 R
  have hi3 := integrableOn_ball_of_continuous μ hcont3 R
  have hi4 := integrableOn_ball_of_continuous μ (continuous_divg hQ) R
  have hmono := setIntegral_mono_on ((hi1.add (hi2.const_mul (k ^ 2))).const_mul (m / 2))
    (hi4.add (hi3.const_mul (30 * R ^ 2 / m))) measurableSet_ball hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add hi1 (hi2.const_mul _), integral_const_mul,
    integral_add hi4 (hi3.const_mul _), integral_const_mul] at hmono
  have hdq := hdivQ
  have key : m / 2 * (∫ x in ball (0 : E) R, (gradSq a x + gradSq b x) ∂μ +
      k ^ 2 * ∫ x in ball (0 : E) R, (a x ^ 2 + b x ^ 2) ∂μ) ≤
      30 * R ^ 2 / m * ∫ x in ball (0 : E) R, (fa x ^ 2 + fb x ^ 2) ∂μ := by linarith
  have e : 60 * R ^ 2 / m ^ 2 * ∫ x in ball (0 : E) R, (fa x ^ 2 + fb x ^ 2) ∂μ =
      2 / m * (30 * R ^ 2 / m * ∫ x in ball (0 : E) R, (fa x ^ 2 + fb x ^ 2) ∂μ) := by
    field_simp; ring
  rw [e]
  have h2m : 0 < 2 / m := by positivity
  calc _ = 2 / m * (m / 2 * (∫ x in ball (0 : E) R, (gradSq a x + gradSq b x) ∂μ +
        k ^ 2 * ∫ x in ball (0 : E) R, (a x ^ 2 + b x ^ 2) ∂μ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key h2m.le

end InverseProblemsLean.PDE
