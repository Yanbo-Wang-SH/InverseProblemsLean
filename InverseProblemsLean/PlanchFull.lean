import InverseProblemsLean.PlanchCrude
import InverseProblemsLean.PlanchCS

/-! # integrability and the full four-term bound -/

open MeasureTheory Set FourierTransform
open scoped Real ENNReal

namespace InverseProblemsLean.PlanchVar

lemma memLp_fourier {G : ℝ → ℂ} (h1 : Integrable G) (h2 : MemLp G 2) : MemLp (𝓕 G) 2 :=
  (Lp.memLp _).ae_eq (Plancherel.fourier_toLp_ae_eq h1 h2)

lemma integrable_fourier_sq {G : ℝ → ℂ} (h1 : Integrable G) (h2 : MemLp G 2) :
    Integrable (fun ξ => ‖𝓕 G ξ‖ ^ 2) := by
  have hm := memLp_fourier h1 h2
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm

/-- the oscillatory integral of an `L¹ ∩ L²` function is square integrable in `k`. -/
lemma integrable_osc_sq {G : ℝ → ℂ} (h1 : Integrable G) (h2 : MemLp G 2) :
    Integrable (fun k : ℝ => ‖∫ θ : ℝ, Complex.exp (Complex.I * k * θ) * G θ‖ ^ 2) := by
  have hosc : ∀ k : ℝ, ∫ θ : ℝ, Complex.exp (Complex.I * k * θ) * G θ = 𝓕 G (-(2 * π)⁻¹ * k) := by
    intro k
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; funext θ
    rw [smul_eq_mul]; congr 2
    push_cast; field_simp
  simp_rw [hosc]
  exact (integrable_fourier_sq h1 h2).comp_mul_left' (neg_ne_zero.2 (inv_ne_zero (by positivity)))

/-- integrability companion of `planch_var`. -/
theorem planch_var_int {a b m : ℝ} (hm : 0 < m) {φ φ' : ℝ → ℝ}
    (hφ : ∀ s ∈ Ioo a b, HasDerivAt φ (φ' s) s) (hm' : ∀ s ∈ Ioo a b, m ≤ φ' s)
    {g : ℝ → ℂ} (hg1 : IntegrableOn g (Ioo a b))
    (hg2 : IntegrableOn (fun s => ‖g s‖ ^ 2) (Ioo a b)) :
    Integrable (fun k : ℝ => ‖∫ s in Ioo a b, g s * Complex.exp (Complex.I * k * φ s)‖ ^ 2) := by
  set S := Ioo a b
  have hpos : ∀ s ∈ S, 0 < φ' s := fun s hs => lt_of_lt_of_le hm (hm' s hs)
  have hmono : StrictMonoOn φ S := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo a b)
    · exact fun s hs => (hφ s hs).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      intro s hs; rw [(hφ s hs).deriv]; exact hpos s hs
  have hinj : InjOn φ S := hmono.injOn
  have hφW : ∀ s ∈ S, HasDerivWithinAt φ (φ' s) S s := fun s hs => (hφ s hs).hasDerivWithinAt
  have hSm : MeasurableSet (φ '' S) := measurableSet_Ioo.image_of_monotoneOn hmono.monotoneOn
  set ψ := Function.invFunOn φ S
  have hψ : ∀ s ∈ S, ψ (φ s) = s := fun s hs => hinj.leftInvOn_invFunOn hs
  set G0 : ℝ → ℂ := fun θ => g (ψ θ) / ((φ' (ψ θ) : ℝ) : ℂ)
  set G : ℝ → ℂ := (φ '' S).indicator G0
  -- pull-back identities
  have hpull : ∀ s ∈ S, |φ' s| • G0 (φ s) = g s := by
    intro s hs
    have h0 : φ' s ≠ 0 := (hpos s hs).ne'
    simp only [G0, hψ s hs, abs_of_pos (hpos s hs), Complex.real_smul]
    field_simp
  -- integrability of G
  have hG0int : IntegrableOn G0 (φ '' S) := by
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hφW hinj]
    exact hg1.congr_fun (fun s hs => (hpull s hs).symm) measurableSet_Ioo
  have hGint : Integrable G := (integrable_indicator_iff hSm).2 hG0int
  -- the pulled-back square
  have hsqpull : ∀ s ∈ S, |φ' s| • ‖G0 (φ s)‖ ^ 2 = ‖g s‖ ^ 2 / deriv φ s := by
    intro s hs
    have h0 : φ' s ≠ 0 := (hpos s hs).ne'
    rw [(hφ s hs).deriv]
    simp only [G0, hψ s hs, abs_of_pos (hpos s hs), smul_eq_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (hpos s hs).le]
    field_simp
  have hgd : IntegrableOn (fun s => ‖g s‖ ^ 2 / deriv φ s) S := by
    have hmeas : AEStronglyMeasurable (fun s => ‖g s‖ ^ 2 / deriv φ s) (volume.restrict S) := by
      have := hg2.aestronglyMeasurable.mul (measurable_deriv φ).inv.aestronglyMeasurable
      refine this.congr (Filter.Eventually.of_forall fun s => ?_)
      simp [div_eq_mul_inv]
    refine (hg2.const_mul (1 / m)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [(hφ s hs).deriv, Real.norm_eq_abs, abs_of_nonneg (by have := hpos s hs; positivity)]
    calc ‖g s‖ ^ 2 / φ' s ≤ ‖g s‖ ^ 2 / m :=
          div_le_div_of_nonneg_left (by positivity) hm (hm' s hs)
      _ = 1 / m * ‖g s‖ ^ 2 := by ring
  have hG0sq : IntegrableOn (fun θ => ‖G0 θ‖ ^ 2) (φ '' S) := by
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hφW hinj]
    exact hgd.congr_fun (fun s hs => (hsqpull s hs).symm) measurableSet_Ioo
  have hGsq_eq : (fun θ => ‖G θ‖ ^ 2) = (φ '' S).indicator (fun θ => ‖G0 θ‖ ^ 2) := by
    funext θ
    by_cases h : θ ∈ φ '' S
    · simp [G, indicator_of_mem h]
    · simp [G, indicator_of_notMem h]
  have hGmem : MemLp G 2 := by
    rw [memLp_two_iff_integrable_sq_norm hGint.aestronglyMeasurable, hGsq_eq]
    exact (integrable_indicator_iff hSm).2 hG0sq
  have hosc : ∀ k : ℝ, ∫ s in S, g s * Complex.exp (Complex.I * k * φ s) =
      𝓕 G (-(2 * π)⁻¹ * k) := by
    intro k
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h1 : ∫ s in S, g s * Complex.exp (Complex.I * k * φ s) =
        ∫ θ in φ '' S, G0 θ * Complex.exp (Complex.I * k * θ) := by
      rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφW hinj]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      rw [← hpull s hs]
      simp only [Complex.real_smul]
      ring
    rw [h1, ← integral_indicator hSm]
    congr 1; funext θ
    by_cases h : θ ∈ φ '' S
    · rw [indicator_of_mem h]
      simp only [G, indicator_of_mem h, smul_eq_mul]
      rw [mul_comm]; congr 1; congr 1
      push_cast; field_simp
    · rw [indicator_of_notMem h]; simp [G, indicator_of_notMem h]
  simp_rw [hosc]
  exact (integrable_fourier_sq hGint hGmem).comp_mul_left' (neg_ne_zero.2 (inv_ne_zero (by positivity)))

lemma norm_cexp_I_mul (k x : ℝ) : ‖Complex.exp (Complex.I * k * x)‖ = 1 := by
  rw [show Complex.I * (k:ℂ) * (x:ℂ) = ((k * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- lintegral form of `plancherel_exp_crude`. -/
lemma lint_osc_crude {G : ℝ → ℂ} {a ℓ B : ℝ} (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B)
    (hm : AEStronglyMeasurable G) (hsupp : ∀ θ, θ ∉ Icc a (a + ℓ) → G θ = 0)
    (hbd : ∀ θ, ‖G θ‖ ≤ B) :
    ∫⁻ k : ℝ, ‖∫ θ : ℝ, Complex.exp (Complex.I * k * θ) * G θ‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * π * (ℓ * B ^ 2)) := by
  have hind : G = (Icc a (a + ℓ)).indicator G := by
    funext θ; by_cases h : θ ∈ Icc a (a + ℓ)
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hsupp θ h]
  have hI : IntegrableOn G (Icc a (a + ℓ)) :=
    Measure.integrableOn_of_bounded (M := B) measure_Icc_lt_top.ne hm
      (Filter.Eventually.of_forall hbd)
  have h1 : Integrable G := by rw [hind]; exact (integrable_indicator_iff measurableSet_Icc).2 hI
  have h2 : MemLp G 2 := by
    rw [hind]
    exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2
      (MemLp.of_bound hm.restrict B (Filter.Eventually.of_forall hbd))
  have hint := integrable_osc_sq h1 h2
  calc ∫⁻ k : ℝ, ‖∫ θ : ℝ, Complex.exp (Complex.I * k * θ) * G θ‖ₑ ^ 2
      = ∫⁻ k : ℝ, ENNReal.ofReal (‖∫ θ : ℝ, Complex.exp (Complex.I * k * θ) * G θ‖ ^ 2) :=
        lintegral_congr fun k => by
          rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    _ = ENNReal.ofReal (∫ k : ℝ, ‖∫ θ : ℝ, Complex.exp (Complex.I * k * θ) * G θ‖ ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun k => by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (plancherel_exp_crude hℓ hB hm hsupp hbd)

lemma norm_osc_le {K : ℝ → ℂ} {c ℓ Θ : ℝ} (hℓ : 0 ≤ ℓ)
    (hs : ∀ σ, σ ∉ Icc c (c + ℓ) → K σ = 0) (hb : ∀ σ, ‖K σ‖ ≤ Θ) (k : ℝ) :
    ‖∫ σ : ℝ, Complex.exp (Complex.I * k * σ) * K σ‖ ≤ ℓ * Θ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc c (c + ℓ)) fun σ hσ => by
    rw [hs σ hσ, mul_zero]]
  calc ‖∫ σ in Icc c (c + ℓ), Complex.exp (Complex.I * k * σ) * K σ‖
      ≤ Θ * volume.real (Icc c (c + ℓ)) :=
        norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun σ _ => by
          rw [norm_mul, norm_cexp_I_mul, one_mul]; exact hb σ
    _ = ℓ * Θ := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring

lemma measurable_osc {K : ℝ → ℝ → ℂ} (hK : Measurable (Function.uncurry K)) :
    Measurable (Function.uncurry fun s (k : ℝ) => ∫ σ : ℝ, Complex.exp (Complex.I * k * σ) * K s σ) := by
  have hf : Measurable (fun p : (ℝ × ℝ) × ℝ => Complex.exp (Complex.I * p.1.2 * p.2) * K p.1.1 p.2) :=
    (Complex.measurable_exp.comp ((measurable_const.mul
      (Complex.measurable_ofReal.comp (measurable_snd.comp measurable_fst))).mul
      (Complex.measurable_ofReal.comp measurable_snd))).mul
      (hK.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma sq_sum4_le (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
    sq_nonneg (b - d), sq_nonneg (c - d)]

/-- a parametric integral `k ↦ ∫_S g(s) G(s,k) ds` is a.e.-strongly measurable -/
lemma aesm_param {S : Set ℝ} {g : ℝ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict S))
    {G : ℝ → ℝ → ℂ} (hG : Measurable (Function.uncurry G)) :
    AEStronglyMeasurable (fun k => ∫ s in S, g s * G s k) volume := by
  have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2) (volume.prod (volume.restrict S)) :=
    hg.comp_snd
  have h2 : Measurable (fun p : ℝ × ℝ => G p.2 p.1) := hG.comp measurable_swap
  exact (h1.mul h2.aestronglyMeasurable).integral_prod_right'

set_option maxHeartbeats 1000000 in
/-- **Four-term Plancherel bound (abstract form)**: with
`ψ_i(s,k) = e^{ikφ_i(s)} + ∫ e^{ikσ} K_i(s,σ) dσ`, `(φ₁+φ₂)' ≥ m > 0`, `|K_i| ≤ Θ`,
`supp K_i(s,·) ⊆ [c, c+ℓ]`: the `k`-integrand is integrable and
`∫_k |∫_a^b g ψ₁ψ₂ ds|² dk ≤ 4 (2π/m ‖g‖₂² + 2‖g‖₁² 2πℓΘ² + ‖g‖₁² (ℓΘ)² 2πℓΘ²)`. -/
theorem planch_four {a b m c ℓ Θ : ℝ} (hm : 0 < m) (hℓ : 0 ≤ ℓ) (hΘ : 0 ≤ Θ)
    {φ₁ φ₂ φ' : ℝ → ℝ} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    (hφ : ∀ s ∈ Ioo a b, HasDerivAt (fun s => φ₁ s + φ₂ s) (φ' s) s)
    (hm' : ∀ s ∈ Ioo a b, m ≤ φ' s)
    {K₁ K₂ : ℝ → ℝ → ℂ} (hK₁ : Measurable (Function.uncurry K₁))
    (hK₂ : Measurable (Function.uncurry K₂))
    (hK₁s : ∀ s σ, σ ∉ Icc c (c + ℓ) → K₁ s σ = 0) (hK₂s : ∀ s σ, σ ∉ Icc c (c + ℓ) → K₂ s σ = 0)
    (hK₁b : ∀ s σ, ‖K₁ s σ‖ ≤ Θ) (hK₂b : ∀ s σ, ‖K₂ s σ‖ ≤ Θ)
    {g : ℝ → ℂ} (hg1 : IntegrableOn g (Ioo a b))
    (hg2 : IntegrableOn (fun s => ‖g s‖ ^ 2) (Ioo a b)) :
    Integrable (fun k : ℝ => ‖∫ s in Ioo a b, g s *
        ((Complex.exp (Complex.I * k * φ₁ s) + ∫ σ : ℝ, Complex.exp (Complex.I * k * σ) * K₁ s σ) *
         (Complex.exp (Complex.I * k * φ₂ s) + ∫ σ : ℝ, Complex.exp (Complex.I * k * σ) * K₂ s σ))‖ ^ 2) ∧
    ∫ k : ℝ, ‖∫ s in Ioo a b, g s *
        ((Complex.exp (Complex.I * k * φ₁ s) + ∫ σ : ℝ, Complex.exp (Complex.I * k * σ) * K₁ s σ) *
         (Complex.exp (Complex.I * k * φ₂ s) + ∫ σ : ℝ, Complex.exp (Complex.I * k * σ) * K₂ s σ))‖ ^ 2
      ≤ 4 * (2 * π / m * (∫ s in Ioo a b, ‖g s‖ ^ 2) +
          2 * ((∫ s in Ioo a b, ‖g s‖) ^ 2 * (2 * π * (ℓ * Θ ^ 2))) +
          (∫ s in Ioo a b, ‖g s‖) ^ 2 * ((ℓ * Θ) ^ 2 * (2 * π * (ℓ * Θ ^ 2)))) := by
  set S := Ioo a b
  set E₁ : ℝ → ℝ → ℂ := fun s k => Complex.exp (Complex.I * k * φ₁ s)
  set E₂ : ℝ → ℝ → ℂ := fun s k => Complex.exp (Complex.I * k * φ₂ s)
  set F₁ : ℝ → ℝ → ℂ := fun s k => ∫ σ : ℝ, Complex.exp (Complex.I * k * σ) * K₁ s σ
  set F₂ : ℝ → ℝ → ℂ := fun s k => ∫ σ : ℝ, Complex.exp (Complex.I * k * σ) * K₂ s σ
  have hE₁m : Measurable (Function.uncurry E₁) :=
    Complex.measurable_exp.comp (by fun_prop)
  have hE₂m : Measurable (Function.uncurry E₂) :=
    Complex.measurable_exp.comp (by fun_prop)
  have hF₁m : Measurable (Function.uncurry F₁) := measurable_osc hK₁
  have hF₂m : Measurable (Function.uncurry F₂) := measurable_osc hK₂
  have hE₁n : ∀ s k, ‖E₁ s k‖ = 1 := fun s k => norm_cexp_I_mul k (φ₁ s)
  have hE₂n : ∀ s k, ‖E₂ s k‖ = 1 := fun s k => norm_cexp_I_mul k (φ₂ s)
  have hF₁b : ∀ s k, ‖F₁ s k‖ ≤ ℓ * Θ := fun s k => norm_osc_le hℓ (hK₁s s) (hK₁b s) k
  have hF₂b : ∀ s k, ‖F₂ s k‖ ≤ ℓ * Θ := fun s k => norm_osc_le hℓ (hK₂s s) (hK₂b s) k
  have hF₁L : ∀ s, ∫⁻ k, ‖F₁ s k‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * π * (ℓ * Θ ^ 2)) := fun s =>
    lint_osc_crude hℓ hΘ (hK₁.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (hK₁s s) (hK₁b s)
  have hF₂L : ∀ s, ∫⁻ k, ‖F₂ s k‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * π * (ℓ * Θ ^ 2)) := fun s =>
    lint_osc_crude hℓ hΘ (hK₂.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (hK₂s s) (hK₂b s)
  -- the three crude terms
  have hB2 : ∀ s ∈ S, ∫⁻ k, ‖E₁ s k * F₂ s k‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * π * (ℓ * Θ ^ 2)) := by
    intro s _
    refine le_trans (le_of_eq (lintegral_congr fun k => ?_)) (hF₂L s)
    rw [enorm_mul, ← ofReal_norm (E₁ s k), hE₁n, ENNReal.ofReal_one, one_mul]
  have hB3 : ∀ s ∈ S, ∫⁻ k, ‖F₁ s k * E₂ s k‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * π * (ℓ * Θ ^ 2)) := by
    intro s _
    refine le_trans (le_of_eq (lintegral_congr fun k => ?_)) (hF₁L s)
    rw [enorm_mul, ← ofReal_norm (E₂ s k), hE₂n, ENNReal.ofReal_one, mul_one]
  have hB4 : ∀ s ∈ S, ∫⁻ k, ‖F₁ s k * F₂ s k‖ₑ ^ 2 ≤
      ENNReal.ofReal ((ℓ * Θ) ^ 2 * (2 * π * (ℓ * Θ ^ 2))) := by
    intro s _
    calc ∫⁻ k, ‖F₁ s k * F₂ s k‖ₑ ^ 2 ≤ ∫⁻ k, ENNReal.ofReal ((ℓ * Θ) ^ 2) * ‖F₂ s k‖ₑ ^ 2 := by
          refine lintegral_mono fun k => ?_
          rw [enorm_mul, mul_pow, ENNReal.ofReal_pow (by positivity), ← ofReal_norm (F₁ s k)]
          gcongr
          exact hF₁b s k
      _ = ENNReal.ofReal ((ℓ * Θ) ^ 2) * ∫⁻ k, ‖F₂ s k‖ₑ ^ 2 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((ℓ * Θ) ^ 2) * ENNReal.ofReal (2 * π * (ℓ * Θ ^ 2)) := by
          gcongr; exact hF₂L s
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  obtain ⟨hJ2i, hJ2⟩ := PlanchCS.cs_planch' hg1 (show Measurable (Function.uncurry fun s k => E₁ s k * F₂ s k) from hE₁m.mul hF₂m) hB2 measurableSet_Ioo (by positivity)
  obtain ⟨hJ3i, hJ3⟩ := PlanchCS.cs_planch' hg1 (show Measurable (Function.uncurry fun s k => F₁ s k * E₂ s k) from hF₁m.mul hE₂m) hB3 measurableSet_Ioo (by positivity)
  obtain ⟨hJ4i, hJ4⟩ := PlanchCS.cs_planch' hg1 (show Measurable (Function.uncurry fun s k => F₁ s k * F₂ s k) from hF₁m.mul hF₂m) hB4 measurableSet_Ioo (by positivity)
  -- pointwise splitting
  set J1 : ℝ → ℂ := fun k => ∫ s in S, g s * Complex.exp (Complex.I * k * ((φ₁ s + φ₂ s : ℝ) : ℂ))
  set J2 : ℝ → ℂ := fun k => ∫ s in S, g s * (E₁ s k * F₂ s k)
  set J3 : ℝ → ℂ := fun k => ∫ s in S, g s * (F₁ s k * E₂ s k)
  set J4 : ℝ → ℂ := fun k => ∫ s in S, g s * (F₁ s k * F₂ s k)
  have hJ1i : Integrable (fun k => ‖J1 k‖ ^ 2) := planch_var_int hm hφ hm' hg1 hg2
  have hJ1 : ∫ k, ‖J1 k‖ ^ 2 ≤ 2 * π / m * (∫ s in S, ‖g s‖ ^ 2) := planch_var hm hφ hm' hg1 hg2
  have hsplit : ∀ k : ℝ, ∫ s in S, g s * ((E₁ s k + F₁ s k) * (E₂ s k + F₂ s k)) =
      J1 k + J2 k + J3 k + J4 k := by
    intro k
    have hm1 : ∀ (F : ℝ → ℝ → ℂ), Measurable (Function.uncurry F) → (∀ s, ‖F s k‖ ≤ (ℓ * Θ) ^ 2 + ℓ * Θ + 1) →
        IntegrableOn (fun s => g s * F s k) S := fun F hF hb =>
      hg1.mul_bdd (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall hb)
    have hc : 0 ≤ ℓ * Θ := by positivity
    have i1 : IntegrableOn (fun s => g s * (E₁ s k * E₂ s k)) S :=
      hm1 (fun s k => E₁ s k * E₂ s k) (hE₁m.mul hE₂m) fun s => by
        rw [norm_mul, hE₁n, hE₂n]; nlinarith
    have i2 : IntegrableOn (fun s => g s * (E₁ s k * F₂ s k)) S :=
      hm1 (fun s k => E₁ s k * F₂ s k) (hE₁m.mul hF₂m) fun s => by
        rw [norm_mul, hE₁n]; nlinarith [hF₂b s k]
    have i3 : IntegrableOn (fun s => g s * (F₁ s k * E₂ s k)) S :=
      hm1 (fun s k => F₁ s k * E₂ s k) (hF₁m.mul hE₂m) fun s => by
        rw [norm_mul, hE₂n]; nlinarith [hF₁b s k]
    have i4 : IntegrableOn (fun s => g s * (F₁ s k * F₂ s k)) S :=
      hm1 (fun s k => F₁ s k * F₂ s k) (hF₁m.mul hF₂m) fun s => by
        rw [norm_mul]
        have := mul_le_mul (hF₁b s k) (hF₂b s k) (norm_nonneg _) hc
        nlinarith
    have e : ∀ s, g s * ((E₁ s k + F₁ s k) * (E₂ s k + F₂ s k)) =
        g s * (E₁ s k * E₂ s k) + g s * (E₁ s k * F₂ s k) + g s * (F₁ s k * E₂ s k) +
          g s * (F₁ s k * F₂ s k) := fun s => by ring
    simp_rw [e]
    have s1 : ∫ s in S, (g s * (E₁ s k * E₂ s k) + g s * (E₁ s k * F₂ s k) + g s * (F₁ s k * E₂ s k) +
        g s * (F₁ s k * F₂ s k)) = (∫ s in S, (g s * (E₁ s k * E₂ s k) + g s * (E₁ s k * F₂ s k) +
          g s * (F₁ s k * E₂ s k))) + ∫ s in S, g s * (F₁ s k * F₂ s k) :=
      integral_add ((i1.add i2).add i3) i4
    have s2 : ∫ s in S, (g s * (E₁ s k * E₂ s k) + g s * (E₁ s k * F₂ s k) +
          g s * (F₁ s k * E₂ s k)) = (∫ s in S, (g s * (E₁ s k * E₂ s k) + g s * (E₁ s k * F₂ s k))) +
          ∫ s in S, g s * (F₁ s k * E₂ s k) := integral_add (i1.add i2) i3
    have s3 : ∫ s in S, (g s * (E₁ s k * E₂ s k) + g s * (E₁ s k * F₂ s k)) =
        (∫ s in S, g s * (E₁ s k * E₂ s k)) + ∫ s in S, g s * (E₁ s k * F₂ s k) := integral_add i1 i2
    rw [s1, s2, s3]
    have e1 : ∀ s, g s * (E₁ s k * E₂ s k) = g s * Complex.exp (Complex.I * k * ((φ₁ s + φ₂ s : ℝ) : ℂ)) := by
      intro s; simp only [E₁, E₂]; rw [← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [e1]
    rfl
  have hpt : ∀ k : ℝ, ‖∫ s in S, g s * ((E₁ s k + F₁ s k) * (E₂ s k + F₂ s k))‖ ^ 2 ≤
      4 * (‖J1 k‖ ^ 2 + ‖J2 k‖ ^ 2 + ‖J3 k‖ ^ 2 + ‖J4 k‖ ^ 2) := by
    intro k
    rw [hsplit]
    have h : ‖J1 k + J2 k + J3 k + J4 k‖ ≤ ‖J1 k‖ + ‖J2 k‖ + ‖J3 k‖ + ‖J4 k‖ := norm_add₄_le
    have h0 := norm_nonneg (J1 k + J2 k + J3 k + J4 k)
    calc ‖J1 k + J2 k + J3 k + J4 k‖ ^ 2 ≤ (‖J1 k‖ + ‖J2 k‖ + ‖J3 k‖ + ‖J4 k‖) ^ 2 :=
          pow_le_pow_left₀ h0 h 2
      _ ≤ _ := sq_sum4_le _ _ _ _
  have hJ2i' : Integrable (fun k => ‖J2 k‖ ^ 2) := hJ2i
  have hJ3i' : Integrable (fun k => ‖J3 k‖ ^ 2) := hJ3i
  have hJ4i' : Integrable (fun k => ‖J4 k‖ ^ 2) := hJ4i
  have hRi : Integrable (fun k : ℝ => 4 * (‖J1 k‖ ^ 2 + ‖J2 k‖ ^ 2 + ‖J3 k‖ ^ 2 + ‖J4 k‖ ^ 2)) :=
    (((hJ1i.add hJ2i').add hJ3i').add hJ4i').const_mul 4
  have hmeas : AEStronglyMeasurable
      (fun k : ℝ => ∫ s in S, g s * ((E₁ s k + F₁ s k) * (E₂ s k + F₂ s k))) volume :=
    aesm_param hg1.aestronglyMeasurable
      (show Measurable (Function.uncurry fun s k => (E₁ s k + F₁ s k) * (E₂ s k + F₂ s k)) from
        (hE₁m.add hF₁m).mul (hE₂m.add hF₂m))
  refine ⟨Integrable.mono' hRi (hmeas.norm.pow 2) (Filter.Eventually.of_forall fun k => ?_), ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt k
  calc _ = ∫ k : ℝ, ‖∫ s in S, g s * ((E₁ s k + F₁ s k) * (E₂ s k + F₂ s k))‖ ^ 2 := rfl
    _ ≤ ∫ k : ℝ, 4 * (‖J1 k‖ ^ 2 + ‖J2 k‖ ^ 2 + ‖J3 k‖ ^ 2 + ‖J4 k‖ ^ 2) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun k => by positivity) hRi
          (Filter.Eventually.of_forall hpt)
    _ = 4 * ((∫ k, ‖J1 k‖ ^ 2) + (∫ k, ‖J2 k‖ ^ 2) + (∫ k, ‖J3 k‖ ^ 2) + ∫ k, ‖J4 k‖ ^ 2) := by
        have a1 : ∫ k, (‖J1 k‖ ^ 2 + ‖J2 k‖ ^ 2 + ‖J3 k‖ ^ 2 + ‖J4 k‖ ^ 2) =
            (∫ k, (‖J1 k‖ ^ 2 + ‖J2 k‖ ^ 2 + ‖J3 k‖ ^ 2)) + ∫ k, ‖J4 k‖ ^ 2 :=
          integral_add ((hJ1i.add hJ2i').add hJ3i') hJ4i'
        have a2 : ∫ k, (‖J1 k‖ ^ 2 + ‖J2 k‖ ^ 2 + ‖J3 k‖ ^ 2) =
            (∫ k, (‖J1 k‖ ^ 2 + ‖J2 k‖ ^ 2)) + ∫ k, ‖J3 k‖ ^ 2 := integral_add (hJ1i.add hJ2i') hJ3i'
        have a3 : ∫ k, (‖J1 k‖ ^ 2 + ‖J2 k‖ ^ 2) = (∫ k, ‖J1 k‖ ^ 2) + ∫ k, ‖J2 k‖ ^ 2 :=
          integral_add hJ1i hJ2i'
        rw [MeasureTheory.integral_const_mul, a1, a2, a3]
    _ ≤ _ := by
        have h1 := hJ1
        have h2 : ∫ k, ‖J2 k‖ ^ 2 ≤ (∫ s in S, ‖g s‖) ^ 2 * (2 * π * (ℓ * Θ ^ 2)) := hJ2
        have h3 : ∫ k, ‖J3 k‖ ^ 2 ≤ (∫ s in S, ‖g s‖) ^ 2 * (2 * π * (ℓ * Θ ^ 2)) := hJ3
        have h4 : ∫ k, ‖J4 k‖ ^ 2 ≤ (∫ s in S, ‖g s‖) ^ 2 * ((ℓ * Θ) ^ 2 * (2 * π * (ℓ * Θ ^ 2))) := hJ4
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        linarith [h1, h2, h3, h4]

end InverseProblemsLean.PlanchVar
