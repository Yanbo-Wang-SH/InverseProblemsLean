import InverseProblemsLean.FIO.OscBound

/-!
# Oscillatory integrals against `ρ̂`

`osc_fhat`: `|∫ e^{iΦ(ξ)} a(ξ) ρ̂(ξ) dξ| ≤ C ∫|ρ|` when every `Φ(ξ) − ⟨y,ξ⟩` (`y ∈ supp ρ`) is
non-stationary on the annulus with uniform bounds; `C = oscC` depends only on those bounds.
(Truncation `χ₀(2^{-J}ξ)`, Fubini, `osc_bound`, dominated convergence.)
-/

open MeasureTheory Complex Metric Set Filter SchwartzMap FourierTransform
open scoped Real InnerProductSpace ContDiff Topology

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

open LinAlg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma fhat_continuous {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Continuous (fhat f) := by
  have h : fhat f = fun ξ => ((𝓕 (toS hf hs)) : 𝓢(E, ℂ)) ((2 * π)⁻¹ • ξ) := by
    funext ξ; rw [fhat_eq, fourier_coe]; rfl
  rw [h]; exact (SchwartzMap.continuous _).comp (continuous_const_smul _)

lemma chi0_eventually (ξ : E) : ∀ᶠ J : ℕ in atTop, chi0 (((2 : ℝ) ^ J)⁻¹ • ξ) = 1 := by
  obtain ⟨J0, hJ0⟩ := pow_unbounded_of_one_lt ‖ξ‖ (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop J0] with J hJ
  apply chi0_one
  rw [norm_smul, norm_inv, norm_pow, Real.norm_two, inv_mul_le_iff₀ (by positivity), mul_one]
  exact hJ0.le.trans (pow_le_pow_right₀ (by norm_num) hJ)

variable [Nontrivial E]

/-- **oscillatory integral against `ρ̂`** -/
theorem osc_fhat {Φ : E → ℝ} (hΦc : Continuous Φ) (hhom : ∀ t : ℝ, 0 < t → ∀ η, Φ (t • η) = t * Φ η)
    {M : ℕ} {a : E → ℂ} (ha : ContDiff ℝ M a) {A μ : ℝ}
    (hsym : ∀ k ≤ M, ∀ ξ, ‖iteratedFDeriv ℝ k a ξ‖ ≤ A * (1 + ‖ξ‖) ^ (μ - k))
    (hM : (Module.finrank ℝ E : ℝ) + μ < M)
    {ρ : E → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hρs : HasCompactSupport ρ) {CV : ℝ} (hCV : 0 ≤ CV)
    (hV : ∀ y ∈ tsupport ρ, ContDiffOn ℝ 1 (fun ξ => Φ ξ - ⟪y, ξ⟫_ℝ) annS ∧
      ∃ V : E → E, (∀ z ∈ annS, fderiv ℝ (fun ξ => Φ ξ - ⟪y, ξ⟫_ℝ) z (V z) = 1) ∧ BdOn annS M CV V) :
    ‖∫ ξ, cexp (I * Φ ξ) * (a ξ * fhat ρ ξ)‖ ≤ oscC E M CV A μ * ∫ y, ‖ρ y‖ := by
  set d := Module.finrank ℝ E
  have hac := ha.continuous
  have hfc := fhat_continuous hρ hρs
  set χJ : ℕ → E → ℝ := fun J ξ => chi0 (((2 : ℝ) ^ J)⁻¹ • ξ)
  have hχc : ∀ J, Continuous (χJ J) := fun J => chi0_contDiff.continuous.comp (continuous_const_smul _)
  set F : ℕ → E → ℂ := fun J ξ => cexp (I * Φ ξ) * (a ξ * χJ J ξ) * fhat ρ ξ
  -- truncated bound
  have hT : ∀ J, ‖∫ ξ, F J ξ‖ ≤ oscC E M CV A μ * ∫ y, ‖ρ y‖ := by
    intro J
    set G : E → E → ℂ := fun ξ y => cexp (I * Φ ξ) * (a ξ * χJ J ξ) * (cexp (-(I * ⟪y, ξ⟫_ℝ)) * ρ y)
    have hFG : ∀ ξ, F J ξ = ∫ y, G ξ y := fun ξ => by
      simp only [F, G, fhat]; rw [integral_const_mul]
    have hGi : Integrable (Function.uncurry G) (volume.prod volume) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · simp only [G, Function.uncurry]; fun_prop
      · refine HasCompactSupport.intro ((isCompact_closedBall (0 : E) (2 * 2 ^ J)).prod hρs) ?_
        rintro ⟨ξ, y⟩ hξy
        simp only [mem_prod, not_and_or] at hξy
        simp only [Function.uncurry, G]
        rcases hξy with h | h
        · have : χJ J ξ = 0 := by
            apply chi0_zero
            rw [mem_closedBall, dist_zero_right, not_le] at h
            rw [norm_smul, norm_inv, norm_pow, Real.norm_two, le_inv_mul_iff₀ (by positivity)]
            linarith
          simp [this]
        · simp [image_eq_zero_of_notMem_tsupport h]
    have hswap := integral_integral_swap hGi
    simp_rw [hFG]
    rw [hswap]
    have hin : ∀ y, ∫ ξ, G ξ y = ρ y * ∫ ξ, cexp (I * ((Φ ξ - ⟪y, ξ⟫_ℝ : ℝ) : ℂ)) * (a ξ * χJ J ξ) :=
      fun y => by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        simp only [G]
        rw [show I * ((Φ ξ - ⟪y, ξ⟫_ℝ : ℝ) : ℂ) = I * Φ ξ + -(I * ⟪y, ξ⟫_ℝ) by push_cast; ring, Complex.exp_add]
        ring
    simp_rw [hin]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    have hρi : Integrable fun y => ‖ρ y‖ := (hρ.continuous.integrable_of_hasCompactSupport hρs).norm
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
      (hρi.const_mul _) (Eventually.of_forall fun y => ?_)
    simp only
    rw [norm_mul, mul_comm (oscC E M CV A μ)]
    by_cases hy : y ∈ tsupport ρ
    · obtain ⟨hΘ, V, hΘV, hVb⟩ := hV y hy
      have hb := osc_bound (Θ := fun ξ => Φ ξ - ⟪y, ξ⟫_ℝ) (hΦc.sub (continuous_const.inner continuous_id))
        (fun t ht η => by rw [hhom t ht, inner_smul_right]; ring) hΘ hΘV hCV hVb ha hsym hM J
      exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hy]; simp
  -- dominated convergence
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, (d : ℝ) + μ + 1 ≤ N0 := exists_nat_ge _
  obtain ⟨Cρ, hCρ0, hCρ⟩ := fhat_decay hρ hρs N0
  have hA := symb_nonneg hsym
  set bound : E → ℝ := fun ξ => A * Cρ * (1 + ‖ξ‖) ^ (-((N0 : ℝ) - μ))
  have hbi : Integrable bound :=
    (integrable_one_add_norm (by simp only [d] at hN0 ⊢; linarith)).const_mul _
  have hpt : ∀ ξ, ‖a ξ * fhat ρ ξ‖ ≤ bound ξ := fun ξ => by
    have h1 := hsym 0 (Nat.zero_le _) ξ
    rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at h1
    rw [norm_mul]
    calc ‖a ξ‖ * ‖fhat ρ ξ‖ ≤ (A * (1 + ‖ξ‖) ^ μ) * (Cρ * (1 + ‖ξ‖) ^ (-(N0 : ℝ))) :=
          mul_le_mul h1 (hCρ ξ) (norm_nonneg _) (by positivity)
      _ = bound ξ := by
          simp only [bound]
          rw [show -((N0 : ℝ) - μ) = μ + -(N0 : ℝ) by ring, Real.rpow_add (by positivity)]; ring
  have hlim : Tendsto (fun J => ∫ ξ, F J ξ) atTop (𝓝 (∫ ξ, cexp (I * Φ ξ) * (a ξ * fhat ρ ξ))) := by
    refine tendsto_integral_of_dominated_convergence bound (fun J => ?_) hbi (fun J => ?_) ?_
    · exact (by simp only [F]; fun_prop : Continuous (F J)).aestronglyMeasurable
    · refine Eventually.of_forall fun ξ => ?_
      simp only [F]
      have hn1 : ‖cexp (I * Φ ξ)‖ = 1 := by rw [mul_comm]; exact norm_exp_ofReal_mul_I _
      rw [norm_mul, norm_mul, hn1, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (chi0_nonneg _)]
      calc ‖a ξ‖ * χJ J ξ * ‖fhat ρ ξ‖ ≤ ‖a ξ‖ * 1 * ‖fhat ρ ξ‖ := by
            gcongr; exact chi0_le_one _
        _ = ‖a ξ * fhat ρ ξ‖ := by rw [mul_one, norm_mul]
        _ ≤ bound ξ := hpt ξ
    · refine Eventually.of_forall fun ξ => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [chi0_eventually ξ] with J hJ
      simp only [F, χJ] at hJ ⊢
      rw [hJ]; push_cast; ring
  exact le_of_tendsto' hlim.norm hT

end InverseProblemsLean.FIO
