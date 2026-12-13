import InverseProblemsLean.FIO.Dyadic

/-!
# Uniform bounds for regularized oscillatory integrals

`osc_bound`: for a phase `Θ` homogeneous of degree one and non-stationary on the annulus and an
amplitude `a` of order `μ < M − m`, the truncations `∫ e^{iΘ} a χ₀(2^{-J}·)` are bounded uniformly in
`J`, by a constant depending only on the bounds (`oscC`).
-/

open MeasureTheory Complex Metric Set Filter
open scoped Real InnerProductSpace ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

open LinAlg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma chi0_nonneg (ξ : E) : 0 ≤ chi0 ξ := (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)).nonneg
lemma chi0_le_one (ξ : E) : chi0 ξ ≤ 1 := (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)).le_one

lemma chi0_zero' {ξ : E} (h : ξ ∉ ball (0 : E) 2) : chi0 ξ = 0 := by
  apply chi0_zero; rw [mem_ball, dist_zero_right, not_lt] at h; exact h

lemma chi0_hasCompactSupport : HasCompactSupport (chi0 : E → ℝ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) 2) fun ξ hξ =>
    chi0_zero (by rw [mem_closedBall, dist_zero_right, not_le] at hξ; exact hξ.le)

lemma beta_hasCompactSupport : HasCompactSupport (beta : E → ℝ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_annK beta_support

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- the uniform constant -/
noncomputable def oscC (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (M : ℕ) (CV A μ : ℝ) : ℝ :=
  A * 3 ^ |μ| * (volume : Measure E).real (ball 0 2) +
    dyC E M CV A μ * ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + μ - M) *
      (1 - (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + μ - M))⁻¹)

lemma integrable_cut {Θ : E → ℝ} (hΘc : Continuous Θ) {a : E → ℂ} (hac : Continuous a)
    {g : E → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g) :
    Integrable fun ξ => cexp (I * Θ ξ) * (a ξ * g ξ) := by
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  refine hgs.mono fun ξ hξ h0 => hξ ?_
  simp [h0]

/-- **uniform bound for the truncated oscillatory integrals** -/
theorem osc_bound {Θ : E → ℝ} (hΘc : Continuous Θ) (hhom : ∀ t : ℝ, 0 < t → ∀ η, Θ (t • η) = t * Θ η)
    (hΘ : ContDiffOn ℝ 1 Θ annS) {V : E → E} (hΘV : ∀ z ∈ annS, fderiv ℝ Θ z (V z) = 1)
    {M : ℕ} {CV : ℝ} (hCV : 0 ≤ CV) (hV : BdOn annS M CV V) {a : E → ℂ} (ha : ContDiff ℝ M a)
    {A μ : ℝ} (hsym : ∀ k ≤ M, ∀ ξ, ‖iteratedFDeriv ℝ k a ξ‖ ≤ A * (1 + ‖ξ‖) ^ (μ - k))
    (hM : (Module.finrank ℝ E : ℝ) + μ < M) (J : ℕ) :
    ‖∫ ξ, cexp (I * Θ ξ) * (a ξ * chi0 (((2 : ℝ) ^ J)⁻¹ • ξ))‖ ≤ oscC E M CV A μ := by
  have hA := symb_nonneg hsym
  have hac : Continuous a := ha.continuous
  set e := (Module.finrank ℝ E : ℝ) + μ - M
  set r : ℝ := (2 : ℝ) ^ e
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by simp only [e]; linarith)
  have hdC : 0 ≤ dyC E M CV A μ := by unfold dyC; have := Cbeta_nonneg (E := E) M; positivity
  -- decomposition
  have hsplit : (fun ξ => cexp (I * Θ ξ) * (a ξ * chi0 (((2 : ℝ) ^ J)⁻¹ • ξ))) =
      fun ξ => cexp (I * Θ ξ) * (a ξ * chi0 ξ) + ∑ j ∈ Finset.range J,
        cexp (I * Θ ξ) * (a ξ * beta (((2 : ℝ) ^ (j + 1))⁻¹ • ξ)) := by
    funext ξ
    rw [← partition_sum ξ J]
    push_cast [Finset.mul_sum, mul_add]
    ring
  have hint0 : Integrable fun ξ => cexp (I * Θ ξ) * (a ξ * chi0 ξ) :=
    integrable_cut hΘc hac chi0_contDiff.continuous chi0_hasCompactSupport
  have hintj : ∀ j ∈ Finset.range J, Integrable fun ξ =>
      cexp (I * Θ ξ) * (a ξ * beta (((2 : ℝ) ^ (j + 1))⁻¹ • ξ)) := fun j _ =>
    integrable_cut hΘc hac (g := fun ξ => beta (((2 : ℝ) ^ (j + 1))⁻¹ • ξ))
      (beta_contDiff.continuous.comp (continuous_const_smul _))
      (beta_hasCompactSupport.comp_smul (inv_ne_zero (by positivity)))
  rw [hsplit, integral_add hint0 (integrable_finsetSum _ hintj), integral_finsetSum _ hintj]
  -- low frequencies
  have hlow : ‖∫ ξ, cexp (I * Θ ξ) * (a ξ * chi0 ξ)‖ ≤ A * 3 ^ |μ| * (volume : Measure E).real (ball 0 2) := by
    have hg : Integrable ((ball (0 : E) 2).indicator fun _ => A * 3 ^ |μ|) :=
      (integrableOn_const (μ := volume) (s := ball (0 : E) 2) (C := A * 3 ^ |μ|)
        measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
    refine (norm_integral_le_of_norm_le hg (Eventually.of_forall fun ξ => ?_)).trans_eq ?_
    · by_cases hξ : ξ ∈ ball (0 : E) 2
      · have hn1 : ‖cexp (I * Θ ξ)‖ = 1 := by rw [mul_comm]; exact norm_exp_ofReal_mul_I _
        rw [indicator_of_mem hξ, norm_mul, hn1, one_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (chi0_nonneg ξ)]
        have h1 := hsym 0 (Nat.zero_le _) ξ
        rw [norm_iteratedFDeriv_zero] at h1
        have hn : ‖ξ‖ < 2 := by rw [mem_ball, dist_zero_right] at hξ; exact hξ
        have h3 : (1 + ‖ξ‖) ^ (μ - (0 : ℕ)) ≤ 3 ^ |μ| := by
          simp only [Nat.cast_zero, sub_zero]
          rcases le_or_gt 0 μ with hμ | hμ
          · rw [abs_of_nonneg hμ]; exact Real.rpow_le_rpow (by positivity) (by linarith) hμ
          · calc (1 + ‖ξ‖) ^ μ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ξ]) hμ.le
              _ ≤ 3 ^ |μ| := Real.one_le_rpow (by norm_num) (abs_nonneg _)
        calc ‖a ξ‖ * chi0 ξ ≤ ‖a ξ‖ * 1 := mul_le_mul_of_nonneg_left (chi0_le_one ξ) (norm_nonneg _)
          _ ≤ A * 3 ^ |μ| := by rw [mul_one]; exact h1.trans (mul_le_mul_of_nonneg_left h3 hA)
      · rw [indicator_of_notMem hξ, chi0_zero' hξ]; simp
    · rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_comm]
  -- dyadic pieces
  have hpieces : ‖∑ j ∈ Finset.range J, ∫ ξ, cexp (I * Θ ξ) * (a ξ * beta (((2 : ℝ) ^ (j + 1))⁻¹ • ξ))‖ ≤
      dyC E M CV A μ * (r * (1 - r)⁻¹) := by
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ j ∈ Finset.range J,
        ‖∫ ξ, cexp (I * Θ ξ) * (a ξ * beta (((2 : ℝ) ^ (j + 1))⁻¹ • ξ))‖ ≤ dyC E M CV A μ * (r * r ^ j) := by
      intro j _
      have h := dyadic_piece hhom hΘ hΘV hCV hV ha hsym ((2 : ℝ) ^ (j + 1)) (one_le_pow₀ (by norm_num))
      refine h.trans (le_of_eq ?_)
      congr 1
      simp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hr0.le) hdC
    rw [← tsum_geometric_of_lt_one hr0.le hr1]
    exact Summable.sum_le_tsum _ (fun i _ => by positivity) (summable_geometric_of_lt_one hr0.le hr1)
  calc _ ≤ ‖∫ ξ, cexp (I * Θ ξ) * (a ξ * chi0 ξ)‖ +
        ‖∑ j ∈ Finset.range J, ∫ ξ, cexp (I * Θ ξ) * (a ξ * beta (((2 : ℝ) ^ (j + 1))⁻¹ • ξ))‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hlow hpieces

end InverseProblemsLean.FIO
