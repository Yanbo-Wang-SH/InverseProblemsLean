import InverseProblemsLean.PDE.Morawetz

/-!
# The divergence theorem on balls of radius `R` and on annuli

`∫_{B_R} div F dμ = R^{d-1} ∫_S ⟪F(Rω), ω⟫ dσ(ω)` (`divergence_ballR`), by scaling
`divergence_ball`; and the annulus version (`divergence_annulus`).
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

lemma divg_comp_smul {F : E → E} (hF : ContDiff ℝ 1 F) (R : ℝ) (y : E) :
    divg (fun z => F (R • z)) y = R * divg F (R • y) := by
  have hd : HasFDerivAt (fun z => F (R • z)) ((fderiv ℝ F (R • y)).comp (R • ContinuousLinearMap.id ℝ E)) y := by
    have h1 : HasFDerivAt (fun z : E => R • z) (R • ContinuousLinearMap.id ℝ E) y := by
      exact (hasFDerivAt_id y).const_smul R
    exact ((hF.differentiable (by norm_num)) (R • y)).hasFDerivAt.comp y h1
  unfold divg
  rw [hd.fderiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [real_inner_smul_left]

lemma setIntegral_ball_comp_smul {h : E → ℝ} {R : ℝ} (hR : 0 < R) :
    ∫ y in ball (0 : E) 1, h (R • y) ∂μ = (R ^ finrank ℝ E)⁻¹ * ∫ x in ball (0 : E) R, h x ∂μ := by
  have e : ∀ y : E, (ball (0 : E) 1).indicator (fun y => h (R • y)) y =
      (ball (0 : E) R).indicator h (R • y) := by
    intro y
    have hm : y ∈ ball (0 : E) 1 ↔ R • y ∈ ball (0 : E) R := by
      simp [norm_smul, abs_of_pos hR, mul_lt_iff_lt_one_right hR]
    by_cases hy : y ∈ ball (0 : E) 1
    · rw [indicator_of_mem hy, indicator_of_mem (hm.1 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h' => hy (hm.2 h'))]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  simp_rw [e]
  rw [Measure.integral_comp_smul μ ((ball (0 : E) R).indicator h) R]
  rw [abs_of_pos (inv_pos.2 (pow_pos hR _)), smul_eq_mul]

/-- **the divergence theorem on `B_R`** -/
theorem divergence_ballR {F : E → E} (hF : ContDiff ℝ 1 F) {R : ℝ} (hR : 0 < R) :
    ∫ x in ball (0 : E) R, divg F x ∂μ =
      R ^ (finrank ℝ E - 1) * ∫ ω : sphere (0 : E) 1, ⟪F (R • (ω : E)), ω⟫_ℝ ∂μ.toSphere := by
  have hG : ContDiff ℝ 1 (fun z => F (R • z)) := hF.comp (contDiff_const_smul R)
  have h := divergence_ball μ hG
  simp_rw [divg_comp_smul hF R] at h
  rw [integral_const_mul, setIntegral_ball_comp_smul μ (h := divg F) hR] at h
  have hd : 1 ≤ finrank ℝ E := Module.finrank_pos
  have hRd : R ^ finrank ℝ E = R * R ^ (finrank ℝ E - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [← h, hRd]
  field_simp


lemma continuous_divg {F : E → E} (hF : ContDiff ℝ 1 F) : Continuous (divg F) := by
  unfold divg
  have h := hF.continuous_fderiv (by norm_num)
  exact continuous_finsetSum _ fun i _ => (h.clm_apply continuous_const).inner continuous_const

lemma integrableOn_ball_of_continuous {g : E → ℝ} (hg : Continuous g) (R : ℝ) :
    IntegrableOn g (ball (0 : E) R) μ :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)).mono_set
    ball_subset_closedBall

/-- **the divergence theorem on the annulus** `B_{R₁} \ B_R` -/
theorem divergence_annulus {F : E → E} (hF : ContDiff ℝ 1 F) {R R₁ : ℝ} (hR : 0 < R)
    (hRR : R ≤ R₁) :
    ∫ x in ball (0 : E) R₁ \ ball (0 : E) R, divg F x ∂μ =
      R₁ ^ (finrank ℝ E - 1) * ∫ ω : sphere (0 : E) 1, ⟪F (R₁ • (ω : E)), ω⟫_ℝ ∂μ.toSphere -
      R ^ (finrank ℝ E - 1) * ∫ ω : sphere (0 : E) 1, ⟪F (R • (ω : E)), ω⟫_ℝ ∂μ.toSphere := by
  have hsub : ball (0 : E) R ⊆ ball (0 : E) R₁ := ball_subset_ball hRR
  have hi := integrableOn_ball_of_continuous μ (continuous_divg hF) R₁
  have h := setIntegral_union (μ := μ) (f := divg F) disjoint_sdiff_left measurableSet_ball
    (hi.mono_set diff_subset) (hi.mono_set hsub)
  rw [diff_union_of_subset hsub] at h
  rw [← divergence_ballR μ hF (hR.trans_le hRR), ← divergence_ballR μ hF hR, h]
  ring

end InverseProblemsLean.PDE
