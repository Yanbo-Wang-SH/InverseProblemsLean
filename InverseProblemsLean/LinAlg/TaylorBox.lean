import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform first- and second-order Taylor bounds on a compact convex set

A `C²` map on an open set containing a compact convex set `K` has bounded derivative on `K`,
is Lipschitz on `K`, and satisfies `‖f q' - f q - Df(q)(q' - q)‖ ≤ C ‖q' - q‖²` on `K`
(`taylor_box`).
-/

open Set Filter Topology

namespace InverseProblemsLean.LinAlg

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option maxSynthPendingDepth 3 in
theorem taylor_box {f : X → Y} {U K : Set X} (hU : IsOpen U) (hK : IsCompact K)
    (hKc : Convex ℝ K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ 2 f U) :
    ∃ C₀ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₂ ∧ (∀ q ∈ K, ‖fderiv ℝ f q‖ ≤ C₀) ∧
      (∀ q ∈ K, ∀ q' ∈ K, ‖f q' - f q‖ ≤ C₀ * ‖q' - q‖) ∧
      ∀ q ∈ K, ∀ q' ∈ K, ‖f q' - f q - fderiv ℝ f q (q' - q)‖ ≤ C₂ * ‖q' - q‖ ^ 2 := by
  have hD : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) U :=
    hf1.continuousOn_fderiv_of_isOpen hU (by norm_num)
  obtain ⟨C₀', hC₀'⟩ := hK.exists_bound_of_continuousOn (hD.mono hKU)
  obtain ⟨C₂', hC₂'⟩ := hK.exists_bound_of_continuousOn (hD2.mono hKU)
  set C₀ := max C₀' 0
  set C₂ := max C₂' 0
  have hdiff : ∀ w ∈ K, HasFDerivAt f (fderiv ℝ f w) w := fun w hw =>
    ((hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hKU hw))).hasFDerivAt
  have hdiff2 : ∀ w ∈ K, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) w) w := fun w hw =>
    ((hf1.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hKU hw))).hasFDerivAt
  have hb0 : ∀ q ∈ K, ‖fderiv ℝ f q‖ ≤ C₀ := fun q hq => (hC₀' q hq).trans (le_max_left _ _)
  have hb2 : ∀ q ∈ K, ‖fderiv ℝ (fderiv ℝ f) q‖ ≤ C₂ := fun q hq =>
    (hC₂' q hq).trans (le_max_left _ _)
  refine ⟨C₀, C₂, le_max_right _ _, le_max_right _ _, hb0, fun q hq q' hq' => ?_,
    fun q hq q' hq' => ?_⟩
  · exact hKc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw => (hdiff w hw).hasFDerivWithinAt) hb0 hq hq'
  · -- `g = f - Df(q)` has derivative `Df(w) - Df(q)`, bounded by `C₂ ‖q' - q‖` on `[q, q']`
    have hseg : segment ℝ q q' ⊆ K := hKc.segment_subset hq hq'
    have hDl : ∀ w ∈ segment ℝ q q', ‖fderiv ℝ f w - fderiv ℝ f q‖ ≤ C₂ * ‖q' - q‖ := by
      intro w hw
      have h1 := hKc.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun w hw => (hdiff2 w hw).hasFDerivWithinAt) hb2 hq (hseg hw)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
      rw [segment_eq_image'] at hw
      obtain ⟨θ, hθ, rfl⟩ := hw
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
    have h := (convex_segment q q').norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := f) (f' := fun w => fderiv ℝ f w) (φ := fderiv ℝ f q)
      (fun w hw => (hdiff w (hseg hw)).hasFDerivWithinAt) hDl
      (left_mem_segment ℝ q q') (right_mem_segment ℝ q q')
    calc ‖f q' - f q - fderiv ℝ f q (q' - q)‖ ≤ C₂ * ‖q' - q‖ * ‖q' - q‖ := h
      _ = C₂ * ‖q' - q‖ ^ 2 := by ring

end InverseProblemsLean.LinAlg
