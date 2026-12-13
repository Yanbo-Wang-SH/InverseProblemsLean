import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A quantitative inverse function theorem

If `‖Df(w) - A‖ ≤ 1/(2Λ)` on `B̄(w₀, δ)` with `‖A⁻¹‖ ≤ Λ`, then `f` is injective on `B̄(w₀, δ)`,
`‖w - w'‖ ≤ 2Λ ‖f w - f w'‖` there, and `f(B̄(w₀, δ)) ⊇ B̄(f w₀, δ/(2Λ))`.
-/

open Set Metric
open scoped NNReal

namespace InverseProblemsLean.LinAlg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **quantitative local inverse** -/
theorem qift {f : E → E} {w₀ : E} {A : E ≃L[ℝ] E} {Λ δ : ℝ} (hΛ : 0 < Λ)
    (hA : ‖(A.symm : E →L[ℝ] E)‖ ≤ Λ) (hδ : 0 ≤ δ)
    (hd : ∀ w ∈ closedBall w₀ δ, DifferentiableAt ℝ f w)
    (hD : ∀ w ∈ closedBall w₀ δ, ‖fderiv ℝ f w - (A : E →L[ℝ] E)‖ ≤ 1 / (2 * Λ)) :
    InjOn f (closedBall w₀ δ) ∧
    (∀ w ∈ closedBall w₀ δ, ∀ w' ∈ closedBall w₀ δ, ‖w - w'‖ ≤ 2 * Λ * ‖f w - f w'‖) ∧
    SurjOn f (closedBall w₀ δ) (closedBall (f w₀) (δ / (2 * Λ))) := by
  set c : ℝ≥0 := ⟨1 / (2 * Λ), by positivity⟩ with hc
  have happ : ApproximatesLinearOn f (A : E →L[ℝ] E) (closedBall w₀ δ) c := by
    intro x hx y hy
    have hg : ∀ w ∈ closedBall w₀ δ, DifferentiableAt ℝ (fun w => f w - (A : E →L[ℝ] E) w) w :=
      fun w hw => (hd w hw).sub (A : E →L[ℝ] E).differentiableAt
    have hgd : ∀ w ∈ closedBall w₀ δ, ‖fderiv ℝ (fun w => f w - (A : E →L[ℝ] E) w) w‖ ≤ c := by
      intro w hw
      have h := ((hd w hw).hasFDerivAt.sub (A : E →L[ℝ] E).hasFDerivAt).fderiv
      rw [show (fun w => f w - (A : E →L[ℝ] E) w) = f - ⇑(A : E →L[ℝ] E) from rfl, h]
      exact hD w hw
    have := (convex_closedBall w₀ δ).norm_image_sub_le_of_norm_fderiv_le hg hgd hy hx
    calc ‖f x - f y - (A : E →L[ℝ] E) (x - y)‖
        = ‖(f x - (A : E →L[ℝ] E) x) - (f y - (A : E →L[ℝ] E) y)‖ := by
          congr 1; rw [map_sub]; abel
      _ ≤ c * ‖x - y‖ := this
  have hcv : (c : ℝ) = 1 / (2 * Λ) := rfl
  have hanti : ∀ w ∈ closedBall w₀ δ, ∀ w' ∈ closedBall w₀ δ, ‖w - w'‖ ≤ 2 * Λ * ‖f w - f w'‖ := by
    intro w hw w' hw'
    have h1 := happ w hw w' hw'
    rw [hcv] at h1
    have h2 : ‖w - w'‖ ≤ Λ * ‖(A : E →L[ℝ] E) (w - w')‖ := by
      calc ‖w - w'‖ = ‖(A.symm : E →L[ℝ] E) ((A : E →L[ℝ] E) (w - w'))‖ := by simp
        _ ≤ ‖(A.symm : E →L[ℝ] E)‖ * ‖(A : E →L[ℝ] E) (w - w')‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Λ * ‖(A : E →L[ℝ] E) (w - w')‖ := by gcongr
    have h3 : ‖(A : E →L[ℝ] E) (w - w')‖ ≤ ‖f w - f w'‖ + 1 / (2 * Λ) * ‖w - w'‖ := by
      have := norm_sub_le (f w - f w') (f w - f w' - (A : E →L[ℝ] E) (w - w'))
      rw [sub_sub_cancel] at this
      linarith
    have h4 : Λ * (1 / (2 * Λ) * ‖w - w'‖) = ‖w - w'‖ / 2 := by field_simp
    nlinarith
  refine ⟨fun w hw w' hw' he => ?_, hanti, ?_⟩
  · have := hanti w hw w' hw'
    rw [he, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  · rcases eq_or_ne ‖(A.symm : E →L[ℝ] E)‖₊ 0 with h0 | h0
    · -- `E` is trivial
      have hsub : ∀ x : E, x = 0 := by
        intro x
        have : (A.symm : E →L[ℝ] E) = 0 := by rwa [nnnorm_eq_zero] at h0
        have hx := A.symm_apply_apply x
        rw [show A.symm (A x) = (A.symm : E →L[ℝ] E) (A x) from rfl, this] at hx
        simpa using hx.symm
      intro x _
      exact ⟨w₀, mem_closedBall_self hδ, by rw [hsub (f w₀), hsub x]⟩
    · have hs := happ.surjOn_closedBall_of_nonlinearRightInverse
        A.toNonlinearRightInverse hδ le_rfl
      refine hs.mono le_rfl (closedBall_subset_closedBall ?_)
      have hn : (A.toNonlinearRightInverse.nnNorm : ℝ) = ‖(A.symm : E →L[ℝ] E)‖ := rfl
      have hpos : 0 < ‖(A.symm : E →L[ℝ] E)‖ := by
        have := (nnnorm_pos.2 (by simpa using h0) : (0:ℝ≥0) < ‖(A.symm : E →L[ℝ] E)‖₊)
        exact_mod_cast this
      rw [hn, hcv]
      have h1 : 1 / Λ ≤ ‖(A.symm : E →L[ℝ] E)‖⁻¹ := by
        rw [one_div]; exact inv_anti₀ hpos hA
      have h2 : δ / (2 * Λ) = (1 / Λ - 1 / (2 * Λ)) * δ := by field_simp; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right (by linarith) hδ

end InverseProblemsLean.LinAlg
