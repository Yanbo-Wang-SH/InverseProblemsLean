import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! # Compact operators between Hilbert spaces attain their norm

Abstract form of "the supremum is attained": if `A` is compact and
`‖A x‖ < c ‖x‖` for every `x ≠ 0`, then `‖A‖ < c`; for the concentration operator this gives
`λ₀(T) < 1`. The proof is elementary: a maximising sequence has `A xₙ → y` with `‖y‖ = ‖A‖`, and
`z = A†y / ‖A†y‖` attains the norm. -/

open Filter Topology
open scoped InnerProductSpace

namespace InverseProblemsLean.NormAttain

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem exists_norm_attained [Nontrivial E] (A : E →L[ℂ] F) (hA : IsCompactOperator A) :
    ∃ z : E, ‖z‖ = 1 ∧ ‖A z‖ = ‖A‖ := by
  rcases eq_or_lt_of_le (norm_nonneg A) with h0 | hpos
  · obtain ⟨w, hw⟩ := exists_ne (0 : E)
    refine ⟨(‖w‖⁻¹ : ℂ) • w, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
    · have := A.le_opNorm ((‖w‖⁻¹ : ℂ) • w)
      rw [← h0, zero_mul] at this
      rw [← h0]; exact le_antisymm this (norm_nonneg _)
  -- maximising sequence
  have hseq : ∀ n : ℕ, ∃ x : E, ‖x‖ < 1 ∧ ‖A‖ - 1 / (n + 1) < ‖A x‖ := fun n =>
    A.exists_lt_apply_of_lt_opNorm (by
      have h : (0:ℝ) < 1 / ((n:ℝ) + 1) := (by positivity)
      linarith)
  choose x hx1 hx2 using hseq
  have hxA : Tendsto (fun n => ‖A (x n)‖) atTop (𝓝 ‖A‖) := by
    have hup : ∀ n, ‖A (x n)‖ ≤ ‖A‖ := fun n =>
      (A.le_opNorm _).trans (by nlinarith [norm_nonneg (x n), hx1 n, norm_nonneg A])
    have hlow : Tendsto (fun n : ℕ => ‖A‖ - 1 / ((n:ℝ) + 1)) atTop (𝓝 ‖A‖) := by
      have h := (tendsto_const_nhds (x := ‖A‖)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => (hx2 n).le) hup
  -- compactness
  have hK := hA.isCompact_closure_image_closedBall 1
  have hmem : ∀ n, A (x n) ∈ closure (A '' Metric.closedBall 0 1) := fun n =>
    subset_closure ⟨x n, by simpa using (hx1 n).le, rfl⟩
  obtain ⟨y, -, φ, hφ, hy⟩ := hK.tendsto_subseq hmem
  have hyn : ‖y‖ = ‖A‖ :=
    tendsto_nhds_unique ((continuous_norm.tendsto y).comp hy) (hxA.comp hφ.tendsto_atTop)
  -- ‖y‖² ≤ ‖A† y‖
  set w := (ContinuousLinearMap.adjoint A) y
  have hinner : Tendsto (fun n => ⟪A (x (φ n)), y⟫_ℂ) atTop (𝓝 ⟪y, y⟫_ℂ) :=
    (hy.inner tendsto_const_nhds)
  have hbound : ∀ n, ‖⟪A (x (φ n)), y⟫_ℂ‖ ≤ ‖w‖ := fun n => by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    calc ‖⟪x (φ n), w⟫_ℂ‖ ≤ ‖x (φ n)‖ * ‖w‖ := norm_inner_le_norm _ _
      _ ≤ 1 * ‖w‖ := by gcongr; exact (hx1 _).le
      _ = ‖w‖ := one_mul _
  have hyw : ‖y‖ ^ 2 ≤ ‖w‖ := by
    have := le_of_tendsto ((continuous_norm.tendsto _).comp hinner)
      (Eventually.of_forall hbound)
    simpa [inner_self_eq_norm_sq_to_K] using this
  have hypos : 0 < ‖y‖ := by rw [hyn]; exact hpos
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hyw
  refine ⟨(‖w‖⁻¹ : ℂ) • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hwpos.ne']
  · apply le_antisymm
    · have := A.le_opNorm ((‖w‖⁻¹ : ℂ) • w)
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ hwpos.ne', mul_one] at this
      exact this
    · -- ‖A z‖ ‖y‖ ≥ |⟪A z, y⟫| = ‖w‖ ≥ ‖y‖²
      have e : ⟪A ((‖w‖⁻¹ : ℂ) • w), y⟫_ℂ = (‖w‖ : ℂ) := by
        rw [← ContinuousLinearMap.adjoint_inner_right, inner_smul_left,
          inner_self_eq_norm_sq_to_K]
        simp only [map_inv₀, Complex.conj_ofReal]
        push_cast
        field_simp
        first | rfl | norm_cast | simp
      have h1 := norm_inner_le_norm (𝕜 := ℂ) (A ((‖w‖⁻¹ : ℂ) • w)) y
      rw [e, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at h1
      rw [← hyn]
      nlinarith

/-- **Strict norm bound.** If `A` is compact and `‖A x‖ < c‖x‖` for all `x ≠ 0`, then `‖A‖ < c`. -/
theorem opNorm_lt_of_compact [Nontrivial E] (A : E →L[ℂ] F) (hA : IsCompactOperator A) {c : ℝ}
    (h : ∀ x : E, x ≠ 0 → ‖A x‖ < c * ‖x‖) : ‖A‖ < c := by
  obtain ⟨z, hz1, hz2⟩ := exists_norm_attained A hA
  have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz1; exact zero_ne_one hz1
  have := h z hz0
  rw [hz1, mul_one, hz2] at this
  exact this

end InverseProblemsLean.NormAttain
