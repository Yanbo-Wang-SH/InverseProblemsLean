import InverseProblemsLean.FIO.Slice

/-!
# The Hamilton velocity of `p = √⟨aξ, ξ⟩`

`psym_dξ`: `∂_ξ p(x, ξ) h = ⟨a(x)ξ, h⟩ / p(x, ξ)`; `psym_vel`: `(hamV p (x, ξ))₁ = p⁻¹ a(x)ξ`
(for symmetric `a(x)` and `⟨a(x)ξ, ξ⟩ > 0`).
-/

open Set Filter Topology Metric
open scoped ContDiff InnerProductSpace

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma psym_dξ {a : E → E →L[ℝ] E} {x ξ : E} (ha : DifferentiableAt ℝ a x)
    (hsym : ∀ u v, ⟪a x u, v⟫_ℝ = ⟪u, a x v⟫_ℝ) (hpos : 0 < ⟪a x ξ, ξ⟫_ℝ) (h : E) :
    dξp (psym a) (x, ξ) h = ⟪a x ξ, h⟫_ℝ / psym a (x, ξ) := by
  set Q : E × E → ℝ := fun q => ⟪a q.1 q.2, q.2⟫_ℝ
  have hQ : HasFDerivAt Q (fderiv ℝ Q (x, ξ)) (x, ξ) := by
    have h1 : DifferentiableAt ℝ (fun q : E × E => a q.1) (x, ξ) :=
      ha.comp (x, ξ) differentiableAt_fst
    exact ((h1.clm_apply differentiableAt_snd).inner ℝ differentiableAt_snd).hasFDerivAt
  have hQv : fderiv ℝ Q (x, ξ) (0, h) = 2 * ⟪a x ξ, h⟫_ℝ := by
    have h1 : HasFDerivAt (fun q : E × E => a q.1) ((fderiv ℝ a x).comp (ContinuousLinearMap.fst ℝ E E)) (x, ξ) :=
      ha.hasFDerivAt.comp (x, ξ) hasFDerivAt_fst
    have h2 := (h1.clm_apply hasFDerivAt_snd).inner ℝ hasFDerivAt_snd
    rw [h2.fderiv]
    simp [hsym]
    rw [← hsym h ξ, real_inner_comm ((a x) h) ξ]; ring
  have hp : HasFDerivAt (psym a) ((1 / (2 * Real.sqrt (Q (x, ξ)))) • fderiv ℝ Q (x, ξ)) (x, ξ) := by
    have := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt (x, ξ) hQ
    exact this
  rw [dξp_apply, hp.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hQv, psym]
  have hs : Real.sqrt ⟪a x ξ, ξ⟫_ℝ ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  show 1 / (2 * Real.sqrt ⟪a x ξ, ξ⟫_ℝ) * (2 * ⟪a x ξ, h⟫_ℝ) = ⟪a x ξ, h⟫_ℝ / Real.sqrt ⟪a x ξ, ξ⟫_ℝ
  field_simp

lemma psym_vel {a : E → E →L[ℝ] E} {x ξ : E} (ha : DifferentiableAt ℝ a x)
    (hsym : ∀ u v, ⟪a x u, v⟫_ℝ = ⟪u, a x v⟫_ℝ) (hpos : 0 < ⟪a x ξ, ξ⟫_ℝ) :
    (hamV (psym a) (x, ξ)).1 = (psym a (x, ξ))⁻¹ • a x ξ := by
  refine ext_inner_right ℝ fun h => ?_
  rw [inner_hamV_fst, psym_dξ ha hsym hpos, inner_smul_left]
  simp [div_eq_inv_mul]

end InverseProblemsLean.FIO
