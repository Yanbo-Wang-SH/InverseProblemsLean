import InverseProblemsLean.ODE.Flow2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# From `C²` with bounded first and second derivatives to the hypotheses of `flow_C1`
-/

open Set Filter Topology
open scoped NNReal

namespace InverseProblemsLean.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `C²` with `‖D²V‖ ≤ M` gives `DV` `M`-Lipschitz -/
lemma fderiv_lip_of_C2 {V : E → E} (hV : ContDiff ℝ 2 V) {M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ M) (x y : E) :
    ‖fderiv ℝ V x - fderiv ℝ V y‖ ≤ M * ‖x - y‖ := by
  have hd : Differentiable ℝ (fderiv ℝ V) :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hd z).hasFDerivAt.hasFDerivWithinAt) (fun z _ => hM z) (mem_univ _) (mem_univ _)

variable [CompleteSpace E]

/-- **`flow_C1` for a `C²` field with bounded `DV`, `D²V`** -/
theorem flow_C1_of_C2 {V : E → E} (hV : ContDiff ℝ 2 V) {L : ℝ≥0} {M : ℝ}
    (hL : ∀ x, ‖fderiv ℝ V x‖ ≤ L) (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    ∃ φ : ℝ → E → E, (∀ a, φ 0 a = a) ∧ (∀ a, Continuous fun t => φ t a) ∧
      (∀ a, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => φ t a) (V (φ t a)) (Ici t) t) ∧
      ∀ a, ∃ J : ℝ → E →L[ℝ] E, J 0 = ContinuousLinearMap.id ℝ E ∧ Continuous J ∧
        (∀ t ∈ Ico 0 T, HasDerivWithinAt J ((fderiv ℝ V (φ t a)).comp (J t)) (Ici t) t) ∧
        ∀ t ∈ Icc 0 T, HasFDerivAt (φ t) (J t) a := by
  have hdiff : Differentiable ℝ V := hV.differentiable (by norm_num)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  exact flow_C1 (fun x => (hdiff x).hasFDerivAt) hL hM0 (fderiv_lip_of_C2 hV hM) hT

/-- **`flow_C1` for a compactly supported `C²` field** -/
theorem flow_C1_of_cs {V : E → E} (hV : ContDiff ℝ 2 V) (hs : HasCompactSupport V) {T : ℝ}
    (hT : 0 ≤ T) :
    ∃ φ : ℝ → E → E, (∀ a, φ 0 a = a) ∧ (∀ a, Continuous fun t => φ t a) ∧
      (∀ a, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => φ t a) (V (φ t a)) (Ici t) t) ∧
      ∀ a, ∃ J : ℝ → E →L[ℝ] E, J 0 = ContinuousLinearMap.id ℝ E ∧ Continuous J ∧
        (∀ t ∈ Ico 0 T, HasDerivWithinAt J ((fderiv ℝ V (φ t a)).comp (J t)) (Ici t) t) ∧
        ∀ t ∈ Icc 0 T, HasFDerivAt (φ t) (J t) a := by
  have h1 : Continuous (fderiv ℝ V) := hV.continuous_fderiv (by norm_num)
  have hV1 : ContDiff ℝ 1 (fderiv ℝ V) := hV.fderiv_right (m := 1) (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ V)) := hV1.continuous_fderiv (by norm_num)
  obtain ⟨C1, hC1⟩ := h1.bounded_above_of_compact_support (hs.fderiv (𝕜 := ℝ))
  obtain ⟨C2, hC2⟩ := h2.bounded_above_of_compact_support ((hs.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  exact flow_C1_of_C2 hV (L := ⟨max C1 0, le_max_right _ _⟩)
    (fun z => (hC1 z).trans (le_max_left _ _)) hC2 hT

end InverseProblemsLean.ODE
