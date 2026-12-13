import InverseProblemsLean.ODE.Flow1

/-!
# The flow of a `C^{1,1}` vector field with bounded derivative: existence and `C¹` dependence on
the initial point

For `V : E → E` (`E` Banach) with `‖DV‖ ≤ L` and `DV` `M`-Lipschitz, and `T ≥ 0`, there is a flow
`φ` on `[0, T]`, and for every `a` the solution `J` of the variational equation
`J' = DV(φ(t,a)) J`, `J(0) = id`, is the derivative of `φ t` at `a`; moreover `‖J t‖ ≤ e^{Lt}`.
-/

open Set Filter Topology
open scoped NNReal

namespace InverseProblemsLean.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {V : E → E} {DV : E → E →L[ℝ] E} {L : ℝ≥0} {M : ℝ}
  (hV : ∀ x, HasFDerivAt V (DV x) x) (hDV : ∀ x, ‖DV x‖ ≤ L)
  (hM : 0 ≤ M) (hDVl : ∀ x y, ‖DV x - DV y‖ ≤ M * ‖x - y‖)
include hV hDV

omit [CompleteSpace E] in
lemma cont_V : Continuous V := (lip_V hV hDV).continuous

/-- **existence of the flow** on `[0, T]` -/
theorem flow_exists {T : ℝ} (hT : 0 ≤ T) :
    ∃ φ : ℝ → E → E, (∀ a, φ 0 a = a) ∧ (∀ a, Continuous fun t => φ t a) ∧
      ∀ a, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => φ t a) (V (φ t a)) (Ici t) t := by
  have hfc : Continuous (Function.uncurry fun (_ : ℝ) (x : E) => V x) :=
    (cont_V hV hDV).comp continuous_snd
  have h := fun a : E => exists_solution_within hfc (fun _ => lip_V hV hDV) hT a
  choose φ' hc h0 hd using h
  exact ⟨fun t a => φ' a t, h0, hc, hd⟩

include hM hDVl in
/-- **existence of the variational solution** -/
theorem var_exists {T : ℝ} (hT : 0 ≤ T) {x : ℝ → E} (hx : ContinuousOn x (Icc 0 T)) :
    ∃ J : ℝ → E →L[ℝ] E, J 0 = ContinuousLinearMap.id ℝ E ∧ Continuous J ∧
      ∀ t ∈ Ico 0 T, HasDerivWithinAt J ((DV (x t)).comp (J t)) (Ici t) t := by
  set P : ℝ → ℝ := fun t => (projIcc 0 T hT t : ℝ)
  have hP : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have hDVc : Continuous DV := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨M, hM⟩) fun a b => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]; exact hDVl a b
  have hxP : Continuous fun t => x (P t) :=
    hx.comp_continuous hP fun t => (projIcc 0 T hT t).2
  set f : ℝ → (E →L[ℝ] E) → (E →L[ℝ] E) := fun t X => (DV (x (P t))).comp X
  have hfc : Continuous (Function.uncurry f) :=
    ((hDVc.comp (hxP.comp continuous_fst))).clm_comp continuous_snd
  have hK : ∀ t, LipschitzWith L (f t) := fun t => by
    refine LipschitzWith.of_dist_le_mul fun X Y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    simp only [f, ← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hDV _) (norm_nonneg _))
  obtain ⟨J, hJc, hJ0, hJd⟩ := exists_solution_within hfc hK hT (ContinuousLinearMap.id ℝ E)
  refine ⟨J, hJ0, hJc, fun t ht => ?_⟩
  have hPt : P t = t := by simp [P, projIcc_of_mem hT (Ico_subset_Icc_self ht)]
  have := hJd t ht
  simp only [f, hPt] at this
  exact this

include hM hDVl in
/-- **`C¹` dependence on the initial point** -/
theorem flow_C1 {T : ℝ} (hT : 0 ≤ T) :
    ∃ φ : ℝ → E → E, (∀ a, φ 0 a = a) ∧ (∀ a, Continuous fun t => φ t a) ∧
      (∀ a, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => φ t a) (V (φ t a)) (Ici t) t) ∧
      ∀ a, ∃ J : ℝ → E →L[ℝ] E, J 0 = ContinuousLinearMap.id ℝ E ∧ Continuous J ∧
        (∀ t ∈ Ico 0 T, HasDerivWithinAt J ((DV (φ t a)).comp (J t)) (Ici t) t) ∧
        ∀ t ∈ Icc 0 T, HasFDerivAt (φ t) (J t) a := by
  obtain ⟨φ, h0, hc, hd⟩ := flow_exists hV hDV hT
  refine ⟨φ, h0, hc, hd, fun a => ?_⟩
  obtain ⟨J, hJ0, hJc, hJd⟩ := var_exists hV hDV hM hDVl hT (hc a).continuousOn
  exact ⟨J, hJ0, hJc, hJd, fun t ht => flow_hasFDerivAt hV hDV hM hDVl h0
    (fun a => (hc a).continuousOn) hd hJ0 hJc.continuousOn hJd ht⟩

end InverseProblemsLean.ODE
