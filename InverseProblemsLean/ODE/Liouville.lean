import InverseProblemsLean.LinAlg.JacobiDet
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Liouville's formula and the transport (continuity) equation along a flow

For the linearised flow `J' = DY(ψ) J`, `J 0 = id`:  `d/dt log |det J| = tr DY(ψ)`.
Hence, if `ρ` solves the transport equation `Dρ·Y + ρ div Y = 0` (i.e. `div(ρY) = 0`), then
`ρ(ψ_t) |det J_t| = ρ(ψ_0)`: the flux through a ray tube is conserved.
-/

open Set Filter Topology

namespace InverseProblemsLean.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- matrix of a continuous linear map in the standard basis -/
noncomputable def matCLM : (E →L[ℝ] E) →L[ℝ] (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) :=
  LinearMap.toContinuousLinearMap
    (((LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E)).toLinearMap).comp
      (ContinuousLinearMap.coeLM ℝ))

lemma matCLM_apply (A : E →L[ℝ] E) :
    Matrix.of (matCLM A) = LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E) A := rfl

lemma det_matCLM (A : E →L[ℝ] E) :
    (Matrix.of (matCLM A)).det = LinearMap.det (A : E →ₗ[ℝ] E) := by
  rw [matCLM_apply, LinearMap.det_toMatrix]

/-- **Liouville's formula** (right derivative) -/
theorem hasDerivWithinAt_log_det_flow {J : ℝ → E →L[ℝ] E} {A : E →L[ℝ] E} {s : Set ℝ} {t : ℝ}
    (hJ : HasDerivWithinAt J (A.comp (J t)) s t) (hdet : LinearMap.det (J t : E →ₗ[ℝ] E) ≠ 0) :
    HasDerivWithinAt (fun t => Real.log |LinearMap.det (J t : E →ₗ[ℝ] E)|)
      (LinearMap.trace ℝ E A) s t := by
  have hM : HasDerivWithinAt (fun t => matCLM (J t)) (matCLM (A.comp (J t))) s t :=
    (matCLM (E := E)).hasFDerivAt.comp_hasDerivWithinAt t hJ
  have h0 : (Matrix.of (matCLM (J t))).det ≠ 0 := by rwa [det_matCLM]
  have h := LinAlg.hasDerivWithinAt_log_det hM h0
  simp only [det_matCLM] at h
  convert h using 1
  have hc : ((A.comp (J t) : E →L[ℝ] E) : E →ₗ[ℝ] E) = (A : E →ₗ[ℝ] E).comp (J t : E →ₗ[ℝ] E) :=
    rfl
  rw [matCLM_apply, matCLM_apply, hc, LinearMap.toMatrix_comp _
    (Module.finBasis ℝ E), ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have hu : IsUnit (LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E)
      (J t : E →ₗ[ℝ] E)).det := by
    rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.mpr hdet
  rw [Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, LinearMap.trace_eq_matrix_trace ℝ
    (Module.finBasis ℝ E)]

/-- **conservation of flux for the transport equation** `div(ρ Y) = 0` -/
theorem transport_conserved {Y : E → E} {ρ : E → ℝ} {ψ : ℝ → E} {J : ℝ → E →L[ℝ] E} {T : ℝ}
    (hT : 0 ≤ T) (hψc : Continuous ψ)
    (hψd : ∀ t ∈ Ico 0 T, HasDerivWithinAt ψ (Y (ψ t)) (Ici t) t)
    (hJ0 : J 0 = ContinuousLinearMap.id ℝ E) (hJc : Continuous J)
    (hJd : ∀ t ∈ Ico 0 T, HasDerivWithinAt J ((fderiv ℝ Y (ψ t)).comp (J t)) (Ici t) t)
    (hρ : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ ρ (ψ t)) (hρpos : ∀ t ∈ Icc 0 T, 0 < ρ (ψ t))
    (htr : ∀ t ∈ Icc 0 T,
      fderiv ℝ ρ (ψ t) (Y (ψ t)) + ρ (ψ t) * LinearMap.trace ℝ E (fderiv ℝ Y (ψ t)) = 0)
    (hdet : ∀ t ∈ Icc 0 T, LinearMap.det (J t : E →ₗ[ℝ] E) ≠ 0) :
    ∀ t ∈ Icc 0 T, ρ (ψ t) * |LinearMap.det (J t : E →ₗ[ℝ] E)| = ρ (ψ 0) := by
  set g : ℝ → ℝ := fun t => Real.log (ρ (ψ t)) + Real.log |LinearMap.det (J t : E →ₗ[ℝ] E)|
  have hdetc : Continuous fun t => LinearMap.det (J t : E →ₗ[ℝ] E) := by
    have : (fun t => LinearMap.det (J t : E →ₗ[ℝ] E)) =
        fun t => (Matrix.of (matCLM (J t))).det := by funext t; rw [det_matCLM]
    rw [this]
    exact (LinAlg.differentiable_detF.continuous.comp ((matCLM (E := E)).continuous.comp hJc))
  have hgc : ContinuousOn g (Icc 0 T) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.add ?_ ?_
    · exact ((hρ t ht).continuousAt.comp hψc.continuousAt).log (hρpos t ht).ne'
    · exact (continuous_abs.comp hdetc).continuousAt.log (abs_pos.mpr (hdet t ht)).ne'
  have hgd : ∀ t ∈ Ico 0 T, HasDerivWithinAt g 0 (Ici t) t := by
    intro t ht
    have htI := Ico_subset_Icc_self ht
    have h1 := ((hρ t htI).hasFDerivAt.comp_hasDerivWithinAt t (hψd t ht)).log
      (hρpos t htI).ne'
    have h2 := hasDerivWithinAt_log_det_flow (hJd t ht) (hdet t htI)
    have := h1.add h2
    convert this using 1
    all_goals first
      | rfl
      | (have hp := (hρpos t htI).ne'
         rw [Function.comp_apply]
         field_simp
         linarith [htr t htI])
  intro t ht
  have hc := constant_of_has_deriv_right_zero hgc hgd t ht
  simp only [g, hJ0] at hc
  have hid : LinearMap.det ((ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 := by
    simp
  rw [hid, abs_one, Real.log_one, add_zero, ← Real.log_mul (hρpos t ht).ne'
    (abs_pos.mpr (hdet t ht)).ne'] at hc
  have hpos' : 0 < ρ (ψ t) * |LinearMap.det (J t : E →ₗ[ℝ] E)| :=
    mul_pos (hρpos t ht) (abs_pos.mpr (hdet t ht))
  exact Real.log_injOn_pos hpos' (hρpos 0 ⟨le_rfl, hT⟩) hc

/-- **amplitude along a ray tube**: if `A > 0` solves the transport equation
`div(A² Y) = 0`, i.e. `2 A DA·Y + A² div Y = 0`, then `A(ψ_t) = A(ψ_0) / √|det Dψ_t|`. -/
theorem amplitude_formula {Y : E → E} {A : E → ℝ} {ψ : ℝ → E} {J : ℝ → E →L[ℝ] E} {T : ℝ}
    (hT : 0 ≤ T) (hψc : Continuous ψ)
    (hψd : ∀ t ∈ Ico 0 T, HasDerivWithinAt ψ (Y (ψ t)) (Ici t) t)
    (hJ0 : J 0 = ContinuousLinearMap.id ℝ E) (hJc : Continuous J)
    (hJd : ∀ t ∈ Ico 0 T, HasDerivWithinAt J ((fderiv ℝ Y (ψ t)).comp (J t)) (Ici t) t)
    (hA : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ A (ψ t)) (hApos : ∀ t ∈ Icc 0 T, 0 < A (ψ t))
    (htr : ∀ t ∈ Icc 0 T, 2 * A (ψ t) * fderiv ℝ A (ψ t) (Y (ψ t)) +
      A (ψ t) ^ 2 * LinearMap.trace ℝ E (fderiv ℝ Y (ψ t)) = 0)
    (hdet : ∀ t ∈ Icc 0 T, LinearMap.det (J t : E →ₗ[ℝ] E) ≠ 0) :
    ∀ t ∈ Icc 0 T, A (ψ t) = A (ψ 0) / √|LinearMap.det (J t : E →ₗ[ℝ] E)| := by
  have hc := transport_conserved (ρ := fun x => A x ^ 2) hT hψc hψd hJ0 hJc hJd
    (fun t ht => (hA t ht).pow 2) (fun t ht => pow_pos (hApos t ht) 2)
    (fun t ht => by
      have hd : fderiv ℝ (fun x => A x ^ 2) (ψ t) = (2 * A (ψ t)) • fderiv ℝ A (ψ t) := by
        have := ((hA t ht).hasFDerivAt.pow 2).fderiv
        rw [this]; simp
      rw [hd, ContinuousLinearMap.smul_apply, smul_eq_mul]
      exact htr t ht)
    hdet
  intro t ht
  have h := hc t ht
  have hd0 : 0 < |LinearMap.det (J t : E →ₗ[ℝ] E)| := abs_pos.mpr (hdet t ht)
  have hs : 0 < √|LinearMap.det (J t : E →ₗ[ℝ] E)| := Real.sqrt_pos.mpr hd0
  rw [eq_div_iff hs.ne']
  have h2 : (A (ψ t) * √|LinearMap.det (J t : E →ₗ[ℝ] E)|) ^ 2 = A (ψ 0) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hd0.le]; exact h
  have := hApos t ht
  have := hApos 0 ⟨le_rfl, hT⟩
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h2

end InverseProblemsLean.ODE
