import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Jacobi's formula: `d/dt log |det M(t)| = tr (M(0)⁻¹ M'(0))`

Matrices are written as functions `ι → ι → ℝ` (with the product norm) to have a normed space.
-/

open Matrix Polynomial Filter Topology

namespace InverseProblemsLean.LinAlg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `det` as a function on `ι → ι → ℝ` -/
noncomputable def detF (A : ι → ι → ℝ) : ℝ := (Matrix.of A).det

lemma detF_eq (A : ι → ι → ℝ) :
    detF A = ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i, A (σ i) i := by
  unfold detF; rw [Matrix.det_apply]; simp [Units.smul_def]

lemma differentiable_detF : Differentiable ℝ (detF (ι := ι)) := by
  have : (detF (ι := ι)) = fun A => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i, A (σ i) i :=
    funext detF_eq
  rw [this]
  intro A
  have he : ∀ j k : ι, DifferentiableAt ℝ (fun A : ι → ι → ℝ => A j k) A := fun j k =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) j)).differentiableAt
  refine DifferentiableAt.fun_sum fun σ _ => (differentiableAt_const _).mul ?_
  exact (HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => (he (σ i) i).hasFDerivAt).differentiableAt

/-- the line derivative of `det` -/
lemma hasDerivAt_det_line (A B : ι → ι → ℝ) (hA : (Matrix.of A).det ≠ 0) :
    HasDerivAt (fun s : ℝ => detF (A + s • B))
      ((Matrix.of A).det * trace ((Matrix.of A)⁻¹ * Matrix.of B)) 0 := by
  set N := (Matrix.of A)⁻¹ * Matrix.of B
  have hinv : Matrix.of A * (Matrix.of A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by
    rw [isUnit_iff_ne_zero]; exact hA)
  have heq : ∀ s : ℝ, detF (A + s • B) = (Matrix.of A).det *
      (1 + trace N * s + (det (1 + (X : ℝ[X]) • N.map C)).divX.divX.eval s * s ^ 2) := by
    intro s
    rw [← det_one_add_smul]
    unfold detF
    rw [← det_mul]
    congr 1
    rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc, hinv, one_mul]
    rfl
  set P := (det (1 + (X : ℝ[X]) • N.map C)).divX.divX
  have h1 : HasDerivAt (fun s : ℝ => (Matrix.of A).det *
      (1 + trace N * s + P.eval s * s ^ 2)) ((Matrix.of A).det * (trace N)) 0 := by
    have hp := (P.hasDerivAt (0:ℝ)).mul ((hasDerivAt_id (0:ℝ)).pow 2)
    have := (((hasDerivAt_id (0:ℝ)).const_mul (trace N)).const_add 1).add hp
    have := this.const_mul (Matrix.of A).det
    convert this using 1 <;> simp
  exact h1.congr_of_eventuallyEq (Eventually.of_forall heq)

/-- **Jacobi's formula** -/
theorem hasDerivAt_log_det {M : ℝ → ι → ι → ℝ} {M' : ι → ι → ℝ} (hM : HasDerivAt M M' 0)
    (h0 : (Matrix.of (M 0)).det ≠ 0) :
    HasDerivAt (fun t => Real.log |(Matrix.of (M t)).det|)
      (trace ((Matrix.of (M 0))⁻¹ * Matrix.of M')) 0 := by
  have hD := (differentiable_detF (ι := ι) (M 0)).hasFDerivAt
  have hcomp : HasDerivAt (fun t => detF (M t)) (fderiv ℝ detF (M 0) M') 0 :=
    hD.comp_hasDerivAt 0 hM
  -- identify the derivative of `det` through the line derivative
  have hline := hasDerivAt_det_line (M 0) M' h0
  have hl2 : HasDerivAt (fun s : ℝ => detF (M 0 + s • M')) (fderiv ℝ detF (M 0) M') 0 := by
    have hγ : HasDerivAt (fun s : ℝ => M 0 + s • M') M' 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const M').const_add (M 0)
    have hD' : HasFDerivAt detF (fderiv ℝ detF (M 0)) (M 0 + (0:ℝ) • M') := by simpa using hD
    exact hD'.comp_hasDerivAt (0:ℝ) hγ
  have hval := hl2.unique hline
  rw [hval] at hcomp
  have hlog := hcomp.log (by simpa [detF] using h0)
  have habs : (fun t => Real.log |(Matrix.of (M t)).det|) = fun t => Real.log (detF (M t)) := by
    funext t; simp [detF, Real.log_abs]
  rw [habs]
  convert hlog using 1
  simp only [detF]
  field_simp

/-- the derivative of `det` at an invertible matrix -/
lemma fderiv_detF (A B : ι → ι → ℝ) (hA : (Matrix.of A).det ≠ 0) :
    fderiv ℝ detF A B = (Matrix.of A).det * trace ((Matrix.of A)⁻¹ * Matrix.of B) := by
  have hD := (differentiable_detF (ι := ι) A).hasFDerivAt
  have hγ : HasDerivAt (fun s : ℝ => A + s • B) B 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const B).const_add A
  have hD' : HasFDerivAt detF (fderiv ℝ detF A) (A + (0:ℝ) • B) := by simpa using hD
  exact (hD'.comp_hasDerivAt (0:ℝ) hγ).unique (hasDerivAt_det_line A B hA)

/-- **Jacobi's formula**, within a set and at any point -/
theorem hasDerivWithinAt_log_det {M : ℝ → ι → ι → ℝ} {M' : ι → ι → ℝ} {s : Set ℝ} {t : ℝ}
    (hM : HasDerivWithinAt M M' s t) (h0 : (Matrix.of (M t)).det ≠ 0) :
    HasDerivWithinAt (fun t => Real.log |(Matrix.of (M t)).det|)
      (trace ((Matrix.of (M t))⁻¹ * Matrix.of M')) s t := by
  have hD := (differentiable_detF (ι := ι) (M t)).hasFDerivAt
  have hcomp := hD.comp_hasDerivWithinAt t hM
  rw [fderiv_detF _ _ h0] at hcomp
  have hlog := hcomp.log (by simpa [detF] using h0)
  have habs : (fun t => Real.log |(Matrix.of (M t)).det|) = fun t => Real.log (detF (M t)) := by
    funext t; simp [detF, Real.log_abs]
  rw [habs]
  convert hlog using 1
  all_goals first
    | rfl
    | (have : (detF ∘ M) t = (Matrix.of (M t)).det := rfl
       rw [this]; field_simp)

end InverseProblemsLean.LinAlg
