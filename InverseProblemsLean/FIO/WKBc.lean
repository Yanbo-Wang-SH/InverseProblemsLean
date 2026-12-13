import InverseProblemsLean.FIO.Transport

/-!
# The WKB identity for `P = −div(a ∇·) + c` acting on `e^{ikφ} B` (complex amplitudes)

`Pc a c u = −Σᵢ ∂ᵢ(Du(a eᵢ)) + c u` (`= −div(a∇u) + cu` for symmetric `a`).  With
`ψᵢ = Dφ(a eᵢ)`, `βᵢ = DB(a eᵢ)`:
`Pc(e^{ikφ}B) = e^{ikφ}[k² Σ Dφ(eᵢ)ψᵢ B − ik Σ(Dφ(eᵢ)βᵢ + ψᵢ DB(eᵢ) + Dψᵢ(eᵢ) B) + Pc B]`
(`Pc_wkb`).
-/

open Set Filter Topology Metric Complex
open scoped ContDiff InnerProductSpace

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `P u = −Σᵢ ∂ᵢ (Du(a eᵢ)) + c u` -/
noncomputable def Pc (a : E → E →L[ℝ] E) (c : E → ℝ) (u : E → ℂ) (x : E) : ℂ :=
  -∑ i, fderiv ℝ (fun y => fderiv ℝ u y (a y (PDE.bas E i))) x (PDE.bas E i) + (c x : ℂ) * u x

/-- `div(a∇φ) = Σᵢ ∂ᵢ (Dφ(a eᵢ))` for real `φ` -/
noncomputable def Pdiv (a : E → E →L[ℝ] E) (φ : E → ℝ) (x : E) : ℝ :=
  ∑ i, fderiv ℝ (fun y => fderiv ℝ φ y (a y (PDE.bas E i))) x (PDE.bas E i)

lemma hasFDerivAt_expphase {φ : E → ℝ} {y : E} (hφ : DifferentiableAt ℝ φ y) (k : ℝ) :
    HasFDerivAt (fun y => cexp (I * k * φ y))
      (cexp (I * k * φ y) • ((I * k) • (ofRealCLM.comp (fderiv ℝ φ y)))) y := by
  have h1 : HasFDerivAt (fun y => (φ y : ℂ)) (ofRealCLM.comp (fderiv ℝ φ y)) y :=
    ofRealCLM.hasFDerivAt.comp y hφ.hasFDerivAt
  have h2 := (h1.const_mul (I * k)).cexp
  simpa [mul_assoc] using h2

/-- the derivative of `e^{ikφ} B` in a direction -/
lemma fderiv_wkb_apply {φ : E → ℝ} {B : E → ℂ} {y : E} (hφ : DifferentiableAt ℝ φ y)
    (hB : DifferentiableAt ℝ B y) (k : ℝ) (h : E) :
    fderiv ℝ (fun y => cexp (I * k * φ y) * B y) y h =
      cexp (I * k * φ y) * (I * k * fderiv ℝ φ y h * B y + fderiv ℝ B y h) := by
  have := (hasFDerivAt_expphase hφ k).mul hB.hasFDerivAt
  rw [show (fun y => cexp (I * k * φ y) * B y) = (fun y => cexp (I * k * φ y)) * B from rfl, this.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  ring

/-- one term of `Pc(e^{ikφ}B)` -/
lemma wkb_term {a : E → E →L[ℝ] E} {φ : E → ℝ} {B : E → ℂ} {x : E} (ha : ContDiffAt ℝ 1 a x)
    (hφ : ContDiffAt ℝ 2 φ x) (hB : ContDiffAt ℝ 2 B x) (k : ℝ) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ (fun y => cexp (I * k * φ y) * B y) y (a y v)) x w =
      cexp (I * k * φ x) * (I * k * fderiv ℝ φ x w *
          (I * k * fderiv ℝ φ x (a x v) * B x + fderiv ℝ B x (a x v)) +
        (I * k * (fderiv ℝ (fun y => fderiv ℝ φ y (a y v)) x w * B x +
          fderiv ℝ φ x (a x v) * fderiv ℝ B x w) +
        fderiv ℝ (fun y => fderiv ℝ B y (a y v)) x w)) := by
  have hφe : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 φ y := hφ.eventually (by simp)
  have hBe : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 B y := hB.eventually (by simp)
  have hev : (fun y => fderiv ℝ (fun y => cexp (I * k * φ y) * B y) y (a y v)) =ᶠ[𝓝 x]
      fun y => cexp (I * k * φ y) * (I * k * fderiv ℝ φ y (a y v) * B y + fderiv ℝ B y (a y v)) := by
    filter_upwards [hφe, hBe] with y h1 h2
    exact fderiv_wkb_apply (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num)) k _
  rw [hev.fderiv_eq]
  have hφd : DifferentiableAt ℝ φ x := hφ.differentiableAt (by norm_num)
  have hBd : DifferentiableAt ℝ B x := hB.differentiableAt (by norm_num)
  have hDφ : DifferentiableAt ℝ (fderiv ℝ φ) x := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)
  have hDB : DifferentiableAt ℝ (fderiv ℝ B) x := (hB.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)
  have had : DifferentiableAt ℝ (fun y => a y v) x :=
    ((ha.differentiableAt (by norm_num)).clm_apply (differentiableAt_const v))
  have hψ : DifferentiableAt ℝ (fun y => fderiv ℝ φ y (a y v)) x := hDφ.clm_apply had
  have hβ : DifferentiableAt ℝ (fun y => fderiv ℝ B y (a y v)) x := hDB.clm_apply had
  have hψc : DifferentiableAt ℝ (fun y => ((fderiv ℝ φ y (a y v) : ℝ) : ℂ)) x :=
    ofRealCLM.differentiableAt.comp x hψ
  have hH : DifferentiableAt ℝ
      (fun y => I * k * fderiv ℝ φ y (a y v) * B y + fderiv ℝ B y (a y v)) x :=
    ((hψc.const_mul (I * k)).mul hBd).add hβ
  have he := hasFDerivAt_expphase hφd k
  have h := he.mul hH.hasFDerivAt
  rw [show (fun y => cexp (I * k * φ y) * (I * k * fderiv ℝ φ y (a y v) * B y + fderiv ℝ B y (a y v))) =
    (fun y => cexp (I * k * φ y)) * (fun y => I * k * fderiv ℝ φ y (a y v) * B y + fderiv ℝ B y (a y v))
    from rfl, h.fderiv]
  have hHd : fderiv ℝ (fun y => I * k * fderiv ℝ φ y (a y v) * B y + fderiv ℝ B y (a y v)) x w =
      I * k * (fderiv ℝ (fun y => fderiv ℝ φ y (a y v)) x w * B x + fderiv ℝ φ x (a x v) * fderiv ℝ B x w) +
        fderiv ℝ (fun y => fderiv ℝ B y (a y v)) x w := by
    have h1 := (((ofRealCLM.hasFDerivAt.comp x hψ.hasFDerivAt).const_mul (I * k)).mul hBd.hasFDerivAt).add
      hβ.hasFDerivAt
    rw [HasFDerivAt.fderiv (f := fun y => I * k * ((fderiv ℝ φ y (a y v) : ℝ) : ℂ) * B y +
      fderiv ℝ B y (a y v)) h1]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ofRealCLM_apply, Function.comp_apply]
    ring
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  rw [hHd]
  ring

/-- **the WKB identity for `P`** -/
theorem Pc_wkb {a : E → E →L[ℝ] E} {c : E → ℝ} {φ : E → ℝ} {B : E → ℂ} {x : E}
    (ha : ContDiffAt ℝ 1 a x) (hφ : ContDiffAt ℝ 2 φ x) (hB : ContDiffAt ℝ 2 B x) (k : ℝ) :
    Pc a c (fun y => cexp (I * k * φ y) * B y) x =
      cexp (I * k * φ x) * (∑ i, ((k : ℂ) ^ 2 * (fderiv ℝ φ x (PDE.bas E i) *
          fderiv ℝ φ x (a x (PDE.bas E i)) : ℝ) * B x -
        I * k * ((fderiv ℝ φ x (PDE.bas E i) : ℂ) * fderiv ℝ B x (a x (PDE.bas E i)) +
          (fderiv ℝ φ x (a x (PDE.bas E i)) : ℂ) * fderiv ℝ B x (PDE.bas E i) +
          (fderiv ℝ (fun y => fderiv ℝ φ y (a y (PDE.bas E i))) x (PDE.bas E i) : ℂ) * B x) -
        fderiv ℝ (fun y => fderiv ℝ B y (a y (PDE.bas E i))) x (PDE.bas E i)) + (c x : ℂ) * B x) := by
  simp only [Pc]
  rw [Finset.sum_congr rfl (fun i _ => wkb_term ha hφ hB k (PDE.bas E i) (PDE.bas E i))]
  rw [mul_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring_nf
    rw [I_sq]
    ring
  · ring

end InverseProblemsLean.FIO
