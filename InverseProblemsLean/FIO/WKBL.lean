import InverseProblemsLean.FIO.WKBt

/-!
# The full WKB identity for `L = ∂_τ² + P`

`Lop a c U τ x = ∂_τ² U + P(U τ)(x)`.  `L_wkb`: `L(e^{ikφ}B) = e^{ikφ}[...]` (sum of `dd_wkb` and
`Pc_wkb`); `sum_sym1`, `sum_sym2`: the sums over the basis for symmetric `a`; `L_wkb_red`: under
`∇ₓφ = Ξ`, `∂_τφ = −p`, `p² = ⟨aΞ, Ξ⟩`,
`L(e^{ikφ}B) = e^{ikφ}[ik(∂_τ²φ B − 2p ∂_τB − 2 DB(aΞ) − div(a∇φ) B) + L B]`.
-/

open Set Filter Topology Metric Complex
open scoped ContDiff InnerProductSpace

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `L U = ∂_τ² U + P U` -/
noncomputable def Lop (a : E → E →L[ℝ] E) (c : E → ℝ) (U : ℝ → E → ℂ) (τ : ℝ) (x : E) : ℂ :=
  deriv (fun s => deriv (fun s' => U s' x) s) τ + Pc a c (U τ) x

lemma contDiffAt_slice_t {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E → F}
    {τ : ℝ} {x : E} {n : WithTop ℕ∞} (h : ContDiffAt ℝ n (fun w : ℝ × E => f w.1 w.2) (τ, x)) :
    ContDiffAt ℝ n (fun s => f s x) τ :=
  h.comp (f := fun s : ℝ => ((s, x) : ℝ × E)) τ (by fun_prop)

lemma contDiffAt_slice_x {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E → F}
    {τ : ℝ} {x : E} {n : WithTop ℕ∞} (h : ContDiffAt ℝ n (fun w : ℝ × E => f w.1 w.2) (τ, x)) :
    ContDiffAt ℝ n (f τ) x :=
  h.comp (f := fun y : E => ((τ, y) : ℝ × E)) x (by fun_prop)

/-- **the full WKB identity** -/
theorem L_wkb {a : E → E →L[ℝ] E} {c : E → ℝ} {φ : ℝ → E → ℝ} {B : ℝ → E → ℂ} {τ : ℝ} {x : E}
    (ha : ContDiffAt ℝ 1 a x) (hφ : ContDiffAt ℝ 2 (fun w : ℝ × E => φ w.1 w.2) (τ, x))
    (hB : ContDiffAt ℝ 2 (fun w : ℝ × E => B w.1 w.2) (τ, x)) (k : ℝ) :
    Lop a c (fun s y => cexp (I * k * φ s y) * B s y) τ x =
      cexp (I * k * φ τ x) * (
        (I * k * deriv (deriv fun s => φ s x) τ - (k : ℂ) ^ 2 * (deriv (fun s => φ s x) τ) ^ 2) * B τ x +
        2 * I * k * deriv (fun s => φ s x) τ * deriv (fun s => B s x) τ +
        deriv (deriv fun s => B s x) τ +
        (∑ i, ((k : ℂ) ^ 2 * (fderiv ℝ (φ τ) x (PDE.bas E i) *
          fderiv ℝ (φ τ) x (a x (PDE.bas E i)) : ℝ) * B τ x -
        I * k * ((fderiv ℝ (φ τ) x (PDE.bas E i) : ℂ) * fderiv ℝ (B τ) x (a x (PDE.bas E i)) +
          (fderiv ℝ (φ τ) x (a x (PDE.bas E i)) : ℂ) * fderiv ℝ (B τ) x (PDE.bas E i) +
          (fderiv ℝ (fun y => fderiv ℝ (φ τ) y (a y (PDE.bas E i))) x (PDE.bas E i) : ℂ) * B τ x) -
        fderiv ℝ (fun y => fderiv ℝ (B τ) y (a y (PDE.bas E i))) x (PDE.bas E i)) + (c x : ℂ) * B τ x)) := by
  unfold Lop
  rw [dd_wkb (φ := fun s => φ s x) (B := fun s => B s x) (contDiffAt_slice_t hφ) (contDiffAt_slice_t hB) k]
  beta_reduce
  rw [Pc_wkb ha (contDiffAt_slice_x hφ) (contDiffAt_slice_x hB) k]
  ring

/-- `Σᵢ ⟨Ξ, eᵢ⟩⟨Ξ, a eᵢ⟩ = ⟨aΞ, Ξ⟩` for symmetric `a` -/
lemma sum_sym1 {A : E →L[ℝ] E} (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (Ξ : E) :
    ∑ i, ⟪Ξ, PDE.bas E i⟫_ℝ * ⟪Ξ, A (PDE.bas E i)⟫_ℝ = ⟪A Ξ, Ξ⟫_ℝ := by
  have h := (PDE.bas E).sum_inner_mul_inner (A Ξ) Ξ
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hA Ξ (PDE.bas E i), real_inner_comm (PDE.bas E i) Ξ]
  ring

lemma sum_basis_clm (L : E →L[ℝ] ℂ) (v : E) :
    ∑ i, ((⟪v, PDE.bas E i⟫_ℝ : ℝ) : ℂ) * L (PDE.bas E i) = L v := by
  conv_rhs => rw [← (PDE.bas E).sum_repr' v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, real_inner_comm, Complex.real_smul]

/-- `Σᵢ (⟨Ξ, eᵢ⟩ L(a eᵢ) + ⟨Ξ, a eᵢ⟩ L(eᵢ)) = 2 L(aΞ)` for symmetric `a` -/
lemma sum_sym2 {A : E →L[ℝ] E} (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (Ξ : E) (L : E →L[ℝ] ℂ) :
    ∑ i, (((⟪Ξ, PDE.bas E i⟫_ℝ : ℝ) : ℂ) * L (A (PDE.bas E i)) +
      ((⟪Ξ, A (PDE.bas E i)⟫_ℝ : ℝ) : ℂ) * L (PDE.bas E i)) = 2 * L (A Ξ) := by
  have h1 := sum_basis_clm (L.comp A) Ξ
  simp only [ContinuousLinearMap.comp_apply] at h1
  rw [Finset.sum_add_distrib, h1]
  have : ∑ i, ((⟪Ξ, A (PDE.bas E i)⟫_ℝ : ℝ) : ℂ) * L (PDE.bas E i) = L (A Ξ) := by
    rw [← sum_basis_clm L (A Ξ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA]
  rw [this]; ring

/-- **the reduced WKB identity** (eikonal and symmetry used) -/
theorem L_wkb_red {a : E → E →L[ℝ] E} {c : E → ℝ} {φ : ℝ → E → ℝ} {B : ℝ → E → ℂ} {τ : ℝ} {x : E}
    (ha : ContDiffAt ℝ 1 a x) (hsym : ∀ u v, ⟪a x u, v⟫_ℝ = ⟪u, a x v⟫_ℝ)
    (hφ : ContDiffAt ℝ 2 (fun w : ℝ × E => φ w.1 w.2) (τ, x))
    (hB : ContDiffAt ℝ 2 (fun w : ℝ × E => B w.1 w.2) (τ, x)) {Ξ : E} {p : ℝ}
    (hgrad : fderiv ℝ (φ τ) x = innerSL ℝ Ξ) (hdt : deriv (fun s => φ s x) τ = -p)
    (hp2 : p ^ 2 = ⟪a x Ξ, Ξ⟫_ℝ) (k : ℝ) :
    Lop a c (fun s y => cexp (I * k * φ s y) * B s y) τ x =
      cexp (I * k * φ τ x) * (I * k * (deriv (deriv fun s => φ s x) τ * B τ x -
        2 * p * deriv (fun s => B s x) τ - 2 * fderiv ℝ (B τ) x (a x Ξ) - Pdiv a (φ τ) x * B τ x) +
        Lop a c B τ x) := by
  rw [L_wkb ha hφ hB k]
  have hg : ∀ h, fderiv ℝ (φ τ) x h = ⟪Ξ, h⟫_ℝ := fun h => by rw [hgrad, innerSL_apply_apply]
  simp only [hg]
  have h1 := sum_sym1 (A := a x) hsym Ξ
  have h2 := sum_sym2 (A := a x) hsym Ξ (fderiv ℝ (B τ) x)
  set D := deriv (fun s => B s x) τ
  set DD := deriv (deriv fun s => B s x) τ
  have hsplit : ∀ (f1 : Fin (Module.finrank ℝ E) → ℝ) (f2 f3 : Fin (Module.finrank ℝ E) → ℂ)
      (f4 : Fin (Module.finrank ℝ E) → ℝ) (f5 : Fin (Module.finrank ℝ E) → ℂ),
      ∑ i, ((k : ℂ) ^ 2 * (f1 i : ℂ) * B τ x - I * k * (f2 i + f3 i + (f4 i : ℂ) * B τ x) - f5 i) =
        (k : ℂ) ^ 2 * ((∑ i, f1 i : ℝ) : ℂ) * B τ x - I * k * ((∑ i, (f2 i + f3 i)) +
          ((∑ i, f4 i : ℝ) : ℂ) * B τ x) - ∑ i, f5 i := by
    intro f1 f2 f3 f4 f5
    push_cast
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_add]
  rw [hsplit]
  rw [h1, h2]
  unfold Lop Pc Pdiv
  rw [hdt]
  push_cast
  rw [show ((⟪a x Ξ, Ξ⟫_ℝ : ℝ) : ℂ) = ((p : ℝ) : ℂ) ^ 2 by rw [← hp2]; push_cast; ring]
  ring

end InverseProblemsLean.FIO
