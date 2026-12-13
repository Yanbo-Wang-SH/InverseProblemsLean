import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Calculus rules for the Laplacian

Mathlib's `Δ` on a finite-dimensional real inner product space, for functions with values in a
normed commutative `ℝ`-algebra `𝔸` (e.g. `ℂ`).  With `b` the standard orthonormal basis:
* `laplacian_eq_sum`: `Δ f x = ∑ᵢ D²f(x)(bᵢ, bᵢ)`;
* `laplacian_mul`: `Δ(fg) = f Δg + 2 ∑ᵢ ∂ᵢf ∂ᵢg + Δf g`;
* `laplacian_comp`: `Δ(Φ ∘ Γ) = Φ''(Γ) ∑ᵢ (∂ᵢΓ)² + Φ'(Γ) ΔΓ` for `Φ : ℝ → 𝔸`, `Γ : E → ℝ`.
-/

open Filter Topology Laplacian InnerProductSpace

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- the standard orthonormal basis -/
noncomputable abbrev bas (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] := stdOrthonormalBasis ℝ E

theorem laplacian_eq_sum (f : E → 𝔸) (x : E) :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (bas E i) (bas E i) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [iteratedFDeriv_two_apply]

/-- second derivative of a product (local hypotheses) -/
theorem fderiv2_mul {f g : E → 𝔸} {x : E} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y)
    (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g y) (u v : E) :
    fderiv ℝ (fderiv ℝ fun y => f y * g y) x u v =
      f x * fderiv ℝ (fderiv ℝ g) x u v + fderiv ℝ f x u * fderiv ℝ g x v +
        fderiv ℝ f x v * fderiv ℝ g x u + fderiv ℝ (fderiv ℝ f) x u v * g x := by
  have hf0 := hf.self_of_nhds
  have hg0 := hg.self_of_nhds
  have dDf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf0.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
  have dDg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg0.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
  have h1 : (fun y => fderiv ℝ (fun y => f y * g y) y v) =ᶠ[𝓝 x]
      fun y => f y * fderiv ℝ g y v + g y * fderiv ℝ f y v := by
    filter_upwards [hf, hg] with y hfy hgy
    rw [show fderiv ℝ (fun y => f y * g y) y = _ from
      ((hfy.differentiableAt (by norm_num)).hasFDerivAt.mul
        (hgy.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    simp [smul_eq_mul]
  have hfd : DifferentiableAt ℝ (fderiv ℝ fun y => f y * g y) x :=
    ((hf0.mul hg0).fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
  have key : fderiv ℝ (fderiv ℝ fun y => f y * g y) x u v =
      fderiv ℝ (fun y => fderiv ℝ (fun y => f y * g y) y v) x u := by
    rw [(hfd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]; simp
  rw [key, h1.fderiv_eq]
  have hA := (hf0.differentiableAt (by norm_num)).hasFDerivAt.mul
    (dDg.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
  have hB := (hg0.differentiableAt (by norm_num)).hasFDerivAt.mul
    (dDf.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
  rw [show fderiv ℝ (fun y => f y * fderiv ℝ g y v + g y * fderiv ℝ f y v) x = _ from
    (hA.add hB).fderiv]
  simp [smul_eq_mul]
  ring

/-- **product rule for the Laplacian** -/
theorem laplacian_mul {f g : E → 𝔸} {x : E} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y)
    (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g y) :
    Δ (fun y => f y * g y) x = f x * Δ g x +
      2 * ∑ i, fderiv ℝ f x (bas E i) * fderiv ℝ g x (bas E i) + Δ f x * g x := by
  simp only [laplacian_eq_sum, fderiv2_mul hf hg]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- second derivative of `Φ ∘ Γ`, with `Φ` only known near `Γ x` -/
theorem fderiv2_comp_loc {Φ Φ' Φ'' : ℝ → 𝔸} {Γ : E → ℝ} {x : E}
    (hΦ : ∀ᶠ s in 𝓝 (Γ x), ContDiffAt ℝ 2 Φ s)
    (h1 : ∀ᶠ s in 𝓝 (Γ x), HasDerivAt Φ (Φ' s) s) (h2 : HasDerivAt Φ' (Φ'' (Γ x)) (Γ x))
    (hΓ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 Γ y) (u v : E) :
    fderiv ℝ (fderiv ℝ fun y => Φ (Γ y)) x u v =
      (fderiv ℝ Γ x u * fderiv ℝ Γ x v) • Φ'' (Γ x) + fderiv ℝ (fderiv ℝ Γ) x u v • Φ' (Γ x) := by
  have hΓ0 := hΓ.self_of_nhds
  have hT := (hΓ0.continuousAt (𝕜 := ℝ)).tendsto
  have dDΓ : DifferentiableAt ℝ (fderiv ℝ Γ) x :=
    (hΓ0.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
  have hd1 : ∀ y, DifferentiableAt ℝ Γ y → HasDerivAt Φ (Φ' (Γ y)) (Γ y) →
      HasFDerivAt (fun y => Φ (Γ y)) ((fderiv ℝ Γ y).smulRight (Φ' (Γ y))) y := by
    intro y hy hΦy
    have := hΦy.hasFDerivAt.comp y hy.hasFDerivAt
    refine this.congr_fderiv ?_
    ext w; simp
  have e1 : (fun y => fderiv ℝ (fun y => Φ (Γ y)) y v) =ᶠ[𝓝 x]
      fun y => fderiv ℝ Γ y v • Φ' (Γ y) := by
    filter_upwards [hΓ, hT.eventually h1] with y hy hy1
    rw [(hd1 y (hy.differentiableAt (by norm_num)) hy1).fderiv]; simp
  have hΦ'd : HasFDerivAt (fun y => Φ' (Γ y)) ((fderiv ℝ Γ x).smulRight (Φ'' (Γ x))) x := by
    have := h2.hasFDerivAt.comp x (hΓ0.differentiableAt (by norm_num)).hasFDerivAt
    refine this.congr_fderiv ?_
    ext w; simp
  have hdiff : DifferentiableAt ℝ (fderiv ℝ fun y => Φ (Γ y)) x :=
    (((hΦ.self_of_nhds.comp x hΓ0).fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num))
  have key : fderiv ℝ (fderiv ℝ fun y => Φ (Γ y)) x u v =
      fderiv ℝ (fun y => fderiv ℝ (fun y => Φ (Γ y)) y v) x u := by
    rw [(hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]; simp
  rw [key, e1.fderiv_eq]
  have hA := (dDΓ.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).smul hΦ'd
  rw [show fderiv ℝ (fun y => fderiv ℝ Γ y v • Φ' (Γ y)) x = _ from hA.fderiv]
  simp [smul_smul, mul_comm]

theorem fderiv2_comp {Φ Φ' Φ'' : ℝ → 𝔸} {Γ : E → ℝ} {x : E} (hΦ : ContDiff ℝ 2 Φ)
    (h1 : ∀ s, HasDerivAt Φ (Φ' s) s) (h2 : ∀ s, HasDerivAt Φ' (Φ'' s) s)
    (hΓ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 Γ y) (u v : E) :
    fderiv ℝ (fderiv ℝ fun y => Φ (Γ y)) x u v =
      (fderiv ℝ Γ x u * fderiv ℝ Γ x v) • Φ'' (Γ x) + fderiv ℝ (fderiv ℝ Γ) x u v • Φ' (Γ x) :=
  fderiv2_comp_loc (Eventually.of_forall fun s => hΦ.contDiffAt) (Eventually.of_forall h1)
    (h2 _) hΓ u v

/-- **chain rule for the Laplacian**, local version -/
theorem laplacian_comp_loc {Φ Φ' Φ'' : ℝ → 𝔸} {Γ : E → ℝ} {x : E}
    (hΦ : ∀ᶠ s in 𝓝 (Γ x), ContDiffAt ℝ 2 Φ s)
    (h1 : ∀ᶠ s in 𝓝 (Γ x), HasDerivAt Φ (Φ' s) s) (h2 : HasDerivAt Φ' (Φ'' (Γ x)) (Γ x))
    (hΓ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 Γ y) :
    Δ (fun y => Φ (Γ y)) x =
      (∑ i, fderiv ℝ Γ x (bas E i) ^ 2) • Φ'' (Γ x) + Δ Γ x • Φ' (Γ x) := by
  simp only [laplacian_eq_sum, fderiv2_comp_loc hΦ h1 h2 hΓ, Finset.sum_add_distrib,
    Finset.sum_smul, sq]

/-- **chain rule for the Laplacian** -/
theorem laplacian_comp {Φ Φ' Φ'' : ℝ → 𝔸} {Γ : E → ℝ} {x : E} (hΦ : ContDiff ℝ 2 Φ)
    (h1 : ∀ s, HasDerivAt Φ (Φ' s) s) (h2 : ∀ s, HasDerivAt Φ' (Φ'' s) s)
    (hΓ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 Γ y) :
    Δ (fun y => Φ (Γ y)) x =
      (∑ i, fderiv ℝ Γ x (bas E i) ^ 2) • Φ'' (Γ x) + Δ Γ x • Φ' (Γ x) := by
  simp only [laplacian_eq_sum, fderiv2_comp hΦ h1 h2 hΓ, Finset.sum_add_distrib, Finset.sum_smul,
    sq]

end InverseProblemsLean.PDE
