import InverseProblemsLean.FIO.PhaseInv

/-!
# Two calculus lemmas for the phase

`grad_of_comp`: if `φ ∘ X = ⟨·, η⟩` near `Z`, `DX(Z)` is invertible and `⟨Ξ, DX w⟩ = ⟨η, w⟩`,
then `∇φ(X Z) = Ξ`.  `dt_of_comp`: if `Ψ(τ', X(τ')) = const` and `∂ₓΨ = ⟨Ξ, ·⟩`, then
`∂_τ Ψ = −⟨Ξ, Ẋ⟩`.
-/

open Set Filter Topology Metric
open scoped ContDiff InnerProductSpace

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma surj_of_near_id {D : E →L[ℝ] E} (hD : ‖D - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    Function.Surjective D := by
  have hinj : Function.Injective (D : E →ₗ[ℝ] E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h := ContinuousLinearMap.le_of_opNorm_le _ hD w
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply] at h
    have hw' : D w = 0 := hw
    rw [hw', zero_sub, norm_neg] at h
    have : ‖w‖ = 0 := by linarith [norm_nonneg w]
    exact norm_eq_zero.1 this
  exact LinearMap.injective_iff_surjective.1 hinj

/-- **the gradient from the composition identity** -/
theorem grad_of_comp {Xz : E → E} {Z : E} (hXd : DifferentiableAt ℝ Xz Z)
    (hD : ‖fderiv ℝ Xz Z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) {φx : E → ℝ}
    (hφd : DifferentiableAt ℝ φx (Xz Z)) {η Ξ : E}
    (hcomp : (fun z => φx (Xz z)) =ᶠ[𝓝 Z] fun z => ⟪z, η⟫_ℝ)
    (hinv : ∀ w, ⟪Ξ, fderiv ℝ Xz Z w⟫_ℝ = ⟪η, w⟫_ℝ) :
    HasFDerivAt φx (innerSL ℝ Ξ) (Xz Z) := by
  have h1 : HasFDerivAt (fun z => φx (Xz z)) ((fderiv ℝ φx (Xz Z)).comp (fderiv ℝ Xz Z)) Z :=
    hφd.hasFDerivAt.comp Z hXd.hasFDerivAt
  have h2 : HasFDerivAt (fun z => φx (Xz z)) (innerSL ℝ η) Z := by
    have : HasFDerivAt (fun z : E => ⟪z, η⟫_ℝ) (innerSL ℝ η) Z := by
      have := (innerSL ℝ η).hasFDerivAt (x := Z)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      simp [real_inner_comm]
    exact this.congr_of_eventuallyEq hcomp
  have h12 := h1.unique h2
  have heq : fderiv ℝ φx (Xz Z) = innerSL ℝ Ξ := by
    ext v
    obtain ⟨w, rfl⟩ := surj_of_near_id hD v
    have := congrArg (fun L : E →L[ℝ] ℝ => L w) h12
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at this
    rw [this, innerSL_apply_apply, hinv]
  rw [← heq]; exact hφd.hasFDerivAt

/-- **the time derivative from the composition identity** -/
theorem dt_of_comp {Ψ : ℝ × E → ℝ} {τ : ℝ} {x : E} (hΨd : DifferentiableAt ℝ Ψ (τ, x)) {Ξ : E}
    (hgrad : (fderiv ℝ Ψ (τ, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) = innerSL ℝ Ξ)
    {c : ℝ → E} {v : E} (hc : HasDerivAt c v τ) (hcx : c τ = x) {k : ℝ}
    (hconst : ∀ᶠ s in 𝓝 τ, Ψ (s, c s) = k) :
    HasDerivAt (fun s => Ψ (s, x)) (-⟪Ξ, v⟫_ℝ) τ := by
  have hc2 : HasDerivAt (fun s => ((s, c s) : ℝ × E)) ((1 : ℝ), v) τ :=
    (hasDerivAt_id τ).prodMk hc
  have hΨ' : HasFDerivAt Ψ (fderiv ℝ Ψ (τ, x)) ((τ, c τ) : ℝ × E) := by
    rw [hcx]; exact hΨd.hasFDerivAt
  have h1 := hΨ'.comp_hasDerivAt τ hc2
  have h0 : HasDerivAt (fun s => Ψ (s, c s)) 0 τ :=
    (hasDerivAt_const τ k).congr_of_eventuallyEq hconst
  have hval := h1.unique h0
  -- split `(1, v) = (1, 0) + (0, v)`
  have hsplit : fderiv ℝ Ψ (τ, x) ((1 : ℝ), v) = fderiv ℝ Ψ (τ, x) ((1 : ℝ), (0 : E)) + ⟪Ξ, v⟫_ℝ := by
    have h3 := congrArg (fun L : E →L[ℝ] ℝ => L v) hgrad
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, innerSL_apply_apply] at h3
    rw [← h3, ← map_add]; simp
  have hdx : HasDerivAt (fun s => ((s, x) : ℝ × E)) ((1 : ℝ), (0 : E)) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
  have h4 := hΨd.hasFDerivAt.comp_hasDerivAt τ hdx
  have hfin : fderiv ℝ Ψ (τ, x) ((1 : ℝ), (0 : E)) = -⟪Ξ, v⟫_ℝ := by linarith
  rw [← hfin]; exact h4

end InverseProblemsLean.FIO
