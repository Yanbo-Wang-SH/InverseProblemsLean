import InverseProblemsLean.PDE.PseudoPC

/-!
# Unique continuation: the operator `P` and the weighted Carleman estimate

`P u = div(a∇u) + β·∇u + γu`.  `carleman_v`: the estimate of `carleman` written for
`v = e^{−τΨ} w`; `pop_local`: `P` is local.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `P u = div(a∇u) + β·∇u + γu` -/
noncomputable def Pop (a : E → E →L[ℝ] E) (β : E → E) (γ : E → ℝ) (u : E → ℝ) (x : E) : ℝ :=
  Lop a u x + ⟪β x, gradv u x⟫_ℝ + γ x * u x

lemma gradv_local {u v : E → ℝ} {x : E} (h : u =ᶠ[𝓝 x] v) : gradv u =ᶠ[𝓝 x] gradv v := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  simp [gradv, hy]

lemma pop_local {a : E → E →L[ℝ] E} {β : E → E} {γ : E → ℝ} {u v : E → ℝ} {x : E}
    (h : u =ᶠ[𝓝 x] v) : Pop a β γ u x = Pop a β γ v x := by
  have hg := gradv_local h
  have hF : (fun y => a y (gradv u y)) =ᶠ[𝓝 x] fun y => a y (gradv v y) := by
    filter_upwards [hg] with y hy; rw [hy]
  simp only [Pop, Lop, divg, hF.fderiv_eq, hg.self_of_nhds, h.self_of_nhds]

lemma pop_zero_of_notMem {a : E → E →L[ℝ] E} {β : E → E} {γ : E → ℝ} {v : E → ℝ} {x : E}
    (hx : x ∉ tsupport v) : Pop a β γ v x = 0 := by
  have h0 : v =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  rw [pop_local h0]
  have hg : gradv (fun _ : E => (0 : ℝ)) = fun _ => 0 := by funext y; simp [gradv]
  simp [Pop, Lop, divg, hg]

/-- gradient of `e^{τΨ} v` -/
lemma gradv_expmul {Ψ v : E → ℝ} (hΨ : Differentiable ℝ Ψ) (hv : Differentiable ℝ v) (τ : ℝ) (x : E) :
    gradv (fun y => Real.exp (τ * Ψ y) * v y) x =
      Real.exp (τ * Ψ x) • (gradv v x + (τ * v x) • gradv Ψ x) := by
  apply gradv_eq_of_fderiv
  intro k
  have h := (((hΨ x).hasFDerivAt.const_mul τ).exp).mul (hv x).hasFDerivAt
  rw [show (fun y => Real.exp (τ * Ψ y) * v y) = (fun y => Real.exp (τ * Ψ y)) * v from rfl, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    inner_smul_left, inner_add_left, RCLike.conj_to_real, gradv_inner]
  ring

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

lemma lop_zero_of_notMem {a : E → E →L[ℝ] E} {v : E → ℝ} {x : E}
    (hx : x ∉ tsupport v) : Lop a v x = 0 := by
  have := vanish_of_notMem (a := a) (Ψ := fun _ => (0 : ℝ)) (τ := 0) hx
  have h2 := this.2.2.2.1
  simpa [Sop, this.1] using h2

/-- the Carleman estimate in terms of `v` -/
theorem carleman_v {a : E → E →L[ℝ] E} (hsym : ∀ x u v, ⟪a x u, v⟫_ℝ = ⟪u, a x v⟫_ℝ)
    (ha : ContDiff ℝ 3 a) {Ψ : E → ℝ} (hΨ : ContDiff ℝ 4 Ψ) (q : E)
    (hpc : ∀ (ζ : E) (t : ℝ), (ζ, t) ≠ 0 → ⟪a q ζ, ζ⟫_ℝ - t ^ 2 * qf a Ψ q = 0 →
      ⟪a q (gradv Ψ q), ζ⟫_ℝ = 0 → 0 < Gf a Ψ q ζ + t ^ 2 * Gf a Ψ q (gradv Ψ q)) :
    ∃ r C τ₀ : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ τ : ℝ, τ₀ ≤ τ → ∀ v : E → ℝ, ContDiff ℝ 3 v →
      tsupport v ⊆ ball q r →
      τ * ∫ x, (‖gradv (fun y => Real.exp (τ * Ψ y) * v y) x‖ ^ 2 +
          τ ^ 2 * (Real.exp (τ * Ψ x) * v x) ^ 2) ≤
        C * ∫ x, (Real.exp (τ * Ψ x) * Lop a v x) ^ 2 := by
  obtain ⟨r, C, τ₀, hr, hC, h⟩ := carleman hsym ha hΨ q hpc
  refine ⟨r, C, τ₀, hr, hC, fun τ hτ v hv hsupp => ?_⟩
  have hE : ContDiff ℝ 3 fun y => Real.exp (τ * Ψ y) :=
    Real.contDiff_exp.comp (contDiff_const.mul (hΨ.of_le (by norm_num)))
  have hw : ContDiff ℝ 3 fun y => Real.exp (τ * Ψ y) * v y := hE.mul hv
  have hws : tsupport (fun y => Real.exp (τ * Ψ y) * v y) ⊆ ball q r :=
    (tsupport_mul_subset_right).trans hsupp
  have key := h τ hτ _ hw hws
  have hSB : ∀ x, Sop a Ψ τ (fun y => Real.exp (τ * Ψ y) * v y) x -
      Bop a Ψ τ (fun y => Real.exp (τ * Ψ y) * v y) x = Real.exp (τ * Ψ x) * Lop a v x := by
    intro x
    have hc := conj_eq hsym (ha.of_le (by norm_num)) (hΨ.of_le (by norm_num)) τ
      (hw.of_le (by norm_num)) x
    have hv' : (fun y => Real.exp (-τ * Ψ y) * (Real.exp (τ * Ψ y) * v y)) = v := by
      funext y; rw [← mul_assoc, ← Real.exp_add]; simp
    rw [hv'] at hc
    rw [hc, ← mul_assoc, ← Real.exp_add]; simp
  simp only [hSB] at key
  exact key

end InverseProblemsLean.PDE
