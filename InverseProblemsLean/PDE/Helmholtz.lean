import InverseProblemsLean.PDE.WKB
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Radial Laplacian and the Helmholtz fundamental solution

In a finite-dimensional real inner product space of dimension `d`, away from the origin:
* `Δ‖x‖² = 2d`, `|∇‖x‖| = 1`, `Δ‖x‖ = (d-1)/‖x‖`;
* radial functions: `Δ ψ(‖x‖) = ψ''(r) + (d-1)/r ψ'(r)` (`laplacian_radial`);
* in dimension 3, `(4π|x|)⁻¹` is harmonic and solves the transport equation for the phase `|x|`,
  so `e^{ik|x|}/(4π|x|)` solves `Δu + k²u = 0` for `x ≠ 0` (`helmholtz_fundamental`), and the
  WKB amplitudes `A₀ = (4π|x|)⁻¹`, `A_j = 0` (`j ≥ 1`) are exact.
-/

open Filter Topology Laplacian InnerProductSpace Complex Module

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸]

lemma fderiv2_normSq (x u v : E) :
    fderiv ℝ (fderiv ℝ fun y : E => ‖y‖ ^ 2) x u v = 2 * ⟪u, v⟫_ℝ := by
  have h : HasFDerivAt (2 • ⇑(innerSL ℝ (E := E))) (2 • innerSL ℝ (E := E)) x :=
    (2 • innerSL ℝ (E := E)).hasFDerivAt
  rw [fderiv_norm_sq, h.fderiv]
  simp; rfl

lemma sum_inner_sq (x : E) : ∑ i, ⟪x, bas E i⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← (bas E).sum_inner_mul_inner x x]
  exact Finset.sum_congr rfl fun i _ => by rw [sq, real_inner_comm (bas E i) x]

lemma laplacian_normSq (x : E) : Δ (fun y : E => ‖y‖ ^ 2) x = 2 * finrank ℝ E := by
  rw [laplacian_eq_sum]
  simp only [fderiv2_normSq, real_inner_self_eq_norm_sq, (bas E).orthonormal.1 _]
  simp [mul_comm]

lemma eventually_contDiffAt_norm {x : E} (hx : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (fun y : E => ‖y‖) y := by
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy using contDiffAt_norm ℝ hy

lemma fderiv_norm_apply {x : E} (hx : x ≠ 0) (v : E) :
    fderiv ℝ (fun y : E => ‖y‖) x v = ⟪x, v⟫_ℝ / ‖x‖ := by
  have hN : DifferentiableAt ℝ (fun y : E => ‖y‖) x :=
    (contDiffAt_norm (n := 2) ℝ hx).differentiableAt (by norm_num)
  have h := (hasDerivAt_pow 2 ‖x‖).comp_hasFDerivAt x hN.hasFDerivAt
  have hu := congrArg (fun L : E →L[ℝ] ℝ => L v) (h.unique (hasStrictFDerivAt_norm_sq x).hasFDerivAt)
  simp at hu
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  field_simp
  linarith

lemma gradSq_norm {x : E} (hx : x ≠ 0) : gradSq (fun y : E => ‖y‖) x = 1 := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  simp only [gradSq, fderiv_norm_apply hx, div_pow, ← Finset.sum_div, sum_inner_sq]
  field_simp

lemma laplacian_norm {x : E} (hx : x ≠ 0) :
    Δ (fun y : E => ‖y‖) x = (finrank ℝ E - 1) / ‖x‖ := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h := laplacian_comp_loc (𝔸 := ℝ) (Φ := fun t => t ^ 2) (Φ' := fun t => 2 * t)
    (Φ'' := fun _ => 2) (Γ := fun y : E => ‖y‖) (x := x)
    (Eventually.of_forall fun _ => contDiffAt_id.pow 2)
    (Eventually.of_forall fun s => by simpa using hasDerivAt_pow 2 s)
    (by simpa using (hasDerivAt_id ‖x‖).const_mul 2) (eventually_contDiffAt_norm hx)
  rw [laplacian_normSq] at h
  have hg := gradSq_norm hx
  simp only [gradSq] at hg
  rw [hg, smul_eq_mul, smul_eq_mul] at h
  field_simp
  linarith

/-- gradient of a radial function -/
lemma fderiv_radial {ψ : ℝ → 𝔸} {d : 𝔸} {x : E} (hx : x ≠ 0)
    (h1 : HasDerivAt ψ d ‖x‖) (v : E) :
    fderiv ℝ (fun y : E => ψ ‖y‖) x v = (⟪x, v⟫_ℝ / ‖x‖) • d := by
  have hN : DifferentiableAt ℝ (fun y : E => ‖y‖) x :=
    (contDiffAt_norm (n := 2) ℝ hx).differentiableAt (by norm_num)
  rw [show fderiv ℝ (fun y : E => ψ ‖y‖) x = _ from (h1.hasFDerivAt.comp x hN.hasFDerivAt).fderiv]
  simp [fderiv_norm_apply hx]

/-- **Laplacian of a radial function** -/
theorem laplacian_radial {ψ ψ' ψ'' : ℝ → 𝔸} {x : E} (hx : x ≠ 0)
    (hψ : ∀ᶠ t in 𝓝 ‖x‖, ContDiffAt ℝ 2 ψ t) (h1 : ∀ᶠ t in 𝓝 ‖x‖, HasDerivAt ψ (ψ' t) t)
    (h2 : HasDerivAt ψ' (ψ'' ‖x‖) ‖x‖) :
    Δ (fun y : E => ψ ‖y‖) x = ψ'' ‖x‖ + ((finrank ℝ E - 1) / ‖x‖) • ψ' ‖x‖ := by
  rw [laplacian_comp_loc (Γ := fun y : E => ‖y‖) hψ h1 h2 (eventually_contDiffAt_norm hx),
    laplacian_norm hx]
  have hg := gradSq_norm hx
  simp only [gradSq] at hg
  rw [hg, one_smul]

/-! ## dimension three -/

/-- the radial profile `(4π t)⁻¹` and its derivatives -/
noncomputable def fsol (t : ℝ) : ℝ := (4 * Real.pi)⁻¹ * t⁻¹

lemma fsol_d1 {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt fsol ((4 * Real.pi)⁻¹ * -(t ^ 2)⁻¹) t :=
  (hasDerivAt_inv ht).const_mul _

lemma fsol_d2 {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t => (4 * Real.pi)⁻¹ * -(t ^ 2)⁻¹) ((4 * Real.pi)⁻¹ * (2 * t / (t ^ 2) ^ 2)) t := by
  have h := ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)).neg.const_mul (4 * Real.pi)⁻¹
  convert h using 1
  field_simp
  ring

/-- the complexified profile -/
noncomputable def fsolC (t : ℝ) : ℂ := (fsol t : ℂ)

lemma fsolC_cd {t : ℝ} (ht : t ≠ 0) : ContDiffAt ℝ 2 fsolC t :=
  ofRealCLM.contDiff.contDiffAt.comp t (contDiffAt_const.mul (contDiffAt_inv ℝ ht))

lemma fsolC_reg {x : E} (hx : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (fun y : E => fsolC ‖y‖) y := by
  filter_upwards [eventually_contDiffAt_norm hx, isOpen_ne.mem_nhds hx] with y hy hy0
  exact (fsolC_cd (norm_ne_zero_iff.2 hy0)).comp y hy

/-- **amplitude of the 3D fundamental solution**: `A₀ = (4π|x|)⁻¹` solves the transport equation
for the phase `|x|` and is harmonic, so the WKB series `A₀, 0, 0, …` is exact. -/
theorem fsol_amplitude (hd : finrank ℝ E = 3) {x : E} (hx : x ≠ 0) :
    transport (fun y : E => ‖y‖) (fun y => fsolC ‖y‖) x = 0 ∧
      Δ (fun y : E => fsolC ‖y‖) x = 0 := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hr' : ∀ᶠ t in 𝓝 ‖x‖, t ≠ 0 := isOpen_ne.mem_nhds hr
  set ψ' : ℝ → ℂ := fun t => (((4 * Real.pi)⁻¹ * -(t ^ 2)⁻¹ : ℝ) : ℂ)
  set ψ'' : ℝ → ℂ := fun t => (((4 * Real.pi)⁻¹ * (2 * t / (t ^ 2) ^ 2) : ℝ) : ℂ)
  have h1 : ∀ᶠ t in 𝓝 ‖x‖, HasDerivAt fsolC (ψ' t) t := by
    filter_upwards [hr'] with t ht using (fsol_d1 ht).ofReal_comp
  have h2 : HasDerivAt ψ' (ψ'' ‖x‖) ‖x‖ := (fsol_d2 hr).ofReal_comp
  have hψ : ∀ᶠ t in 𝓝 ‖x‖, ContDiffAt ℝ 2 fsolC t := by
    filter_upwards [hr'] with t ht using fsolC_cd ht
  have hg1 : ∑ i, (⟪x, bas E i⟫_ℝ / ‖x‖) ^ 2 = 1 := by
    have := gradSq_norm hx; simpa only [gradSq, fderiv_norm_apply hx] using this
  have hT : transport (fun y : E => ‖y‖) (fun y => fsolC ‖y‖) x = 0 := by
    have hs : ∑ i, ((fderiv ℝ (fun y : E => ‖y‖) x (bas E i) : ℝ) : ℂ) *
        fderiv ℝ (fun y : E => fsolC ‖y‖) x (bas E i) = ψ' ‖x‖ := by
      simp only [fderiv_radial hx h1.self_of_nhds, fderiv_norm_apply hx, Complex.real_smul]
      calc _ = ((∑ i, (⟪x, bas E i⟫_ℝ / ‖x‖) ^ 2 : ℝ) : ℂ) * ψ' ‖x‖ := by
              push_cast; rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ψ' ‖x‖ := by rw [hg1]; simp
    rw [transport, hs]
    simp only [laplacian_norm hx, hd, ψ', fsolC, fsol]
    push_cast; field_simp; ring
  have hΔ : Δ (fun y : E => fsolC ‖y‖) x = 0 := by
    rw [laplacian_radial hx hψ h1 h2, hd]
    simp only [ψ', ψ'', Complex.real_smul]
    push_cast; field_simp; ring
  exact ⟨hT, hΔ⟩

/-- **3D Helmholtz fundamental solution**: `e^{ik|x|}/(4π|x|)` solves `Δu + k²u = 0` off `0`. -/
theorem helmholtz_fundamental (hd : finrank ℝ E = 3) {x : E} (hx : x ≠ 0) (k : ℝ) :
    Δ (fun y : E => cexp (I * k * ‖y‖) * fsolC ‖y‖) x +
        ((k ^ 2 : ℝ) : ℂ) * (cexp (I * k * ‖x‖) * fsolC ‖x‖) = 0 := by
  obtain ⟨hT, hΔ⟩ := fsol_amplitude hd hx
  have e := wkb_identity (Γ := fun y : E => ‖y‖) k 1 (eventually_contDiffAt_norm hx) (fsolC_reg hx)
  rw [gradSq_norm hx, hT, hΔ] at e
  simpa using e

end InverseProblemsLean.PDE
