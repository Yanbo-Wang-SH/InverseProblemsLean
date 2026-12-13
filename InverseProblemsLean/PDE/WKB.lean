import InverseProblemsLean.PDE.Laplace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The WKB hierarchy for the Helmholtz equation

For `u = e^{ikΓ} A`,
`Δu + k²n²u = e^{ikΓ} [k²(n² - |∇Γ|²) A + ik (2 ∇Γ·∇A + ΔΓ A) + ΔA]` (`wkb_identity`).
Hence, if `|∇Γ| = n` (eikonal) and the amplitudes satisfy the transport recursion
`2∇Γ·∇A₀ + ΔΓ A₀ = 0`, `2∇Γ·∇A_{j+1} + ΔΓ A_{j+1} = -ΔA_j`, the truncated series
`u_N = e^{ikΓ} Σ_{j ≤ N} A_j (ik)^{-j}` solves Helmholtz up to `e^{ikΓ} (ik)^{-N} ΔA_N`
(`wkb_hierarchy`).
-/

open Filter Topology Laplacian InnerProductSpace Complex

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- the phase factor `s ↦ e^{iks}` and its derivatives -/
lemma phase_deriv (k s : ℝ) :
    HasDerivAt (fun s : ℝ => cexp (I * k * s)) (I * k * cexp (I * k * s)) s := by
  have h : HasDerivAt (fun s : ℝ => I * k * (s : ℂ)) (I * k) s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (I * (k : ℂ))
  simpa [mul_comm] using h.cexp

lemma phase_deriv2 (k s : ℝ) :
    HasDerivAt (fun s : ℝ => I * k * cexp (I * k * s)) (-(k : ℂ) ^ 2 * cexp (I * k * s)) s := by
  have := (phase_deriv k s).const_mul (I * (k : ℂ))
  convert this using 1
  rw [← mul_assoc, show I * (k : ℂ) * (I * k) = I ^ 2 * k ^ 2 by ring, I_sq]; ring

lemma phase_contDiff (k : ℝ) : ContDiff ℝ 2 fun s : ℝ => cexp (I * k * s) :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- the transport operator `T A = 2 ∇Γ·∇A + ΔΓ A` -/
noncomputable def transport (Γ : E → ℝ) (A : E → ℂ) (x : E) : ℂ :=
  2 * ∑ i, (fderiv ℝ Γ x (bas E i) : ℂ) * fderiv ℝ A x (bas E i) + (Δ Γ x : ℂ) * A x

/-- `|∇Γ|²` in the basis -/
noncomputable def gradSq (Γ : E → ℝ) (x : E) : ℝ := ∑ i, fderiv ℝ Γ x (bas E i) ^ 2

/-- **the WKB identity** -/
theorem wkb_identity {Γ : E → ℝ} {A : E → ℂ} {x : E} (k n : ℝ)
    (hΓ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 Γ y) (hA : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 A y) :
    Δ (fun y => cexp (I * k * Γ y) * A y) x + ((k ^ 2 * n ^ 2 : ℝ) : ℂ) * (cexp (I * k * Γ x) * A x) =
      cexp (I * k * Γ x) * (((k ^ 2 * (n ^ 2 - gradSq Γ x) : ℝ) : ℂ) * A x +
        I * k * transport Γ A x + Δ A x) := by
  set Φ : ℝ → ℂ := fun s => cexp (I * k * s)
  have he : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (fun y => Φ (Γ y)) y := by
    filter_upwards [hΓ] with y hy using (phase_contDiff k).contDiffAt.comp y hy
  rw [laplacian_mul he hA]
  rw [laplacian_comp (Φ := Φ) (Φ' := fun s => I * k * cexp (I * k * s))
    (Φ'' := fun s => -(k : ℂ) ^ 2 * cexp (I * k * s)) (phase_contDiff k) (phase_deriv k)
    (phase_deriv2 k) hΓ]
  -- first derivative of the phase factor
  have hΓ0 := hΓ.self_of_nhds
  have hd : ∀ w, fderiv ℝ (fun y => Φ (Γ y)) x w = fderiv ℝ Γ x w • (I * k * cexp (I * k * Γ x)) := by
    intro w
    have := ((phase_deriv k (Γ x)).hasFDerivAt.comp x
      (hΓ0.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [show fderiv ℝ (fun y => Φ (Γ y)) x = _ from this]
    simp
  simp only [hd, transport, gradSq, Complex.real_smul, Φ]
  push_cast
  have hs : ∀ c : ℂ, ∑ i, (fderiv ℝ Γ x (bas E i) : ℂ) * c * fderiv ℝ A x (bas E i) =
      c * ∑ i, (fderiv ℝ Γ x (bas E i) : ℂ) * fderiv ℝ A x (bas E i) := by
    intro c; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs]; ring

lemma transport_add_mul {Γ : E → ℝ} {f g : E → ℂ} {x : E} (a : ℂ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    transport Γ (fun y => f y + a * g y) x = transport Γ f x + a * transport Γ g x := by
  have hd : fderiv ℝ (fun y => f y + a * g y) x = fderiv ℝ f x + a • fderiv ℝ g x := by
    exact (hf.hasFDerivAt.add (hg.hasFDerivAt.const_mul a)).fderiv
  have hs : ∑ i, (fderiv ℝ Γ x (bas E i) : ℂ) * (fderiv ℝ f x (bas E i) + a * fderiv ℝ g x (bas E i))
      = ∑ i, (fderiv ℝ Γ x (bas E i) : ℂ) * fderiv ℝ f x (bas E i) +
        a * ∑ i, (fderiv ℝ Γ x (bas E i) : ℂ) * fderiv ℝ g x (bas E i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [transport, hd, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    smul_eq_mul, hs]
  ring

lemma laplacian_add_mul {f g : E → ℂ} {x : E} (a : ℂ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y => f y + a * g y) x = Δ f x + a * Δ g x := by
  have h1 : (fun y => f y + a * g y) = f + a • g := rfl
  rw [h1, hf.laplacian_add (f₂ := a • g) (hg.const_smul a), laplacian_smul a hg]; rfl

/-- **the WKB hierarchy**: with eikonal and transport recursion, the truncated WKB series
`e^{ikΓ} Σ_{j ≤ N} (ik)^{-j} A_j` has Helmholtz residual `e^{ikΓ} (ik)^{-N} ΔA_N`. -/
theorem wkb_hierarchy {Γ : E → ℝ} {A : ℕ → E → ℂ} {x : E} {k n : ℝ} (hk : k ≠ 0)
    (hΓ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 Γ y) (hA : ∀ j, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (A j) y)
    (heik : gradSq Γ x = n ^ 2) (h0 : transport Γ (A 0) x = 0)
    (hrec : ∀ j, transport Γ (A (j + 1)) x = -Δ (A j) x) (N : ℕ) :
    Δ (fun y => cexp (I * k * Γ y) * ∑ j ∈ Finset.range (N + 1), (I * k)⁻¹ ^ j * A j y) x +
        ((k ^ 2 * n ^ 2 : ℝ) : ℂ) *
          (cexp (I * k * Γ x) * ∑ j ∈ Finset.range (N + 1), (I * k)⁻¹ ^ j * A j x) =
      cexp (I * k * Γ x) * ((I * k)⁻¹ ^ N * Δ (A N) x) := by
  set c : ℂ := (I * k)⁻¹
  have hc : I * k * c = 1 := mul_inv_cancel₀ (mul_ne_zero I_ne_zero (by exact_mod_cast hk))
  set S : ℕ → E → ℂ := fun N y => ∑ j ∈ Finset.range (N + 1), c ^ j * A j y
  have hS : ∀ N, S (N + 1) = fun y => S N y + c ^ (N + 1) * A (N + 1) y := by
    intro N; funext y; simp only [S, Finset.sum_range_succ (n := N + 1)]
  have hS0 : S 0 = fun y => c ^ 0 * A 0 y := by funext y; simp [S]
  have hreg : ∀ N, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (S N) y := by
    intro N; induction N with
    | zero => rw [hS0]; filter_upwards [hA 0] with y hy using contDiffAt_const.mul hy
    | succ N ih =>
      rw [hS]; filter_upwards [ih, hA (N + 1)] with y h1 h2 using h1.add (contDiffAt_const.mul h2)
  have key : ∀ N, I * k * transport Γ (S N) x + Δ (S N) x = c ^ N * Δ (A N) x := by
    intro N; induction N with
    | zero =>
      have h := (hA 0).self_of_nhds
      have e1 : S 0 = fun y => 0 + c ^ 0 * A 0 y := by rw [hS0]; simp
      rw [e1, transport_add_mul _ (differentiableAt_const _) (h.differentiableAt (by norm_num)),
        laplacian_add_mul _ contDiffAt_const h, h0]
      simp [transport]
    | succ N ih =>
      have h1 := (hreg N).self_of_nhds
      have h2 := (hA (N + 1)).self_of_nhds
      rw [hS, transport_add_mul _ (h1.differentiableAt (by norm_num))
        (h2.differentiableAt (by norm_num)), laplacian_add_mul _ h1 h2, hrec]
      linear_combination ih - c ^ N * Δ (A N) x * hc
  have := wkb_identity k n hΓ (hreg N)
  simp only [S] at this
  rw [this, heik, ← key N]
  simp
  rfl

end InverseProblemsLean.PDE
