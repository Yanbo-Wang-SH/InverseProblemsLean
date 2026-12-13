import InverseProblemsLean.FIO.WKBc

/-!
# The `τ`-part of the WKB identity

`(e^{ikφ}B)'' = e^{ikφ}((ikφ'' − k²φ'²)B + 2ikφ'B' + B'')` for functions of one real variable
(`dd_wkb`).
-/

open Set Filter Topology Metric Complex
open scoped ContDiff

namespace InverseProblemsLean.FIO

lemma hasDerivAt_wkb1 {φ : ℝ → ℝ} {B : ℝ → ℂ} {τ φ' : ℝ} {B' : ℂ} (hφ : HasDerivAt φ φ' τ)
    (hB : HasDerivAt B B' τ) (k : ℝ) :
    HasDerivAt (fun s => cexp (I * k * φ s) * B s)
      (cexp (I * k * φ τ) * (I * k * φ' * B τ + B')) τ := by
  have h1 : HasDerivAt (fun s => ((φ s : ℝ) : ℂ)) (φ' : ℂ) τ := hφ.ofReal_comp
  have h2 := ((h1.const_mul (I * k)).cexp).mul hB
  convert h2 using 1
  ring

/-- **the second `τ`-derivative of `e^{ikφ}B`** -/
theorem dd_wkb {φ : ℝ → ℝ} {B : ℝ → ℂ} {τ : ℝ} (hφ : ContDiffAt ℝ 2 φ τ) (hB : ContDiffAt ℝ 2 B τ)
    (k : ℝ) :
    deriv (fun s => deriv (fun s' => cexp (I * k * φ s') * B s') s) τ =
      cexp (I * k * φ τ) * ((I * k * deriv (deriv φ) τ - (k : ℂ) ^ 2 * (deriv φ τ) ^ 2) * B τ +
        2 * I * k * deriv φ τ * deriv B τ + deriv (deriv B) τ) := by
  have hφe : ∀ᶠ s in 𝓝 τ, ContDiffAt ℝ 2 φ s := hφ.eventually (by simp)
  have hBe : ∀ᶠ s in 𝓝 τ, ContDiffAt ℝ 2 B s := hB.eventually (by simp)
  have hev : (fun s => deriv (fun s' => cexp (I * k * φ s') * B s') s) =ᶠ[𝓝 τ]
      fun s => cexp (I * k * φ s) * (I * k * deriv φ s * B s + deriv B s) := by
    filter_upwards [hφe, hBe] with s h1 h2
    exact (hasDerivAt_wkb1 ((h1.differentiableAt (by norm_num)).hasDerivAt)
      ((h2.differentiableAt (by norm_num)).hasDerivAt) k).deriv
  rw [hev.deriv_eq]
  have hφd : HasDerivAt φ (deriv φ τ) τ := (hφ.differentiableAt (by norm_num)).hasDerivAt
  have hBd : HasDerivAt B (deriv B τ) τ := (hB.differentiableAt (by norm_num)).hasDerivAt
  have hφ2 : HasDerivAt (deriv φ) (deriv (deriv φ) τ) τ := by
    have : ContDiffAt ℝ 1 (deriv φ) τ := by
      have h := hφ.fderiv_right (m := 1) (by norm_num)
      have e : deriv φ = fun s => fderiv ℝ φ s 1 := rfl
      rw [e]; exact h.clm_apply contDiffAt_const
    exact (this.differentiableAt (by norm_num)).hasDerivAt
  have hB2 : HasDerivAt (deriv B) (deriv (deriv B) τ) τ := by
    have : ContDiffAt ℝ 1 (deriv B) τ := by
      have h := hB.fderiv_right (m := 1) (by norm_num)
      have e : deriv B = fun s => fderiv ℝ B s 1 := rfl
      rw [e]; exact h.clm_apply contDiffAt_const
    exact (this.differentiableAt (by norm_num)).hasDerivAt
  have hH : HasDerivAt (fun s => I * k * deriv φ s * B s + deriv B s)
      (I * k * deriv (deriv φ) τ * B τ + I * k * deriv φ τ * deriv B τ + deriv (deriv B) τ) τ := by
    have h1 : HasDerivAt (fun s => ((deriv φ s : ℝ) : ℂ)) ((deriv (deriv φ) τ : ℝ) : ℂ) τ := hφ2.ofReal_comp
    have := ((h1.const_mul (I * k)).mul hBd).add hB2
    convert this using 1
  have h := (hasDerivAt_wkb1 hφd hBd k).congr_deriv rfl
  have h2 := ((((hφd.ofReal_comp).const_mul (I * k)).cexp).mul hH)
  rw [HasDerivAt.deriv (f := fun s => cexp (I * k * φ s) * (I * k * deriv φ s * B s + deriv B s)) h2]
  ring_nf
  rw [I_sq]
  ring

end InverseProblemsLean.FIO
