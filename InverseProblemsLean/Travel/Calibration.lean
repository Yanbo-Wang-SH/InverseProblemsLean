import InverseProblemsLean.Travel.FirstVar
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Calibration: a function with `|∇Γ| ≤ n` bounds lengths from below

If `Γ` is differentiable on a set `U` with `‖DΓ‖ ≤ n` there, then every `C¹` curve `c : [0,1] → E`
with `c(s) ∈ U` for `0 < s < 1` (and `Γ ∘ c` continuous on `[0,1]`) has
`Γ(c 1) - Γ(c 0) ≤ L_n(c) = ∫₀¹ n(c)|c'|`, with equality when `DΓ(c)(c') = n(c)|c'|`.
Consequently a curve along which `Γ` grows at the maximal rate (a ray, `∇Γ = p`, `|∇Γ| = n`)
is a length minimizer.  The source point may be an endpoint where `Γ` is not differentiable.
-/

open Set Filter Topology intervalIntegral

namespace InverseProblemsLean.Travel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **the calibration inequality** -/
theorem calib_le {Γ n : E → ℝ} {DΓ : E → E →L[ℝ] ℝ} {U : Set E}
    (hΓ : ∀ x ∈ U, HasFDerivAt Γ (DΓ x) x) (hb : ∀ x ∈ U, ‖DΓ x‖ ≤ n x) (hn : Continuous n)
    {c c' : ℝ → E} (hc : Continuous c) (hc' : Continuous c')
    (hcd : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt c (c' s) s) (hcU : ∀ s ∈ Ioo (0:ℝ) 1, c s ∈ U)
    (hΓc : ContinuousOn (fun s => Γ (c s)) (Icc 0 1)) :
    Γ (c 1) - Γ (c 0) ≤ len n c c' := by
  set ρ : ℝ → ℝ := fun s => n (c s) * ‖c' s‖
  have hρ : Continuous ρ := (hn.comp hc).mul (continuous_norm.comp hc')
  set g : ℝ → ℝ := fun s => (∫ u in (0:ℝ)..s, ρ u) - Γ (c s)
  have hgc : ContinuousOn g (Icc 0 1) :=
    ((intervalIntegral.continuous_primitive (fun _ _ => hρ.intervalIntegrable _ _) 0).continuousOn).sub hΓc
  have hgd : ∀ s ∈ interior (Icc (0:ℝ) 1), HasDerivAt g (ρ s - DΓ (c s) (c' s)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have h1 := (hρ.integral_hasStrictDerivAt 0 s).hasDerivAt
    have h2 := (hΓ (c s) (hcU s hs)).comp_hasDerivAt s (hcd s hs)
    exact h1.sub h2
  have hmono : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hgc
      (fun s hs => (hgd s hs).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hgd s hs).deriv]
    rw [interior_Icc] at hs
    have := (DΓ (c s)).le_opNorm (c' s)
    have h2 : DΓ (c s) (c' s) ≤ ‖DΓ (c s)‖ * ‖c' s‖ := (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]; exact this)
    have h3 := mul_le_mul_of_nonneg_right (hb _ (hcU s hs)) (norm_nonneg (c' s))
    simp only [ρ]; linarith
  have := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [g, intervalIntegral.integral_same, zero_sub] at this
  unfold len
  linarith

/-- **equality along a calibrated curve** -/
theorem calib_eq {Γ n : E → ℝ} {DΓ : E → E →L[ℝ] ℝ} {U : Set E}
    (hΓ : ∀ x ∈ U, HasFDerivAt Γ (DΓ x) x) (hn : Continuous n)
    {c c' : ℝ → E} (hc : Continuous c) (hc' : Continuous c')
    (hcd : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt c (c' s) s) (hcU : ∀ s ∈ Ioo (0:ℝ) 1, c s ∈ U)
    (hΓc : ContinuousOn (fun s => Γ (c s)) (Icc 0 1))
    (heq : ∀ s ∈ Ioo (0:ℝ) 1, DΓ (c s) (c' s) = n (c s) * ‖c' s‖) :
    Γ (c 1) - Γ (c 0) = len n c c' := by
  have hρ : Continuous fun s => n (c s) * ‖c' s‖ := (hn.comp hc).mul (continuous_norm.comp hc')
  unfold len
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΓc
    (fun s hs => ((hΓ (c s) (hcU s hs)).comp_hasDerivAt s (hcd s hs)).congr_deriv (heq s hs))
    (hρ.intervalIntegrable _ _)]

/-- **minimality**: a calibrated curve is shorter than every admissible curve with the same
endpoints. -/
theorem calib_min {Γ n : E → ℝ} {DΓ : E → E →L[ℝ] ℝ} {U : Set E}
    (hΓ : ∀ x ∈ U, HasFDerivAt Γ (DΓ x) x) (hb : ∀ x ∈ U, ‖DΓ x‖ ≤ n x) (hn : Continuous n)
    {c c' : ℝ → E} (hc : Continuous c) (hc' : Continuous c')
    (hcd : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt c (c' s) s) (hcU : ∀ s ∈ Ioo (0:ℝ) 1, c s ∈ U)
    (hΓc : ContinuousOn (fun s => Γ (c s)) (Icc 0 1))
    (heq : ∀ s ∈ Ioo (0:ℝ) 1, DΓ (c s) (c' s) = n (c s) * ‖c' s‖)
    {d d' : ℝ → E} (hd : Continuous d) (hd' : Continuous d')
    (hdd : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt d (d' s) s) (hdU : ∀ s ∈ Ioo (0:ℝ) 1, d s ∈ U)
    (hΓd : ContinuousOn (fun s => Γ (d s)) (Icc 0 1)) (h0 : d 0 = c 0) (h1 : d 1 = c 1) :
    len n c c' ≤ len n d d' := by
  rw [← calib_eq hΓ hn hc hc' hcd hcU hΓc heq, ← h0, ← h1]
  exact calib_le hΓ hb hn hd hd' hdd hdU hΓd

end InverseProblemsLean.Travel
