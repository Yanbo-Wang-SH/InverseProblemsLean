import InverseProblemsLean.FIO.Prim

/-!
# Linear ODE `β' = γ β + f` with parameters, solved explicitly

`β(h, τ) = e^{Γ(h,τ)} (b₀(h) + ∫₀^τ e^{−Γ(h,s)} f(h,s) ds)`, `Γ = ∫₀^τ γ`: smooth, `β(h,0) = b₀(h)`,
`∂_τ β = γ β + f` (`lag_contDiffOn`, `lag_zero`, `lag_hasDerivAt`).
-/

open Set Filter Topology Metric MeasureTheory Complex
open scoped ContDiff

namespace InverseProblemsLean.FIO

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `Γ(h, τ) = ∫₀^τ γ(h, s) ds` -/
noncomputable def lagG (γ : H → ℝ → ℂ) (h : H) (τ : ℝ) : ℂ := ∫ s in (0 : ℝ)..τ, γ h s

/-- the solution -/
noncomputable def lagB (γ f : H → ℝ → ℂ) (b0 : H → ℂ) (h : H) (τ : ℝ) : ℂ :=
  cexp (lagG γ h τ) * (b0 h + ∫ s in (0 : ℝ)..τ, cexp (-lagG γ h s) * f h s)

lemma cexp_contDiff : ContDiff ℝ ∞ cexp := by
  have h : ContDiff ℂ ∞ cexp := Complex.contDiff_exp
  exact h.restrict_scalars ℝ

variable {u : Set H} {a : ℝ} {γ f : H → ℝ → ℂ} {b0 : H → ℂ}

lemma lagG_contDiffOn (hu : IsOpen u) (hγ : ContDiffOn ℝ ∞ (fun w : H × ℝ => γ w.1 w.2) (u ×ˢ Ioo (-a) a)) :
    ContDiffOn ℝ ∞ (fun w : H × ℝ => lagG γ w.1 w.2) (u ×ˢ Ioo (-a) a) :=
  prim_contDiffOn hu hγ

theorem lag_contDiffOn (hu : IsOpen u)
    (hγ : ContDiffOn ℝ ∞ (fun w : H × ℝ => γ w.1 w.2) (u ×ˢ Ioo (-a) a))
    (hf : ContDiffOn ℝ ∞ (fun w : H × ℝ => f w.1 w.2) (u ×ˢ Ioo (-a) a))
    (hb : ContDiffOn ℝ ∞ b0 u) :
    ContDiffOn ℝ ∞ (fun w : H × ℝ => lagB γ f b0 w.1 w.2) (u ×ˢ Ioo (-a) a) := by
  have hG := lagG_contDiffOn hu hγ
  have hE : ContDiffOn ℝ ∞ (fun w : H × ℝ => cexp (-lagG γ w.1 w.2) * f w.1 w.2) (u ×ˢ Ioo (-a) a) :=
    (cexp_contDiff.comp_contDiffOn hG.neg).mul hf
  have hI := prim_contDiffOn (g := fun h s => cexp (-lagG γ h s) * f h s) hu hE
  exact (cexp_contDiff.comp_contDiffOn hG).mul ((hb.comp contDiffOn_fst (fun w (hw : w ∈ u ×ˢ Ioo (-a) a) => hw.1)).add hI)

lemma lag_zero (h : H) : lagB γ f b0 h 0 = b0 h := by simp [lagB, lagG]

theorem lag_hasDerivAt (hu : IsOpen u)
    (hγ : ContDiffOn ℝ ∞ (fun w : H × ℝ => γ w.1 w.2) (u ×ˢ Ioo (-a) a))
    (hf : ContDiffOn ℝ ∞ (fun w : H × ℝ => f w.1 w.2) (u ×ˢ Ioo (-a) a)) {h : H} (hh : h ∈ u)
    {τ : ℝ} (hτ : τ ∈ Ioo (-a) a) :
    HasDerivAt (fun t => lagB γ f b0 h t) (γ h τ * lagB γ f b0 h τ + f h τ) τ := by
  have hsl : ∀ {g : H → ℝ → ℂ}, ContDiffOn ℝ ∞ (fun w : H × ℝ => g w.1 w.2) (u ×ˢ Ioo (-a) a) →
      ContinuousOn (g h) (Ioo (-a) a) := fun {g} hg =>
    hg.continuousOn.comp (f := fun t : ℝ => (h, t))
      (Continuous.continuousOn (by fun_prop)) (fun t ht => ⟨hh, ht⟩)
  have hG : HasDerivAt (fun t => lagG γ h t) (γ h τ) τ := prim_hasDerivAt (hsl hγ) hτ
  have hGc : ContinuousOn (fun t => lagG γ h t) (Ioo (-a) a) := hsl (lagG_contDiffOn hu hγ)
  have hI : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, cexp (-lagG γ h s) * f h s)
      (cexp (-lagG γ h τ) * f h τ) τ :=
    prim_hasDerivAt ((Complex.continuous_exp.comp_continuousOn hGc.neg).mul (hsl hf)) hτ
  have hE := (hG.cexp)
  have h2 := hE.mul ((hasDerivAt_const τ (b0 h)).add hI)
  refine h2.congr_deriv ?_
  simp only [lagB, zero_add]
  rw [show cexp (lagG γ h τ) * (cexp (-lagG γ h τ) * f h τ) = f h τ by
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]]
  simp only [Pi.add_apply]
  ring

end InverseProblemsLean.FIO
