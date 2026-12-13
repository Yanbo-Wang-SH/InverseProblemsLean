import InverseProblemsLean.FIO.PhaseFull

/-!
# Smooth primitives with parameters

`prim_contDiffOn`: if `g` is smooth on `u × (−a, a)` then `(h, τ) ↦ ∫₀^τ g(h, s) ds` is smooth there;
`prim_hasDerivAt`: its `τ`-derivative is `g(h, τ)`.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

namespace InverseProblemsLean.FIO

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma prim_eq (g : H → ℝ → F) (h : H) (τ : ℝ) :
    ∫ s in (0 : ℝ)..τ, g h s = τ • ∫ σ in (0 : ℝ)..1, g h (τ * σ) := by
  rcases eq_or_ne τ 0 with hτ | hτ
  · subst hτ; simp
  · rw [intervalIntegral.integral_comp_mul_left (g h) hτ, smul_smul, mul_inv_cancel₀ hτ, one_smul,
      mul_zero, mul_one]

theorem prim_contDiffOn {g : H → ℝ → F} {u : Set H} (hu : IsOpen u) {a : ℝ}
    (hg : ContDiffOn ℝ ∞ (fun w : H × ℝ => g w.1 w.2) (u ×ˢ Ioo (-a) a)) :
    ContDiffOn ℝ ∞ (fun w : H × ℝ => ∫ s in (0 : ℝ)..w.2, g w.1 s) (u ×ˢ Ioo (-a) a) := by
  have heq : (fun w : H × ℝ => ∫ s in (0 : ℝ)..w.2, g w.1 s) =
      fun w => w.2 • ∫ σ in (0 : ℝ)..1, g w.1 (w.2 * σ) := by
    funext w; exact prim_eq g w.1 w.2
  rw [heq]
  refine contDiffOn_snd.smul ?_
  have hO : IsOpen (u ×ˢ Ioo (-a) a) := hu.prod isOpen_Ioo
  refine ContDiffOn.parametric_intervalIntegral (f := fun (w : H × ℝ) (σ : ℝ) => g w.1 (w.2 * σ))
    (n := ⊤) hO ?_
  have hm : ContDiff ℝ ∞ (fun z : (H × ℝ) × ℝ => ((z.1.1, z.1.2 * z.2) : H × ℝ)) := by fun_prop
  refine (hg.comp hm.contDiffOn ?_)
  rintro ⟨⟨h, τ⟩, σ⟩ ⟨⟨hh, hτ⟩, hσ⟩
  rw [uIcc_of_le zero_le_one] at hσ
  refine ⟨hh, ?_, ?_⟩
  · have : |τ * σ| ≤ |τ| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_of_nonneg hσ.1]; exact hσ.2)
    have := abs_lt.1 ((this.trans_lt (abs_lt.2 ⟨hτ.1, hτ.2⟩)))
    exact this.1
  · have : |τ * σ| ≤ |τ| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_of_nonneg hσ.1]; exact hσ.2)
    have := abs_lt.1 ((this.trans_lt (abs_lt.2 ⟨hτ.1, hτ.2⟩)))
    exact this.2

theorem prim_hasDerivAt {g : ℝ → F} {a τ : ℝ} (hg : ContinuousOn g (Ioo (-a) a)) (hτ : τ ∈ Ioo (-a) a) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, g s) (g τ) τ := by
  have h0 : (0 : ℝ) ∈ Ioo (-a) a := ⟨by linarith [hτ.1, hτ.2], by linarith [hτ.1, hτ.2]⟩
  have hint : IntervalIntegrable g volume 0 τ :=
    (hg.mono (Set.ordConnected_Ioo.uIcc_subset h0 hτ)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hg.stronglyMeasurableAtFilter isOpen_Ioo τ hτ) (hg.continuousAt (isOpen_Ioo.mem_nhds hτ))

end InverseProblemsLean.FIO
