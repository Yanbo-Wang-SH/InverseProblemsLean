import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A continuous local left inverse of a `C^n` map with invertible derivative is `C^n`
-/

open Set Filter Topology

namespace InverseProblemsLean.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem contDiffAt_local_inverse {f : E → E'} {f' : E ≃L[ℝ] E'} {a : E} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f a) (hf' : HasFDerivAt f (f' : E →L[ℝ] E') a) (hn : n ≠ 0)
    {g : E' → E} (hg : ContinuousAt g (f a)) (hga : g (f a) = a)
    (hfg : ∀ᶠ y in 𝓝 (f a), f (g y) = y) : ContDiffAt ℝ n g (f a) := by
  have hinv := hf.to_localInverse hf' hn
  set φ := hf.toOpenPartialHomeomorph f hf' hn
  have hsrc : a ∈ φ.source := hf.mem_toOpenPartialHomeomorph_source hf' hn
  have hev : ∀ᶠ y in 𝓝 (f a), g y ∈ φ.source := by
    have := hg.preimage_mem_nhds (φ.open_source.mem_nhds (by rw [hga]; exact hsrc))
    exact this
  refine hinv.congr_of_eventuallyEq ?_
  filter_upwards [hev, hfg] with y hy1 hy2
  have h1 : φ.symm (φ (g y)) = g y := φ.left_inv hy1
  have h2 : (φ (g y)) = y := hy2
  rw [h2] at h1
  rw [← h1]
  rfl

end InverseProblemsLean.ODE
