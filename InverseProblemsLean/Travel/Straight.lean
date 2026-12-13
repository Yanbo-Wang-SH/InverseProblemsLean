import InverseProblemsLean.ODE.Ck
import InverseProblemsLean.Travel.RayField

/-!
# Rays are straight lines where `n ≡ 1`

If `n = 1` on a neighbourhood of the segment `[y, y + v]` and the cut-off is `1` along it, the ray
from `(y, v)` is `t ↦ (y + t v, v)`; its end point is `y + v` and its travel time
`‖v‖ / n(y) = ‖x - y‖`.
-/

open Set Filter Topology InnerProductSpace Real
open scoped NNReal Gradient

namespace InverseProblemsLean.Travel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem straight_ray {n : F → ℝ} {c : F × F → ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (rayVc n c)) {φ : ℝ → F × F → F × F} (hφ0 : ∀ a, φ 0 a = a)
    (hφc : ∀ a, Continuous fun s => φ s a)
    (hφd : ∀ a, ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt (fun s => φ s a) (rayVc n c (φ s a)) (Ici s) s)
    (y v : F) (hn1 : ∀ t ∈ Icc (0:ℝ) 1, n =ᶠ[𝓝 (y + t • v)] fun _ => 1)
    (hc1 : ∀ t ∈ Icc (0:ℝ) 1, c (y + t • v, v) = 1) :
    (∀ t ∈ Icc (0:ℝ) 1, φ t (y, v) = (y + t • v, v)) ∧ (φ 1 (y, v)).1 = y + v ∧
      ‖v‖ / n y = ‖(y + v) - y‖ := by
  have hfield : ∀ t ∈ Icc (0:ℝ) 1, rayVc n c (y + t • v, v) = (v, 0) := by
    intro t ht
    have hn := (hn1 t ht).self_of_nhds
    have hg : ∇ n (y + t • v) = 0 := by
      have : fderiv ℝ n (y + t • v) = 0 := by
        rw [(hn1 t ht).fderiv_eq]; simp
      simp [gradient, this]
    simp [rayVc, rayV, hc1 t ht, hn, hg]
  have hsol : ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt (fun s : ℝ => ((y + s • v, v) : F × F))
      (rayVc n c (y + s • v, v)) (Ici s) s := by
    intro s hs
    rw [hfield s (Ico_subset_Icc_self hs)]
    have := ((((hasDerivAt_id s).smul_const v).const_add y).prodMk
      (hasDerivAt_const s v)).hasDerivWithinAt (s := Ici s)
    simpa using this
  have hst : ∀ t ∈ Icc (0:ℝ) 1, φ t (y, v) = (y + t • v, v) :=
    ODE.sol_unique hK (hφc (y, v)).continuousOn (hφd (y, v))
      (((continuous_const.add (continuous_id.smul continuous_const)).prodMk
        continuous_const)).continuousOn hsol (by rw [hφ0]; simp)
  refine ⟨hst, by rw [hst 1 ⟨zero_le_one, le_rfl⟩]; simp, ?_⟩
  have hn0 := (hn1 0 ⟨le_rfl, zero_le_one⟩).self_of_nhds
  simp only [zero_smul, add_zero] at hn0
  rw [hn0, div_one, add_sub_cancel_left]

end InverseProblemsLean.Travel
