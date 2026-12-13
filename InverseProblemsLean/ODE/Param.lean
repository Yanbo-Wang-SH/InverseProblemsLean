import Mathlib.Analysis.ODE.Gronwall

/-!
# Continuous dependence of trajectories on the vector field (Grönwall)

If `V` is `K`-Lipschitz and `‖W - V‖ ≤ ε`, a trajectory of `V` and a trajectory of `W`
stay within `(‖f 0 - g 0‖ + ε) e^{(K+1)T}` on `[0, T]`.
-/

open Set Real
open scoped NNReal

namespace InverseProblemsLean.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem flow_param_close {V W : E → E} {K : ℝ≥0} (hV : LipschitzWith K V) {ε : ℝ}
    (hVW : ∀ z, dist (W z) (V z) ≤ ε) {T : ℝ} {f g : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T))
    (hf' : ∀ s ∈ Ico 0 T, HasDerivWithinAt f (V (f s)) (Ici s) s)
    (hg : ContinuousOn g (Icc 0 T))
    (hg' : ∀ s ∈ Ico 0 T, HasDerivWithinAt g (W (g s)) (Ici s) s) :
    ∀ s ∈ Icc 0 T, dist (f s) (g s) ≤ (dist (f 0) (g 0) + ε) * exp ((K + 1) * T) := by
  have hε : 0 ≤ ε := dist_nonneg.trans (hVW 0)
  have hV1 : LipschitzWith (K + 1) V := hV.weaken (le_add_of_nonneg_right zero_le_one)
  have h := dist_le_of_approx_trajectories_ODE (v := fun _ => V) (K := K + 1) (εf := 0)
    (εg := ε) (δ := dist (f 0) (g 0)) (fun _ => hV1) hf hf' (fun t _ => by simp) hg hg'
    (fun t _ => hVW _) le_rfl
  intro s hs
  have h1 := h s hs
  have hK : ((K + 1 : ℝ≥0) : ℝ) ≠ 0 := by positivity
  rw [gronwallBound_of_K_ne_0 hK] at h1
  simp only [sub_zero, zero_add] at h1
  push_cast at h1
  have hK1 : (1 : ℝ) ≤ K + 1 := by have := K.coe_nonneg; linarith
  have he : exp ((K + 1) * s) ≤ exp ((K + 1) * T) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity))
  have he1 : 1 ≤ exp ((K + 1) * s) := one_le_exp (mul_nonneg (by positivity) hs.1)
  have hq : ε / (K + 1) ≤ ε := div_le_self hε hK1
  have hd := dist_nonneg (x := f 0) (y := g 0)
  have ha : dist (f 0) (g 0) * exp ((K + 1) * s) ≤ dist (f 0) (g 0) * exp ((K + 1) * T) :=
    mul_le_mul_of_nonneg_left he hd
  have hb : ε / (K + 1) * (exp ((K + 1) * s) - 1) ≤ ε * exp ((K + 1) * T) :=
    mul_le_mul hq (by linarith) (by linarith) hε
  nlinarith

end InverseProblemsLean.ODE
