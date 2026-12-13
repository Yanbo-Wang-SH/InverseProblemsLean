import InverseProblemsLean.ODE.Shooting

/-!
# Lipschitz dependence of trajectories and shooting solutions on a parameter

If `‖V t - V 0‖ ≤ C₁|t|`, trajectories, velocities and (given a Lipschitz left inverse of the
time-one map) shooting solutions move by `O(|t|)`.
-/

open Set Filter Topology Real
open scoped NNReal

namespace InverseProblemsLean.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : ℝ → E → E} {K : ℝ≥0} (hV0 : LipschitzWith K (V 0)) {C₁ : ℝ}
  (hVl : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, dist (V t z) (V 0 z) ≤ C₁ * |t|)
  {φ : ℝ → ℝ → E → E}
  (hφc : ∀ t a, ContinuousOn (fun s => φ t s a) (Icc 0 1))
  (hφd : ∀ t a, ∀ s ∈ Ico (0:ℝ) 1,
    HasDerivWithinAt (fun s => φ t s a) (V t (φ t s a)) (Ici s) s)
include hV0 hVl hφc hφd

lemma hVt_of_lin : ∀ ε > 0, ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, dist (V t z) (V 0 z) ≤ ε := by
  intro ε hε
  have hC : 0 < |C₁| + 1 := by positivity
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), |t| < ε / (|C₁| + 1) := by
    have := Metric.ball_mem_nhds (0:ℝ) (div_pos hε hC)
    filter_upwards [this] with t ht
    simpa [Real.dist_eq] using ht
  filter_upwards [hVl, hb] with t h1 h2 z
  refine (h1 z).trans ?_
  calc C₁ * |t| ≤ (|C₁| + 1) * |t| := by
        gcongr; linarith [le_abs_self C₁]
    _ ≤ (|C₁| + 1) * (ε / (|C₁| + 1)) := by gcongr
    _ = ε := by field_simp

/-- trajectories move by `O(|t|)` -/
theorem traj_lip_t (hφ0 : ∀ t a, φ t 0 a = a) {a : ℝ → E} {La : ℝ}
    (ha : ∀ᶠ t in 𝓝 (0:ℝ), dist (a t) (a 0) ≤ La * |t|) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      dist (φ t s (a t)) (φ 0 s (a 0)) ≤ (La + C₁) * exp (K + 1) * |t| := by
  filter_upwards [hVl, ha] with t h1 h2 s hs
  have := flow_param_close hV0 (W := V t) h1 (hφc 0 (a 0)) (hφd 0 (a 0)) (hφc t (a t))
    (hφd t (a t)) s hs
  rw [hφ0, hφ0, dist_comm (a 0)] at this
  rw [dist_comm]
  calc _ ≤ _ := this
    _ ≤ (La * |t| + C₁ * |t|) * exp (K + 1) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    _ = _ := by ring

/-- velocities move by `O(|t|)` -/
theorem vel_lip_t (hφ0 : ∀ t a, φ t 0 a = a) {a : ℝ → E} {La : ℝ}
    (ha : ∀ᶠ t in 𝓝 (0:ℝ), dist (a t) (a 0) ≤ La * |t|) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, dist (V t (φ t s (a t))) (V 0 (φ 0 s (a 0))) ≤
      (C₁ + K * ((La + C₁) * exp (K + 1))) * |t| := by
  filter_upwards [hVl, traj_lip_t hV0 hVl hφc hφd hφ0 ha] with t h1 h2 s hs
  calc dist (V t (φ t s (a t))) (V 0 (φ 0 s (a 0)))
      ≤ dist (V t (φ t s (a t))) (V 0 (φ t s (a t)))
        + dist (V 0 (φ t s (a t))) (V 0 (φ 0 s (a 0))) := dist_triangle _ _ _
    _ ≤ C₁ * |t| + K * ((La + C₁) * exp (K + 1) * |t|) := by
        gcongr
        · exact h1 _
        · exact (hV0.dist_le_mul _ _).trans (by gcongr; exact h2 s hs)
    _ = _ := by ring

/-- **shooting solutions move by `O(|t|)`** given a Lipschitz left inverse of the time-one
map near the target -/
theorem shoot_lip (hφ0 : ∀ t a, φ t 0 a = a)
    {Fp : Type*} [MetricSpace Fp] {ι : Fp → E} {Lι : ℝ≥0} (hι : LipschitzWith Lι ι)
    {G' : Type*} [MetricSpace G'] {P : E → G'} {KP : ℝ≥0} (hP : LipschitzWith KP P) {y : G'}
    {v : ℝ → Fp} (hv : ∀ᶠ t in 𝓝 (0:ℝ), P (φ t 1 (ι (v t))) = y)
    {Kc : Set Fp} (hK : IsCompact Kc) (hvK : ∀ᶠ t in 𝓝 (0:ℝ), v t ∈ Kc)
    (huniq : ∀ w ∈ Kc, P (φ 0 1 (ι w)) = y → w = v 0)
    {G : G' → Fp} {ρ LG : ℝ} (hρ : 0 < ρ) (hLG : 0 ≤ LG)
    (hG : ∀ x ∈ Metric.ball y ρ, ∀ x' ∈ Metric.ball y ρ, dist (G x) (G x') ≤ LG * dist x x')
    (hGE : ∀ w ∈ Kc, P (φ 0 1 (ι w)) ∈ Metric.ball y ρ → G (P (φ 0 1 (ι w))) = w) :
    ∀ᶠ t in 𝓝 (0:ℝ), dist (v t) (v 0) ≤ LG * (KP * (C₁ * exp (K + 1))) * |t| := by
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hVt := hVt_of_lin hV0 hVl hφc hφd
  have hvt := shoot_tendsto hV0 hVt hφc hφd hφ0 hι.continuous hP hv hK hvK huniq
  have hv0 : P (φ 0 1 (ι (v 0))) = y := hv.self_of_nhds
  have hv0K : v 0 ∈ Kc := hvK.self_of_nhds
  -- continuity of the time-one map
  have hcont : Continuous fun w => P (φ 0 1 (ι w)) := by
    have hL : LipschitzWith (⟨exp (K + 1), (exp_pos _).le⟩ : ℝ≥0) (φ 0 1) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      have := traj_lip0 hV0 hφc hφd a b 1 h01
      rw [hφ0, hφ0] at this
      convert this using 1
      rw [mul_comm]; rfl
    exact hP.continuous.comp (hL.continuous.comp hι.continuous)
  have hball : ∀ᶠ t in 𝓝 (0:ℝ), P (φ 0 1 (ι (v t))) ∈ Metric.ball y ρ := by
    have := (hcont.tendsto (v 0)).comp hvt
    rw [Function.comp_def, hv0] at this
    exact this (Metric.ball_mem_nhds y hρ)
  have hyb : y ∈ Metric.ball y ρ := Metric.mem_ball_self hρ
  filter_upwards [hVl, hv, hvK, hball] with t h1 h2 h3 h4
  have hGt := hGE (v t) h3 h4
  have hG0 := hGE (v 0) hv0K (by rw [hv0]; exact hyb)
  rw [hv0] at hG0
  -- the time-one maps of `V t` and `V 0` from the same point
  have hfl := flow_param_close hV0 (W := V t) h1 (hφc 0 (ι (v t))) (hφd 0 (ι (v t)))
    (hφc t (ι (v t))) (hφd t (ι (v t))) 1 h01
  rw [hφ0, hφ0, dist_self, zero_add, mul_one] at hfl
  have hPd := hP.dist_le_mul (φ 0 1 (ι (v t))) (φ t 1 (ι (v t)))
  rw [h2] at hPd
  calc dist (v t) (v 0) = dist (G (P (φ 0 1 (ι (v t))))) (G y) := by rw [hGt, hG0]
    _ ≤ LG * dist (P (φ 0 1 (ι (v t)))) y := hG _ h4 _ hyb
    _ ≤ LG * (KP * (C₁ * |t| * exp (K + 1))) := by
        gcongr
        exact hPd.trans (mul_le_mul_of_nonneg_left hfl KP.coe_nonneg)
    _ = _ := by ring

end InverseProblemsLean.ODE
