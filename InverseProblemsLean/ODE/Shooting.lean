import InverseProblemsLean.ODE.Param

/-!
# Continuous dependence of trajectories and of shooting solutions on a parameter

A family of vector fields `V t` with `V 0` Lipschitz and `V t → V 0` uniformly; trajectories
`φ t s a` (`s ∈ [0,1]`).  Then `φ t s (a t) → φ 0 s (a 0)` uniformly in `s` whenever
`a t → a 0`, and the solution `v t` of a shooting problem `P (φ t 1 (ι (v t))) = y` tends to
`v 0` as soon as the `v t` stay in a compact set on which the problem for `t = 0` has the
unique solution `v 0`.
-/

open Set Filter Topology Real
open scoped NNReal

namespace InverseProblemsLean.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : ℝ → E → E} {K : ℝ≥0} (hV0 : LipschitzWith K (V 0))
  (hVt : ∀ ε > 0, ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, dist (V t z) (V 0 z) ≤ ε)
  {φ : ℝ → ℝ → E → E}
  (hφc : ∀ t a, ContinuousOn (fun s => φ t s a) (Icc 0 1))
  (hφd : ∀ t a, ∀ s ∈ Ico (0:ℝ) 1,
    HasDerivWithinAt (fun s => φ t s a) (V t (φ t s a)) (Ici s) s)
include hV0 hφc hφd

lemma traj_lip0 (a b : E) : ∀ s ∈ Icc (0:ℝ) 1,
    dist (φ 0 s a) (φ 0 s b) ≤ dist (φ 0 0 a) (φ 0 0 b) * exp (K + 1) := by
  intro s hs
  have := flow_param_close hV0 (W := V 0) (ε := 0) (fun z => by simp) (hφc 0 a) (hφd 0 a)
    (hφc 0 b) (hφd 0 b) s hs
  simpa using this

include hVt in
lemma traj_close {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a b, ∀ s ∈ Icc (0:ℝ) 1,
    dist (φ t s a) (φ 0 s b) ≤ (dist (φ t 0 a) (φ 0 0 b) + ε) * exp (K + 1) := by
  filter_upwards [hVt ε hε] with t ht
  intro a b s hs
  have := flow_param_close hV0 (W := V t) ht (hφc 0 b) (hφd 0 b) (hφc t a) (hφd t a) s hs
  rw [dist_comm, dist_comm (φ 0 0 b)] at this
  simpa using this

include hVt in
/-- trajectories converge uniformly in time when the initial data converge -/
theorem traj_tendsto (hφ0 : ∀ t a, φ t 0 a = a) {a : ℝ → E} (ha : Tendsto a (𝓝 0) (𝓝 (a 0)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, dist (φ t s (a t)) (φ 0 s (a 0)) ≤ ε := by
  set C := exp ((K : ℝ) + 1)
  have hC : 0 < C := exp_pos _
  have hε' : 0 < ε / (2 * C) := by positivity
  filter_upwards [traj_close hV0 hVt hφc hφd hε', Metric.tendsto_nhds.mp ha _ hε'] with t h1 h2
  intro s hs
  have := h1 (a t) (a 0) s hs
  rw [hφ0, hφ0] at this
  calc dist (φ t s (a t)) (φ 0 s (a 0)) ≤ _ := this
    _ ≤ (ε / (2 * C) + ε / (2 * C)) * C := by gcongr
    _ = ε := by field_simp; norm_num

include hVt in
/-- **shooting**: the solutions of the two-point problem depend continuously on the parameter -/
theorem shoot_tendsto (hφ0 : ∀ t a, φ t 0 a = a)
    {Fp : Type*} [TopologicalSpace Fp] {ι : Fp → E} (hι : Continuous ι)
    {G : Type*} [MetricSpace G] {P : E → G} {KP : ℝ≥0} (hP : LipschitzWith KP P) {y : G}
    {v : ℝ → Fp} (hv : ∀ᶠ t in 𝓝 (0:ℝ), P (φ t 1 (ι (v t))) = y)
    {Kc : Set Fp} (hK : IsCompact Kc) (hvK : ∀ᶠ t in 𝓝 (0:ℝ), v t ∈ Kc)
    (huniq : ∀ w ∈ Kc, P (φ 0 1 (ι w)) = y → w = v 0) :
    Tendsto v (𝓝 0) (𝓝 (v 0)) := by
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the time-one map of `V 0` is continuous
  have hcont : Continuous fun w => P (φ 0 1 (ι w)) := by
    have hL : LipschitzWith (⟨exp (K + 1), (exp_pos _).le⟩ : ℝ≥0) (φ 0 1) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      have := traj_lip0 hV0 hφc hφd a b 1 h01
      rw [hφ0, hφ0] at this
      convert this using 1
      rw [mul_comm]; rfl
    exact hP.continuous.comp (hL.continuous.comp hι)
  -- `P (φ 0 1 (ι (v t))) → y`
  have htend : Tendsto (fun t => P (φ 0 1 (ι (v t)))) (𝓝 0) (𝓝 y) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < ε / (2 * (KP + 1) * exp (K + 1)) := by positivity
    filter_upwards [traj_close hV0 hVt hφc hφd hε', hv] with t h1 h2
    have h3 := h1 (ι (v t)) (ι (v t)) 1 h01
    rw [hφ0, hφ0, dist_self, zero_add] at h3
    have h4 := hP.dist_le_mul (φ 0 1 (ι (v t))) (φ t 1 (ι (v t)))
    rw [h2] at h4
    rw [dist_comm] at h3
    have hKP : (KP : ℝ) ≤ KP + 1 := by linarith
    calc dist (P (φ 0 1 (ι (v t)))) y ≤ KP * dist (φ 0 1 (ι (v t))) (φ t 1 (ι (v t))) := h4
      _ ≤ (KP + 1) * (ε / (2 * (KP + 1) * exp (K + 1)) * exp (K + 1)) := by
          gcongr
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  refine hK.tendsto_nhds_of_unique_mapClusterPt hvK fun w hw hcl => huniq w hw ?_
  have h1 := hcl.continuousAt_comp (hcont.continuousAt (x := w))
  exact eq_of_nhds_neBot (ClusterPt.mono h1 htend)

include hVt in
/-- the velocities converge uniformly in time -/
theorem vel_tendsto (hφ0 : ∀ t a, φ t 0 a = a) {a : ℝ → E} (ha : Tendsto a (𝓝 0) (𝓝 (a 0)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      dist (V t (φ t s (a t))) (V 0 (φ 0 s (a 0))) ≤ ε := by
  have hK : (0:ℝ) < K + 1 := by have := K.coe_nonneg; linarith
  have hε2 : 0 < ε / 2 := by positivity
  have hε3 : 0 < ε / (2 * (K + 1)) := by positivity
  filter_upwards [hVt _ hε2, traj_tendsto hV0 hVt hφc hφd hφ0 ha hε3] with t h1 h2
  intro s hs
  have h3 := hV0.dist_le_mul (φ t s (a t)) (φ 0 s (a 0))
  have h4 := h2 s hs
  calc dist (V t (φ t s (a t))) (V 0 (φ 0 s (a 0)))
      ≤ dist (V t (φ t s (a t))) (V 0 (φ t s (a t)))
        + dist (V 0 (φ t s (a t))) (V 0 (φ 0 s (a 0))) := dist_triangle _ _ _
    _ ≤ ε / 2 + K * (ε / (2 * (K + 1))) := by
        gcongr
        · exact h1 _
        · exact h3.trans (by gcongr)
    _ ≤ ε / 2 + (K + 1) * (ε / (2 * (K + 1))) := by gcongr; linarith
    _ = ε := by field_simp; ring

include hVt in
/-- a uniform bound for `|g(trajectory)| · |velocity|` near `t = 0` -/
theorem traj_bound [ProperSpace E] (hφ0 : ∀ t a, φ t 0 a = a) {a : ℝ → E}
    (ha : Tendsto a (𝓝 0) (𝓝 (a 0))) {g : E → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ z, ‖V 0 z‖ ≤ M) :
    ∃ B, ∀ᶠ t in 𝓝 (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      |g (φ t s (a t))| * ‖V t (φ t s (a t))‖ ≤ B := by
  set S := (fun s => φ 0 s (a 0)) '' Icc (0:ℝ) 1
  have hS : IsCompact S := isCompact_Icc.image_of_continuousOn (hφc 0 (a 0))
  have hS1 : IsCompact (Metric.cthickening 1 S) := hS.cthickening
  obtain ⟨C, hC⟩ := hS1.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨C * (M + 1), ?_⟩
  filter_upwards [traj_tendsto hV0 hVt hφc hφd hφ0 ha one_pos, hVt 1 one_pos] with t h1 h2
  intro s hs
  have hmem : φ t s (a t) ∈ Metric.cthickening 1 S :=
    Metric.mem_cthickening_of_dist_le _ (φ 0 s (a 0)) 1 S ⟨s, hs, rfl⟩ (h1 s hs)
  have hg' : |g (φ t s (a t))| ≤ C := by simpa using hC _ hmem
  have hv : ‖V t (φ t s (a t))‖ ≤ M + 1 := by
    have := norm_le_norm_add_norm_sub' (V t (φ t s (a t))) (V 0 (φ t s (a t)))
    rw [← dist_eq_norm] at this
    linarith [hM (φ t s (a t)), h2 (φ t s (a t))]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hg'
  exact mul_le_mul hg' hv (norm_nonneg _) hC0

end InverseProblemsLean.ODE
