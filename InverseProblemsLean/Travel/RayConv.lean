import InverseProblemsLean.Travel.Eikonal
import InverseProblemsLean.ODE.Shooting
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Rays depend continuously on the medium

Media `n_t = n + t h`.  The cut-off ray fields converge uniformly as `t → 0`; with the Grönwall
estimate this gives uniform convergence of the rays and of their velocities, and the
two-point (shooting) problem from `x₀` to `x₁` has solutions `v_t → v_0` as soon as they stay
in a compact set on which the problem for `n` has the unique solution `v_0`.  These are the
hypotheses `hconv`, `hB` of `first_variation`.
-/

open Set Filter Topology InnerProductSpace Real
open scoped NNReal Gradient

namespace InverseProblemsLean.Travel

/-- uniform closeness from joint continuity on a compact set outside of which nothing moves -/
lemma unif_close {X Y : Type*} [MetricSpace X] [MetricSpace Y] {Φ : ℝ → X → Y} {Kt : Set X}
    (hK : IsCompact Kt) {r : ℝ} (hr : 0 < r)
    (hΦ : ContinuousOn (fun q : ℝ × X => Φ q.1 q.2) (Icc (-r) r ×ˢ Kt))
    (hout : ∀ t, ∀ z ∉ Kt, Φ t z = Φ 0 z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, dist (Φ t z) (Φ 0 z) ≤ ε := by
  have huc := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hΦ
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  have hm : 0 < min δ r := lt_min hδ hr
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hm) hm] with t ht z
  by_cases hz : z ∈ Kt
  · have h0r : (0:ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
    have htr : t ∈ Icc (-r) r :=
      ⟨by linarith [ht.1, min_le_right δ r], by linarith [ht.2, min_le_right δ r]⟩
    have hd : dist ((t, z) : ℝ × X) (0, z) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
      simp only [max_eq_left (abs_nonneg t)]
      exact abs_lt.mpr ⟨by linarith [ht.1, min_le_left δ r], by linarith [ht.2, min_le_left δ r]⟩
    exact (hδ' (t, z) ⟨htr, hz⟩ (0, z) ⟨h0r, hz⟩ hd).le
  · rw [hout t z hz, dist_self]; exact hε.le

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

lemma grad_add {n h : F → ℝ} (hn : Differentiable ℝ n) (hh : Differentiable ℝ h) (t : ℝ)
    (x : F) : ∇ (fun y => n y + t * h y) x = ∇ n x + t • ∇ h x := by
  have h1 : HasFDerivAt (fun y => n y + t * h y) (fderiv ℝ n x + t • fderiv ℝ h x) x :=
    (hn x).hasFDerivAt.add ((hh x).hasFDerivAt.const_mul t)
  simp only [gradient, h1.fderiv, map_add, map_smulₛₗ, RCLike.conj_to_real]

lemma continuous_grad {h : F → ℝ} (hh : ContDiff ℝ 1 h) : Continuous (∇ h) := by
  have : ∇ h = (toDual ℝ F).symm ∘ fderiv ℝ h := by funext x; rfl
  rw [this]
  exact (toDual ℝ F).symm.continuous.comp (hh.continuous_fderiv (by norm_num))

/-- the cut-off ray fields of `n + t h` converge uniformly to that of `n` -/
theorem rayVc_close {n h : F → ℝ} (hn : ContDiff ℝ 1 n) (hpos : ∀ x, 0 < n x)
    (hh : ContDiff ℝ 1 h) {c : F × F → ℝ} (hc : Continuous c) (hcs : HasCompactSupport c)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, dist (rayVc (fun x => n x + t * h x) c z) (rayVc n c z) ≤ ε := by
  set Kt := tsupport c
  have hK : IsCompact Kt := hcs
  set K1 := Prod.fst '' Kt
  have hK1 : IsCompact K1 := hK.image continuous_fst
  obtain ⟨m, hm0, hm⟩ := hK1.exists_forall_le' hn.continuous.continuousOn fun x _ => hpos x
  obtain ⟨Mh, hMh⟩ := hK1.exists_bound_of_continuousOn hh.continuous.continuousOn
  set r := m / (2 * (|Mh| + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hNpos : ∀ q ∈ Icc (-r) r ×ˢ Kt, 0 < n q.2.1 + q.1 * h q.2.1 := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    have hx : z.1 ∈ K1 := ⟨z, hz, rfl⟩
    have h1 := hm _ hx
    have h2 : |h z.1| ≤ |Mh| := (by simpa using hMh _ hx : |h z.1| ≤ Mh).trans (le_abs_self _)
    have h3 : |t| ≤ r := abs_le.mpr ht
    have h4 : |t * h z.1| ≤ r * |Mh| := by
      rw [abs_mul]; exact mul_le_mul h3 h2 (abs_nonneg _) hr0.le
    have h5 : r * |Mh| < m := by
      rw [hr]
      have : m / (2 * (|Mh| + 1)) * |Mh| ≤ m / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [abs_nonneg Mh]
      linarith
    have := neg_abs_le (t * h z.1)
    simp only at h1 ⊢
    linarith
  have hgn := continuous_grad hn
  have hgh := continuous_grad hh
  have hdn : Differentiable ℝ n := hn.differentiable (by norm_num)
  have hdh : Differentiable ℝ h := hh.differentiable (by norm_num)
  suffices hs : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, dist (rayVc (fun x => n x + t * h x) c z)
      (rayVc (fun x => n x + 0 * h x) c z) ≤ ε by simpa using hs
  refine unif_close (Φ := fun t z => rayVc (fun x => n x + t * h x) c z) hK hr0 ?_ ?_ hε
  · -- joint continuity
    have hN : Continuous fun q : ℝ × (F × F) => n q.2.1 + q.1 * h q.2.1 :=
      (hn.continuous.comp (continuous_fst.comp continuous_snd)).add
        (continuous_fst.mul (hh.continuous.comp (continuous_fst.comp continuous_snd)))
    have hNi : ContinuousOn (fun q : ℝ × (F × F) => (n q.2.1 + q.1 * h q.2.1)⁻¹)
        (Icc (-r) r ×ˢ Kt) := hN.continuousOn.inv₀ fun q hq => (hNpos q hq).ne'
    have hG : Continuous fun q : ℝ × (F × F) => ∇ n q.2.1 + q.1 • ∇ h q.2.1 :=
      (hgn.comp (continuous_fst.comp continuous_snd)).add
        (continuous_fst.smul (hgh.comp (continuous_fst.comp continuous_snd)))
    have hp : Continuous fun q : ℝ × (F × F) => q.2.2 := continuous_snd.comp continuous_snd
    have hcc : Continuous fun q : ℝ × (F × F) => c q.2 := hc.comp continuous_snd
    have heq : (fun q : ℝ × (F × F) => rayVc (fun x => n x + q.1 * h x) c q.2) =
        fun q => c q.2 • ((n q.2.1 + q.1 * h q.2.1)⁻¹ ^ 2 • q.2.2,
          (‖q.2.2‖ ^ 2 * (n q.2.1 + q.1 * h q.2.1)⁻¹ ^ 3) • (∇ n q.2.1 + q.1 • ∇ h q.2.1)) := by
      funext q
      simp only [rayVc, rayV, grad_add hdn hdh]
    rw [heq]
    refine hcc.continuousOn.smul (ContinuousOn.prodMk ?_ ?_)
    · exact (hNi.pow 2).smul hp.continuousOn
    · exact ((hp.norm.pow 2).continuousOn.mul (hNi.pow 3)).smul hG.continuousOn
  · intro t z hz
    have h0 : c z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [rayVc, h0]

/-- a family of flows given only for parameters near `0` is the restriction of one given for
all parameters, of a field equal to the original one near `0` -/
lemma flow_bridge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : ℝ → E → E}
    {φ : ℝ → ℝ → E → E} (hφ0 : ∀ t a, φ t 0 a = a)
    (hφc : ∀ t a, ContinuousOn (fun s => φ t s a) (Icc 0 1))
    (hφd : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a, ∀ s ∈ Ico (0:ℝ) 1,
      HasDerivWithinAt (fun s => φ t s a) (V t (φ t s a)) (Ici s) s) :
    ∃ (V' : ℝ → E → E) (φ' : ℝ → ℝ → E → E), (∀ᶠ t in 𝓝 (0:ℝ), V' t = V t ∧ φ' t = φ t) ∧
      (∀ t a, φ' t 0 a = a) ∧ (∀ t a, ContinuousOn (fun s => φ' t s a) (Icc 0 1)) ∧
      ∀ t a, ∀ s ∈ Ico (0:ℝ) 1,
        HasDerivWithinAt (fun s => φ' t s a) (V' t (φ' t s a)) (Ici s) s := by
  classical
  set P : ℝ → Prop := fun t => ∀ a, ∀ s ∈ Ico (0:ℝ) 1,
    HasDerivWithinAt (fun s => φ t s a) (V t (φ t s a)) (Ici s) s with hPd
  refine ⟨fun t => if P t then V t else 0, fun t => if P t then φ t else fun _ a => a,
    ?_, fun t a => ?_, fun t a => ?_, fun t a s hs => ?_⟩
  · filter_upwards [hφd] with t ht
    exact ⟨if_pos ht, if_pos ht⟩
  · by_cases ht : P t
    · simp only [if_pos ht]; exact hφ0 t a
    · simp only [if_neg ht]
  · by_cases ht : P t
    · simp only [if_pos ht]; exact hφc t a
    · simp only [if_neg ht]; exact continuousOn_const
  · by_cases ht : P t
    · simp only [if_pos ht]; exact ht a s hs
    · simp only [if_neg ht, Pi.zero_apply]; exact hasDerivWithinAt_const _ _ _


/-- **Continuous dependence of rays on the medium.**  Rays of `n + t h` from `x₀` to `x₁`
(initial momenta `v t`, lying in a compact set where the problem for `n` has the unique
solution `v 0`) converge, with their velocities, to the ray of `n`; and
`|g(γ_t)| |γ_t'|` stays bounded.  (Inputs `hconv`, `hB` of `first_variation`.) -/
theorem rays_converge {n h : F → ℝ} (hn : ContDiff ℝ 3 n) (hpos : ∀ x, 0 < n x)
    (hh : ContDiff ℝ 1 h) {c : F × F → ℝ} (hc : ContDiff ℝ 2 c) (hcs : HasCompactSupport c)
    {φ : ℝ → ℝ → F × F → F × F} (hφ0 : ∀ t a, φ t 0 a = a)
    (hφc : ∀ t a, ContinuousOn (fun s => φ t s a) (Icc 0 1))
    (hφd : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a, ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt (fun s => φ t s a)
      (rayVc (fun x => n x + t * h x) c (φ t s a)) (Ici s) s)
    (x₀ x₁ : F) {v : ℝ → F} (hv : ∀ᶠ t in 𝓝 (0:ℝ), (φ t 1 (x₀, v t)).1 = x₁)
    {Kc : Set F} (hK : IsCompact Kc) (hvK : ∀ᶠ t in 𝓝 (0:ℝ), v t ∈ Kc)
    (huniq : ∀ w ∈ Kc, (φ 0 1 (x₀, w)).1 = x₁ → w = v 0) :
    Tendsto v (𝓝 0) (𝓝 (v 0)) ∧
    (∀ s ∈ Icc (0:ℝ) 1,
      Tendsto (fun t => (φ t s (x₀, v t)).1) (𝓝 0) (𝓝 (φ 0 s (x₀, v 0)).1) ∧
      Tendsto (fun t => (rayVc (fun x => n x + t * h x) c (φ t s (x₀, v t))).1) (𝓝 0)
        (𝓝 (rayVc n c (φ 0 s (x₀, v 0))).1)) ∧
    ∀ {g : F → ℝ}, Continuous g → ∃ B, ∀ᶠ t in 𝓝 (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      |g (φ t s (x₀, v t)).1| *
        ‖(rayVc (fun x => n x + t * h x) c (φ t s (x₀, v t))).1‖ ≤ B := by
  set V : ℝ → F × F → F × F := fun t => rayVc (fun x => n x + t * h x) c with hVdef
  have hV0 : V 0 = rayVc n c := by
    simp only [hVdef, zero_mul, add_zero]
  have hV2 : ContDiff ℝ 2 (rayVc n c) := contDiff_rayVc hn hpos hc hcs
  have hVs : HasCompactSupport (rayVc n c) := hasCompactSupport_rayVc hn hpos hc hcs
  obtain ⟨K, hKL⟩ := hV2.lipschitzWith_of_hasCompactSupport hVs (by norm_num)
  have hL : LipschitzWith K (V 0) := by rw [hV0]; exact hKL
  have hVt : ∀ ε > 0, ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, dist (V t z) (V 0 z) ≤ ε := by
    intro ε hε
    rw [hV0]
    exact rayVc_close (hn.of_le (by norm_num)) hpos hh hc.continuous hcs hε
  obtain ⟨V', φ', hEq, h0', hc', hd'⟩ := flow_bridge (V := V) hφ0 hφc hφd
  have hE0 := hEq.self_of_nhds
  have hL' : LipschitzWith K (V' 0) := by rw [hE0.1]; exact hL
  have hVt' : ∀ ε > 0, ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, dist (V' t z) (V' 0 z) ≤ ε := by
    intro ε hε
    filter_upwards [hVt ε hε, hEq] with t ht he z
    rw [he.1, hE0.1]; exact ht z
  -- shooting
  have hι : Continuous fun w : F => ((x₀, w) : F × F) := continuous_const.prodMk continuous_id
  have hP : LipschitzWith 1 (Prod.fst : F × F → F) := LipschitzWith.prod_fst
  have hv' : ∀ᶠ t in 𝓝 (0:ℝ), (φ' t 1 (x₀, v t)).1 = x₁ := by
    filter_upwards [hv, hEq] with t ht he
    rw [he.2]; exact ht
  have huniq' : ∀ w ∈ Kc, (φ' 0 1 (x₀, w)).1 = x₁ → w = v 0 := by
    rw [hE0.2]; exact huniq
  have hvt : Tendsto v (𝓝 0) (𝓝 (v 0)) :=
    ODE.shoot_tendsto hL' hVt' hc' hd' h0' hι hP hv' hK hvK huniq'
  have ha : Tendsto (fun t => ((x₀, v t) : F × F)) (𝓝 0) (𝓝 (x₀, v 0)) :=
    (hι.tendsto _).comp hvt
  refine ⟨hvt, fun s hs => ⟨?_, ?_⟩, ?_⟩
  · have : Tendsto (fun t => φ' t s (x₀, v t)) (𝓝 0) (𝓝 (φ' 0 s (x₀, v 0))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [ODE.traj_tendsto hL' hVt' hc' hd' h0' ha (half_pos hε)] with t ht
      exact (ht s hs).trans_lt (half_lt_self hε)
    rw [hE0.2] at this
    refine ((continuous_fst.tendsto _).comp this).congr' ?_
    filter_upwards [hEq] with t he
    simp [he.2]
  · have : Tendsto (fun t => V' t (φ' t s (x₀, v t))) (𝓝 0)
        (𝓝 (V' 0 (φ' 0 s (x₀, v 0)))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [ODE.vel_tendsto hL' hVt' hc' hd' h0' ha (half_pos hε)] with t ht
      exact (ht s hs).trans_lt (half_lt_self hε)
    rw [hE0.1, hE0.2, hV0] at this
    refine ((continuous_fst.tendsto _).comp this).congr' ?_
    filter_upwards [hEq] with t he
    simp [he.1, he.2, hVdef]
  · intro g hg
    obtain ⟨M, hM⟩ := hV2.continuous.bounded_above_of_compact_support hVs
    obtain ⟨B, hB⟩ := ODE.traj_bound hL' hVt' hc' hd' h0' ha (hg.comp continuous_fst)
      (M := M) (by rw [hE0.1, hV0]; exact hM)
    refine ⟨B, ?_⟩
    filter_upwards [hB, hEq] with t ht he s hs
    refine le_trans ?_ (ht s hs)
    rw [he.1, he.2]
    exact mul_le_mul_of_nonneg_left (norm_fst_le _) (abs_nonneg _)

end InverseProblemsLean.Travel
