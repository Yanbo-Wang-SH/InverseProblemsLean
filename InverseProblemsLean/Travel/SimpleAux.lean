import InverseProblemsLean.Travel.RayCk
import InverseProblemsLean.ODE.Ck

/-!
# Auxiliary facts on the ray flow of the media `n + t h`

* the zero-momentum ray stays at its starting point (`flow_zero_momentum`);
* the field is bounded uniformly in `t` (`rayVc_bound`), so the flow is Lipschitz in time
  (`flow_lip_time`);
* the flow `(t, w, s) ↦ φ_t(s; x₀, w)` is jointly continuous (`flow_joint_continuous`, with the
  time clamped to `[0, 1]`).
-/

open Set Filter Topology InnerProductSpace Real Metric
open scoped NNReal Gradient

namespace InverseProblemsLean.Travel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {n h : F → ℝ} (hn : ContDiff ℝ 3 n) (hh : ContDiff ℝ 3 h) {r : ℝ} (hr : 0 < r)
  (hposr : ∀ t ∈ Ioo (-r) r, ∀ x, 0 < n x + t * h x)
  {c : F × F → ℝ} (hc : ContDiff ℝ 2 c) (hcs : HasCompactSupport c)
  {φ : ℝ → ℝ → F × F → F × F} (hφ0 : ∀ τ a, φ τ 0 a = a)
  (hφc : ∀ τ a, Continuous fun s => φ τ s a)
  (hφd : ∀ τ ∈ Ioo (-r) r, ∀ a, ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt (fun s => φ τ s a)
      (rayVc (fun x => n x + τ * h x) c (φ τ s a)) (Ici s) s)

include hn hh hposr hc hcs hφ0 hφc hφd in
/-- the zero-momentum ray is stationary -/
lemma flow_zero_momentum {t : ℝ} (ht : t ∈ Ioo (-r) r) (x₀ : F) :
    ∀ s ∈ Icc (0:ℝ) 1, φ t s (x₀, 0) = (x₀, 0) := by
  have hN : ContDiff ℝ 3 fun x => n x + t * h x := hn.add (contDiff_const.mul hh)
  have hpN : ∀ x, 0 < n x + t * h x := hposr t ht
  obtain ⟨K, hK⟩ := (contDiff_rayVc hN hpN hc hcs).lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_rayVc hN hpN hc hcs) (by norm_num)
  have hz : rayVc (fun x => n x + t * h x) c (x₀, 0) = 0 := by simp [rayVc, rayV]
  refine ODE.sol_unique hK (hφc t _).continuousOn (hφd t ht _) continuousOn_const
    (fun s _ => ?_) (by rw [hφ0]) 
  rw [hz]; exact hasDerivWithinAt_const _ _ _

include hn hh hr hposr hc hcs in
/-- the fields are bounded uniformly for `|t| ≤ r/2` -/
lemma rayVc_bound : ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc (-(r / 2)) (r / 2), ∀ z,
    ‖rayVc (fun x => n x + t * h x) c z‖ ≤ B := by
  have hcont : ContinuousOn (fun q : ℝ × (F × F) => rayVc (fun x => n x + q.1 * h x) c q.2)
      (Ioo (-r) r ×ˢ univ) :=
    (contDiffOn_rayVc_param (m := 0) (by simpa using hn.of_le (by norm_num))
      (by simpa using hh.of_le (by norm_num)) hposr (hc.of_le (by norm_num))).continuousOn
  have hKc : IsCompact (Icc (-(r / 2)) (r / 2) ×ˢ tsupport c) := isCompact_Icc.prod hcs
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hcont.mono fun q hq =>
    ⟨⟨by linarith [hq.1.1, hr], by linarith [hq.1.2, hr]⟩, mem_univ _⟩)
  refine ⟨max B 0, le_max_right _ _, fun t ht z => ?_⟩
  by_cases hz : z ∈ tsupport c
  · exact (hB (t, z) ⟨ht, hz⟩).trans (le_max_left _ _)
  · have : c z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [rayVc, this]

include hr hφc hφd in
/-- the flow is Lipschitz in time with the field bound -/
lemma flow_lip_time {B : ℝ} (hB : ∀ t ∈ Icc (-(r / 2)) (r / 2), ∀ z,
      ‖rayVc (fun x => n x + t * h x) c z‖ ≤ B) {t : ℝ} (ht : t ∈ Icc (-(r / 2)) (r / 2))
    (a : F × F) {s s' : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hs' : s' ∈ Icc (0:ℝ) 1) :
    dist (φ t s a) (φ t s' a) ≤ B * |s - s'| := by
  have key : ∀ u u', u ∈ Icc (0:ℝ) 1 → u' ∈ Icc (0:ℝ) 1 → u ≤ u' →
      ‖φ t u' a - φ t u a‖ ≤ B * (u' - u) := by
    intro u u' hu hu' huu'
    refine norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun σ => φ t σ a)
      (f' := fun σ => rayVc (fun x => n x + t * h x) c (φ t σ a))
      (hφc t a).continuousOn (fun σ hσ => hφd t ⟨by linarith [ht.1], by linarith [ht.2]⟩ a σ ⟨hu.1.trans hσ.1, hσ.2.trans_le hu'.2⟩)
      (fun σ _ => hB t ht _) u' ⟨huu', le_rfl⟩
  rcases le_total s s' with h1 | h1
  · rw [dist_comm, dist_eq_norm, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact key s s' hs hs' h1
  · rw [dist_eq_norm, abs_of_nonneg (by linarith)]
    exact key s' s hs' hs h1

include hn hh hr hposr hc hcs hφ0 hφc hφd in
/-- **joint continuity of the flow** in `(t, w, s)` (time clamped to `[0, 1]`) -/
lemma flow_joint_continuous (x₀ : F) {t0 : ℝ} (ht0 : t0 ∈ Ioo (-(r / 3)) (r / 3)) (w0 : F)
    (σ0 : ℝ) : ContinuousAt (fun p : (ℝ × F) × ℝ =>
      φ p.1.1 (projIcc 0 1 zero_le_one p.2) (x₀, p.1.2)) ((t0, w0), σ0) := by
  obtain ⟨B, hB0, hB⟩ := rayVc_bound hn hh hr hposr hc hcs
  set s0 : ℝ := ((projIcc 0 1 zero_le_one σ0 : Icc (0:ℝ) 1) : ℝ)
  have hs0 : s0 ∈ Icc (0:ℝ) 1 := (projIcc 0 1 zero_le_one σ0).2
  have hflow := ray_flow_contDiff 0 (n := n) (h := h) (hn.of_le (by norm_num))
    (hh.of_le (by norm_num)) hr hposr (hc.of_le (by norm_num)) hcs zero_le_one hφ0 hφc hφd s0 hs0
  have hS : IsOpen (Ioo (-(r / 3)) (r / 3) ×ˢ (univ : Set (F × F))) := isOpen_Ioo.prod isOpen_univ
  have hc0 : ContinuousAt (fun q : ℝ × (F × F) => φ q.1 s0 q.2) (t0, (x₀, w0)) :=
    hflow.continuousOn.continuousAt (hS.mem_nhds ⟨ht0, mem_univ _⟩)
  have hc1 : ContinuousAt (fun q : ℝ × F => φ q.1 s0 (x₀, q.2)) (t0, w0) :=
    ContinuousAt.comp_of_eq hc0
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousAt rfl
  rw [Metric.continuousAt_iff] at hc1 ⊢
  intro ε hε
  obtain ⟨δ1, hδ1, hδ1'⟩ := hc1 (ε / 2) (by positivity)
  refine ⟨min δ1 (min (ε / (2 * (B + 1))) (r / 6)), by positivity, fun {p} hp => ?_⟩
  obtain ⟨⟨t, w⟩, σ⟩ := p
  have hp2 : dist ((t, w) : ℝ × F) (t0, w0) < δ1 := by
    refine lt_of_le_of_lt ?_ (hp.trans_le (min_le_left _ _))
    rw [Prod.dist_eq (x := ((t, w), σ))]
    exact le_max_left _ _
  have hp1 : dist t t0 < r / 6 := by
    refine lt_of_le_of_lt ?_ (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Prod.dist_eq (x := ((t, w), σ)), Prod.dist_eq (x := (t, w))]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hp3 : dist σ σ0 < ε / (2 * (B + 1)) := by
    refine lt_of_le_of_lt ?_ (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rw [Prod.dist_eq (x := ((t, w), σ))]
    exact le_max_right _ _
  have htI : t ∈ Icc (-(r / 2)) (r / 2) := by
    rw [Real.dist_eq] at hp1
    constructor <;> linarith [abs_lt.1 hp1, ht0.1, ht0.2]
  set s : ℝ := ((projIcc 0 1 zero_le_one σ : Icc (0:ℝ) 1) : ℝ)
  have hs : s ∈ Icc (0:ℝ) 1 := (projIcc 0 1 zero_le_one σ).2
  have hss : |s - s0| ≤ |σ - σ0| := by
    have := (LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul σ σ0
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at this
    simpa using this
  show dist (φ t s (x₀, w)) (φ t0 s0 (x₀, w0)) < ε
  calc dist (φ t s (x₀, w)) (φ t0 s0 (x₀, w0))
      ≤ dist (φ t s (x₀, w)) (φ t s0 (x₀, w)) + dist (φ t s0 (x₀, w)) (φ t0 s0 (x₀, w0)) :=
        dist_triangle _ _ _
    _ < B * (ε / (2 * (B + 1))) + ε / 2 := by
        refine add_lt_add_of_le_of_lt ?_ (hδ1' hp2)
        refine (flow_lip_time hr hφc hφd hB htI _ hs hs0).trans ?_
        refine mul_le_mul_of_nonneg_left (hss.trans ?_) hB0
        rw [← Real.dist_eq]; exact hp3.le
    _ ≤ ε := by
        have : B * (ε / (2 * (B + 1))) ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith

end InverseProblemsLean.Travel
