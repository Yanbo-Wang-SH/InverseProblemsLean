import InverseProblemsLean.Complex.Painleve
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Uniqueness from `L²` boundary values

If `F` is holomorphic on the rectangle `R⁻ = (a,b) × (-1,0)` and `F(· - ih) → 0` in `L²(a,b)` as
`h → 0⁺`, then `F ≡ 0` on `R⁻`.  Proof: the averages `Φ_ε(z) = ∫₀^ε F(z+s) ds` are holomorphic,
tend to `0` uniformly at the real segment (Cauchy–Schwarz), so vanish by Schwarz reflection
(`reflect_zero`); differentiating in `ε` gives `F = 0` near the segment, and the identity theorem
concludes. -/

open Complex Set Metric Filter Topology MeasureTheory
open scoped Interval

namespace InverseProblemsLean.L2Boundary

/-- holomorphy of the horizontal average `z ↦ ∫₀^ε F(z+t) dt`. -/
lemma hasDerivAt_avg {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    {ε : ℝ} (hε : 0 ≤ ε) {z0 : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hK : ∀ w ∈ closedBall z0 ρ, ∀ t ∈ Icc (0:ℝ) ε, w + t ∈ U) :
    HasDerivAt (fun z => ∫ t in (0:ℝ)..ε, F (z + t)) (∫ t in (0:ℝ)..ε, deriv F (z0 + t)) z0 := by
  have hdF : ContinuousOn (deriv F) U := ((hF.analyticOnNhd hU).deriv).continuousOn
  set K : Set ℂ := (fun p : ℂ × ℝ => p.1 + p.2) '' (closedBall z0 ρ ×ˢ Icc 0 ε)
  have hKc : IsCompact K := (isCompact_closedBall z0 ρ |>.prod isCompact_Icc).image (by fun_prop)
  have hKU : K ⊆ U := by
    rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩; exact hK w hw t ht
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hdF.mono hKU)
  have hIoc : Ι (0:ℝ) ε ⊆ Icc 0 ε := by
    rw [uIoc_of_le hε]; exact Ioc_subset_Icc_self
  have hcont : ∀ w ∈ closedBall z0 ρ, ContinuousOn (fun t : ℝ => F (w + t)) (Icc 0 ε) := by
    intro w hw
    exact hF.continuousOn.comp (by fun_prop) fun t ht => hK w hw t ht
  have hcont' : ContinuousOn (fun t : ℝ => deriv F (z0 + t)) (Icc 0 ε) :=
    hdF.comp (by fun_prop) fun t ht => hK z0 (mem_closedBall_self hρ.le) t ht
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => M)
    (F' := fun z t => deriv F (z + t)) (ball_mem_nhds z0 hρ) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [ball_mem_nhds z0 hρ] with x hx
    exact ((hcont x (ball_subset_closedBall hx)).mono hIoc).aestronglyMeasurable measurableSet_uIoc
  · exact (hcont z0 (mem_closedBall_self hρ.le)).intervalIntegrable_of_Icc hε
  · exact (hcont'.mono hIoc).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun t ht x hx => ?_
    exact hM _ ⟨⟨x, t⟩, ⟨ball_subset_closedBall hx, hIoc ht⟩, rfl⟩
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun t ht x hx => ?_
    have hxt : x + t ∈ U := hK x (ball_subset_closedBall hx) t (hIoc ht)
    exact ((hF.differentiableAt (hU.mem_nhds hxt)).hasDerivAt).comp_add_const x t

/-- the open rectangle `(a,b) × (-1,0)` -/
def Rm (a b : ℝ) : Set ℂ := {z | z.re ∈ Ioo a b ∧ z.im ∈ Ioo (-1) 0}

lemma isOpen_Rm (a b : ℝ) : IsOpen (Rm a b) :=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

lemma convex_Rm (a b : ℝ) : Convex ℝ (Rm a b) := by
  have : Rm a b = (fun z : ℂ => z.re) ⁻¹' Ioo a b ∩ (fun z : ℂ => z.im) ⁻¹' Ioo (-1) 0 := rfl
  rw [this]
  exact ((convex_Ioo a b).linear_preimage reLm).inter
    ((convex_Ioo (-1) 0).linear_preimage imLm)

lemma abs_re_sub_lt {z c : ℂ} {r : ℝ} (h : z ∈ ball c r) : |z.re - c.re| < r := by
  rw [mem_ball, dist_eq_norm] at h
  exact lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z - c)) h

lemma abs_im_sub_lt {z c : ℂ} {r : ℝ} (h : z ∈ ball c r) : |z.im - c.im| < r := by
  rw [mem_ball, dist_eq_norm] at h
  exact lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (z - c)) h

/-- **Uniqueness from `L¹` (hence `L²`) boundary values** on a rectangle. -/
theorem boundary_zero {F : ℂ → ℂ} {a b : ℝ} (hab : a < b) (hF : DifferentiableOn ℂ F (Rm a b))
    (hInt : ∀ h : ℝ, 0 < h → h < 1 → IntervalIntegrable (fun x : ℝ => ‖F (x - h * I)‖) volume a b)
    (hL : Tendsto (fun h : ℝ => ∫ x in a..b, ‖F (x - h * I)‖) (𝓝[>] 0) (𝓝 0)) :
    ∀ z ∈ Rm a b, F z = 0 := by
  set c : ℝ := (a + b) / 2
  set r : ℝ := min ((b - a) / 8) (1 / 2)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hr1 : r ≤ (b - a) / 8 := min_le_left _ _
  have hr2 : r ≤ 1 / 2 := min_le_right _ _
  have hRo := isOpen_Rm a b
  -- points `z + t` stay in the rectangle
  have hin : ∀ z : ℂ, |z.re - c| < 3 / 2 * r → -(3 / 2 * r) < z.im → z.im < 0 →
      ∀ t ∈ Icc (0:ℝ) r, z + t ∈ Rm a b := by
    intro z hzr hzi hzi' t ht
    have h1 := abs_lt.1 hzr
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [add_re, ofReal_re]; simp only [c] at h1; nlinarith [ht.1]
    · simp only [add_re, ofReal_re]; simp only [c] at h1; nlinarith [ht.2]
    · simp only [add_im, ofReal_im, add_zero]; nlinarith
    · simp only [add_im, ofReal_im, add_zero]; exact hzi'
  -- Step 1: the averages vanish on the lower half disk
  have havg : ∀ ε ∈ Ioc (0:ℝ) r, ∀ z ∈ ball (c : ℂ) r, z.im < 0 →
      ∫ t in (0:ℝ)..ε, F (z + t) = 0 := by
    intro ε hε
    set Φ : ℂ → ℂ := fun z => ∫ t in (0:ℝ)..ε, F (z + t)
    set f : ℂ → ℂ := fun z => if z.im = 0 then 0 else Φ z
    have hεr : Icc (0:ℝ) ε ⊆ Icc 0 r := Icc_subset_Icc le_rfl hε.2
    -- holomorphy of `Φ` on the lower half disk
    have hΦd : ∀ z0 ∈ ball (c : ℂ) r, z0.im < 0 → HasDerivAt Φ
        (∫ t in (0:ℝ)..ε, deriv F (z0 + t)) z0 := by
      intro z0 hz0 hz0i
      have hre := abs_re_sub_lt hz0
      have him := abs_im_sub_lt hz0
      simp only [ofReal_re, ofReal_im, sub_zero] at hre him
      set ρ := min (-z0.im / 2) (r / 2)
      have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
      refine hasDerivAt_avg hRo hF hε.1.le hρ fun w hw t ht => ?_
      have hw1 := abs_re_sub_lt (closedBall_subset_ball (lt_add_one ρ) hw)
      have hwr : |w.re - z0.re| ≤ ρ := by
        rw [mem_closedBall, dist_eq_norm] at hw
        exact le_trans (by simpa using Complex.abs_re_le_norm (w - z0)) hw
      have hwi : |w.im - z0.im| ≤ ρ := by
        rw [mem_closedBall, dist_eq_norm] at hw
        exact le_trans (by simpa using Complex.abs_im_le_norm (w - z0)) hw
      have hρ1 : ρ ≤ -z0.im / 2 := min_le_left _ _
      have hρ2 : ρ ≤ r / 2 := min_le_right _ _
      refine hin w ?_ ?_ ?_ t (hεr ht)
      · have := abs_lt.1 hre; have := abs_le.1 hwr; rw [abs_lt]; constructor <;> linarith
      · have := abs_lt.1 him; have := abs_le.1 hwi; linarith
      · have := abs_le.1 hwi; linarith
    have hfd : DifferentiableOn ℂ f (ball (c : ℂ) r ∩ {z | z.im < 0}) := by
      intro z hz
      have hev : f =ᶠ[𝓝 z] Φ := by
        filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hz.2] with w hw
        simp only [f, if_neg (ne_of_lt (show w.im < 0 from hw))]
      exact ((hΦd z hz.1 hz.2).differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
    -- the bound `‖Φ z‖ ≤ ∫_a^b ‖F(u - h i)‖`, `h = -Im z`
    have hbd : ∀ z ∈ ball (c : ℂ) r, z.im < 0 → ‖Φ z‖ ≤ ∫ x in a..b, ‖F (x - ((-z.im : ℝ) : ℂ) * I)‖ := by
      intro z hz hzi
      have hre := abs_lt.1 (abs_re_sub_lt hz)
      have him := abs_lt.1 (abs_im_sub_lt hz)
      simp only [ofReal_re, ofReal_im, sub_zero] at hre him
      have hz' : ∀ u : ℝ, (z.re + u : ℝ) - ((-z.im : ℝ) : ℂ) * I = z + u := by
        intro u; apply Complex.ext <;> simp
      have hcontF : ContinuousOn (fun t : ℝ => F (z + t)) (Icc 0 ε) :=
        hF.continuousOn.comp (by fun_prop) fun t ht =>
          hin z (by rw [abs_lt]; constructor <;> linarith) (by linarith) hzi t (hεr ht)
      calc ‖Φ z‖ ≤ ∫ t in (0:ℝ)..ε, ‖F (z + t)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hε.1.le
        _ = ∫ t in (0:ℝ)..ε, ‖F (((z.re + t : ℝ) : ℂ) - ((-z.im : ℝ) : ℂ) * I)‖ := by
            refine intervalIntegral.integral_congr fun u _ => ?_
            rw [show ((z.re + u : ℝ) : ℂ) - ((-z.im : ℝ) : ℂ) * I = z + u by
              apply Complex.ext <;> simp]
        _ = ∫ u in z.re + 0..z.re + ε, ‖F (u - ((-z.im : ℝ) : ℂ) * I)‖ :=
            intervalIntegral.integral_comp_add_left (fun u : ℝ => ‖F (u - ((-z.im : ℝ) : ℂ) * I)‖) z.re
        _ ≤ ∫ x in a..b, ‖F (x - ((-z.im : ℝ) : ℂ) * I)‖ := by
            have hza : a ≤ z.re + 0 := by
              have := hre.1; simp only [c] at this; linarith
            have hzb : z.re + ε ≤ b := by
              have := hre.2; simp only [c] at this; linarith [hε.2]
            refine intervalIntegral.integral_mono_interval hza (by linarith [hε.1]) hzb
              (Eventually.of_forall fun _ => norm_nonneg _) (hInt (-z.im) (by linarith) (by linarith [him.1, hr2]))
    have hfc : ContinuousOn f (ball (c : ℂ) r ∩ {z | z.im ≤ 0}) := by
      intro z hz
      rcases (show z.im ≤ 0 from hz.2).lt_or_eq with hzi | hzi
      · exact (hfd.continuousOn z ⟨hz.1, hzi⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds ((isOpen_ball.inter
            (isOpen_lt continuous_im continuous_const)).mem_nhds ⟨hz.1, hzi⟩))
      · have hfz : f z = 0 := by simp only [f, if_pos hzi]
        rw [ContinuousWithinAt, hfz, Metric.tendsto_nhds]
        intro e he
        obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.1 hL e he
        have hev : ∀ᶠ w in 𝓝[ball (c : ℂ) r ∩ {z | z.im ≤ 0}] z, |w.im| < δ := by
          refine mem_nhdsWithin_of_mem_nhds ?_
          have : Continuous fun w : ℂ => |w.im| := continuous_im.abs
          have h1 := this.continuousAt (x := z)
          have h2 : |z.im| < δ := by rw [hzi, abs_zero]; exact hδ
          exact h1.eventually (gt_mem_nhds h2)
        filter_upwards [hev, self_mem_nhdsWithin] with w hw1 hw2
        rcases (show w.im ≤ 0 from hw2.2).lt_or_eq with hwi | hwi
        · rw [dist_zero_right]
          simp only [f, if_neg (ne_of_lt hwi)]
          refine lt_of_le_of_lt (hbd w hw2.1 hwi) ?_
          have hx : dist (-w.im) 0 < δ := by rw [Real.dist_eq, sub_zero, abs_neg]; exact hw1
          have := hδ' (x := -w.im) (show (0:ℝ) < -w.im by linarith) hx
          rw [Real.dist_eq, sub_zero] at this
          exact lt_of_le_of_lt (le_abs_self _) this
        · simp only [f, if_pos hwi, dist_self]; exact he
    have h0 : ∀ z ∈ ball (c : ℂ) r, z.im = 0 → f z = 0 := fun z _ hz => by simp only [f, if_pos hz]
    have href := InverseProblemsLean.Painleve.reflect_zero (c := c) (r := r) hfc hfd h0
    intro z hz hzi
    have := href z hz hzi
    simpa only [f, if_neg (ne_of_lt hzi)] using this
  -- Step 2: differentiate in `ε`
  have hpt : ∀ z ∈ ball (c : ℂ) (r / 2), z.im < 0 → ∀ ε ∈ Ioo (0:ℝ) r, F (z + ε) = 0 := by
    intro z hz hzi ε hε
    have hre := abs_lt.1 (abs_re_sub_lt hz)
    have him := abs_lt.1 (abs_im_sub_lt hz)
    simp only [ofReal_re, ofReal_im, sub_zero] at hre him
    have hz1 : z ∈ ball (c : ℂ) r := ball_subset_ball (by linarith) hz
    set S : Set ℝ := {t | z + t ∈ Rm a b}
    have hSo : IsOpen S := hRo.preimage (by fun_prop)
    have hSc : ContinuousOn (fun t : ℝ => F (z + t)) S :=
      hF.continuousOn.comp (by fun_prop) fun t ht => ht
    have hIS : ∀ t ∈ Icc (0:ℝ) r, t ∈ S := fun t ht =>
      hin z (by rw [abs_lt]; constructor <;> linarith) (by linarith) hzi t ht
    have hεS : ε ∈ S := hIS ε ⟨hε.1.le, hε.2.le⟩
    have hD : HasDerivAt (fun e => ∫ t in (0:ℝ)..e, F (z + t)) (F (z + ε)) ε := by
      refine intervalIntegral.integral_hasDerivAt_right ?_
        (hSc.stronglyMeasurableAtFilter hSo ε hεS) (hSc.continuousAt (hSo.mem_nhds hεS))
      refine (hSc.mono ?_).intervalIntegrable
      intro t ht
      rw [uIcc_of_le hε.1.le] at ht
      exact hIS t ⟨ht.1, ht.2.trans hε.2.le⟩
    have hev : (fun e => ∫ t in (0:ℝ)..e, F (z + t)) =ᶠ[𝓝 ε] fun _ => (0:ℂ) := by
      filter_upwards [Ioo_mem_nhds hε.1 hε.2] with e he
      exact havg e ⟨he.1, he.2.le⟩ z hz1 hzi
    exact hD.unique ((hasDerivAt_const ε (0:ℂ)).congr_of_eventuallyEq hev)
  -- Step 3: `F = 0` on a small ball, then the identity theorem
  set p : ℂ := (c + r / 4 : ℝ) - ((r / 4 : ℝ) : ℂ) * I
  have hpre : p.re = c + r / 4 := by simp [p]
  have hpim : p.im = -(r / 4) := by simp [p]
  have hloc : F =ᶠ[𝓝 p] 0 := by
    filter_upwards [ball_mem_nhds p (show 0 < r / 8 by linarith)] with w hw
    have hw' := hw
    rw [mem_ball, dist_eq_norm] at hw'
    have hz : w - ((r / 4 : ℝ) : ℂ) ∈ ball (c : ℂ) (r / 2) := by
      rw [mem_ball, dist_eq_norm]
      have : w - ((r / 4 : ℝ) : ℂ) - c = (w - p) - ((r / 4 : ℝ) : ℂ) * I := by
        simp only [p]; push_cast; ring
      rw [this]
      calc ‖(w - p) - ((r / 4 : ℝ) : ℂ) * I‖ ≤ ‖w - p‖ + ‖((r / 4 : ℝ) : ℂ) * I‖ := norm_sub_le _ _
        _ < r / 8 + r / 4 := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by linarith : 0 < r / 4)]; linarith
        _ ≤ r / 2 := by linarith
    have hwi := abs_lt.1 (abs_im_sub_lt hw)
    have hzi : (w - ((r / 4 : ℝ) : ℂ)).im < 0 := by
      simp only [sub_im, ofReal_im, sub_zero]; rw [hpim] at hwi; linarith
    have := hpt _ hz hzi (r / 4) ⟨by linarith, by linarith⟩
    simpa using this
  have hpR : p ∈ Rm a b := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [hpre, hpim, c] <;> linarith
  intro z hz
  exact (hF.analyticOnNhd hRo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_Rm a b).isPreconnected hpR hloc hz

end InverseProblemsLean.L2Boundary
