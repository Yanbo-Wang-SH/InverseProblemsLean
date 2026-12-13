import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Removability of a horizontal line (Painlevé) and the Schwarz reflection principle

`painleve_line`: if `f` is continuous on an open set `U` and holomorphic on `U \ {Im z = y₀}`,
then `f` is holomorphic on `U`.  (Morera: on a rectangle crossing the line, split it along the line;
each half is handled by the Cauchy–Goursat theorem for continuous-on-the-closure functions.) -/

open Complex Set Metric
open scoped Interval ComplexConjugate

namespace InverseProblemsLean.Painleve

variable {f : ℂ → ℂ}

/-- the boundary integral of a rectangle -/
noncomputable def bdry (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (re w + y * I)) - I • (∫ y : ℝ in z.im..w.im, f (re z + y * I))

lemma bdry_zero_of {U : Set ℂ} (hc : ContinuousOn f U) {y0 : ℝ}
    (hd : DifferentiableOn ℂ f (U ∩ {z | z.im ≠ y0})) {z w : ℂ}
    (hR : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U)
    (hy : y0 ∉ Ioo (min z.im w.im) (max z.im w.im)) : bdry f z w = 0 := by
  refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w (hc.mono hR) ?_
  refine hd.mono fun p hp => ⟨hR ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩, ?_⟩
  intro h; exact hy (h ▸ hp.2)

lemma not_mem_Ioo_endpoint (a y0 : ℝ) : y0 ∉ Ioo (min a y0) (max a y0) := by
  rintro ⟨h1, h2⟩
  rcases le_total a y0 with h | h
  · rw [max_eq_right h] at h2; exact lt_irrefl _ h2
  · rw [min_eq_right h] at h1; exact lt_irrefl _ h1

lemma not_mem_Ioo_endpoint' (a y0 : ℝ) : y0 ∉ Ioo (min y0 a) (max y0 a) := by
  rw [min_comm, max_comm]; exact not_mem_Ioo_endpoint a y0

/-- splitting the boundary integral along `Im = y₀`. -/
lemma bdry_split {z w : ℂ} {y0 : ℝ} (hc : ContinuousOn f ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
    (hy : y0 ∈ [[z.im, w.im]]) :
    bdry f z w = bdry f z (w.re + y0 * I) + bdry f (z.re + y0 * I) w := by
  have hv : ∀ x ∈ [[z.re, w.re]], ∀ a b : ℝ, a ∈ [[z.im, w.im]] → b ∈ [[z.im, w.im]] →
      IntervalIntegrable (fun y : ℝ => f (x + y * I)) MeasureTheory.volume a b := by
    intro x hx a b ha hb
    refine ContinuousOn.intervalIntegrable ?_
    refine hc.comp (by fun_prop) fun y hy' => ?_
    refine ⟨by simpa using hx, ?_⟩
    have := uIcc_subset_uIcc ha hb hy'
    simpa using this
  have hzr : z.re ∈ [[z.re, w.re]] := left_mem_uIcc
  have hwr : w.re ∈ [[z.re, w.re]] := right_mem_uIcc
  have hzi : z.im ∈ [[z.im, w.im]] := left_mem_uIcc
  have hwi : w.im ∈ [[z.im, w.im]] := right_mem_uIcc
  unfold bdry
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hv _ hwr _ _ hzi hy) (hv _ hwr _ _ hy hwi),
    ← intervalIntegral.integral_add_adjacent_intervals (hv _ hzr _ _ hzi hy) (hv _ hzr _ _ hy hwi)]
  simp only [smul_add]
  ring

theorem painleve_line {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn f U) (y0 : ℝ)
    (hd : DifferentiableOn ℂ f (U ∩ {z | z.im ≠ y0})) : DifferentiableOn ℂ f U := by
  rw [← isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU]
  refine ⟨fun z w hR => ?_, hc⟩
  have hR' : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U := hR
  have key : bdry f z w = 0 := by
    by_cases hy : y0 ∈ Ioo (min z.im w.im) (max z.im w.im)
    · have hy' : y0 ∈ [[z.im, w.im]] := Ioo_subset_Icc_self hy
      rw [bdry_split (hc.mono hR') hy']
      have h1 : [[z.re, (w.re + y0 * I).re]] ×ℂ [[z.im, (w.re + y0 * I).im]] ⊆ U := by
        intro p hp
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, add_im, mul_im, zero_add] at hp
        exact hR' ⟨hp.1, uIcc_subset_uIcc left_mem_uIcc hy' hp.2⟩
      have h2 : [[(z.re + y0 * I).re, w.re]] ×ℂ [[(z.re + y0 * I).im, w.im]] ⊆ U := by
        intro p hp
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, add_im, mul_im, zero_add] at hp
        exact hR' ⟨hp.1, uIcc_subset_uIcc hy' right_mem_uIcc hp.2⟩
      rw [bdry_zero_of hc hd h1 (by simpa using not_mem_Ioo_endpoint z.im y0),
        bdry_zero_of hc hd h2 (by simpa using not_mem_Ioo_endpoint' w.im y0), add_zero]
    · exact bdry_zero_of hc hd hR' hy
  have h := wedgeIntegral_add_wedgeIntegral_eq z w f
  unfold bdry at key
  rw [key] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **Schwarz reflection / boundary uniqueness**: on a disk centred on the real axis, a function
continuous on the closed lower half, holomorphic on the open lower half and vanishing on the real
diameter vanishes on the whole lower half. -/
theorem reflect_zero {c : ℝ} {r : ℝ} {f : ℂ → ℂ}
    (hc : ContinuousOn f (ball (c : ℂ) r ∩ {z | z.im ≤ 0}))
    (hd : DifferentiableOn ℂ f (ball (c : ℂ) r ∩ {z | z.im < 0}))
    (h0 : ∀ z ∈ ball (c : ℂ) r, z.im = 0 → f z = 0) :
    ∀ z ∈ ball (c : ℂ) r, z.im < 0 → f z = 0 := by
  classical
  set U := ball (c : ℂ) r
  set t : Set ℂ := {z | z.im ≤ 0}
  set g : ℂ → ℂ := fun z => conj (f (conj z))
  set H : ℂ → ℂ := t.piecewise f g
  have hconjU : ∀ z ∈ U, conj z ∈ U := by
    intro z hz
    simp only [U, mem_ball, dist_eq_norm] at hz ⊢
    have : conj z - (c : ℂ) = conj (z - c) := by rw [map_sub, conj_ofReal]
    rw [this, RCLike.norm_conj]; exact hz
  have hcl : closure t = t := (isClosed_le continuous_im continuous_const).closure_eq
  have hclc : closure tᶜ ⊆ {z : ℂ | 0 ≤ z.im} := by
    have : tᶜ = {z : ℂ | 0 < z.im} := by ext z; simp [t]
    rw [this]; exact closure_lt_subset_le continuous_const continuous_im
  have hfr : frontier t ⊆ {z : ℂ | z.im = 0} := frontier_le_subset_eq continuous_im continuous_const
  have hHc : ContinuousOn H U := by
    refine ContinuousOn.piecewise ?_ ?_ ?_
    · intro a ha
      have him : a.im = 0 := hfr ha.2
      have hca : conj a = a := by
        apply Complex.ext <;> simp [him]
      simp only [g, hca, h0 a ha.1 him, map_zero]
    · rw [hcl]; exact hc
    · have hg : ContinuousOn g (U ∩ {z : ℂ | 0 ≤ z.im}) := by
        have := continuous_conj.comp_continuousOn (hc.comp continuous_conj.continuousOn
          (fun z (hz : z ∈ U ∩ {z : ℂ | 0 ≤ z.im}) => (⟨hconjU z hz.1, show (conj z).im ≤ 0 by rw [conj_im]; have := hz.2; simp only [mem_setOf_eq] at this; linarith⟩ :
            conj z ∈ U ∩ t)))
        exact this
      exact hg.mono fun z hz => ⟨hz.1, hclc hz.2⟩
  have hHd : DifferentiableOn ℂ H (U ∩ {z | z.im ≠ 0}) := by
    intro z hz
    have hU : IsOpen U := isOpen_ball
    rcases lt_or_gt_of_ne hz.2 with hneg | hpos
    · have hev : H =ᶠ[nhds z] f := by
        filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hneg] with w hw
        simp only [H, Set.piecewise_eq_of_mem _ _ _ (show w ∈ t from le_of_lt hw)]
      have hfd : DifferentiableAt ℂ f z :=
        (hd z ⟨hz.1, hneg⟩).differentiableAt
          ((hU.inter (isOpen_lt continuous_im continuous_const)).mem_nhds ⟨hz.1, hneg⟩)
      exact (hfd.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hev : H =ᶠ[nhds z] g := by
        filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds (show z ∈ {w : ℂ | 0 < w.im} from hpos)] with w hw
        simp only [H, Set.piecewise_eq_of_notMem _ _ _ (show w ∉ t from not_le.2 hw)]
      have hcz : conj z ∈ U ∩ {w : ℂ | w.im < 0} := ⟨hconjU z hz.1, by simpa using hpos⟩
      have hfd : DifferentiableAt ℂ f (conj z) :=
        (hd _ hcz).differentiableAt
          ((hU.inter (isOpen_lt continuous_im continuous_const)).mem_nhds hcz)
      have hgd : DifferentiableAt ℂ g z := differentiableAt_conj_conj_iff.2 hfd
      exact (hgd.congr_of_eventuallyEq hev).differentiableWithinAt
  have hHol : DifferentiableOn ℂ H U := painleve_line isOpen_ball hHc 0 hHd
  -- `H` vanishes near the centre on the real line, hence everywhere
  intro z hz hzim
  have hr : 0 < r := by
    by_contra hr; push Not at hr
    rw [show U = ∅ from ball_eq_empty.2 hr] at hz; exact hz
  have hcU : (c : ℂ) ∈ U := mem_ball_self hr
  have hfreq : ∃ᶠ w in nhdsWithin (c : ℂ) {(c : ℂ)}ᶜ, H w = 0 := by
    set u : ℕ → ℂ := fun n => ((c + r / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hu : Filter.Tendsto u Filter.atTop (nhdsWithin (c : ℂ) {(c : ℂ)}ᶜ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
      · have h1 : Filter.Tendsto (fun n : ℕ => c + r / ((n : ℝ) + 2)) Filter.atTop (nhds c) := by
          have := (tendsto_const_div_atTop_nhds_zero_nat r).comp (Filter.tendsto_add_atTop_nat 2)
          have h2 : Filter.Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
            refine this.congr fun n => ?_
            simp
          simpa using h2.const_add c
        exact (continuous_ofReal.tendsto c).comp h1
      · simp only [u, mem_compl_iff, mem_singleton_iff]
        intro h
        have := ofReal_injective h
        have : 0 < r / ((n : ℝ) + 2) := by positivity
        linarith
    refine hu.frequently (Filter.Frequently.of_forall fun n => ?_)
    have hun : u n ∈ U := by
      simp only [U, u, mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      rw [show c + r / ((n : ℝ) + 2) - c = r / ((n : ℝ) + 2) by ring,
        abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
      nlinarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    have him : (u n).im = 0 := ofReal_im _
    simp only [H, Set.piecewise_eq_of_mem _ _ _ (show u n ∈ t from le_of_eq him)]
    exact h0 _ hun him
  have hzero := (hHol.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball _ _).isPreconnected hcU hfreq
  have := hzero hz
  simpa [H, Set.piecewise_eq_of_mem _ _ _ (show z ∈ t from le_of_lt hzim)] using this

end InverseProblemsLean.Painleve
