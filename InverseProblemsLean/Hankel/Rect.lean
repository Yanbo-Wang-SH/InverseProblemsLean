import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Rectangle contour integrals: `∮ (w-p)⁻¹ = 2πi` and a simple-pole residue formula

Infrastructure for the Hankel representation of the Mittag-Leffler function. The boundary
integral `rectInt f z w` is the expression in `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`
(counter-clockwise boundary of the rectangle with corners `z`, `w`). -/

open Complex MeasureTheory Set intervalIntegral

namespace InverseProblemsLean.Hankel

/-- Counter-clockwise boundary integral over the rectangle with lower-left `z`, upper-right `w`. -/
noncomputable def rectInt (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

lemma log_sub_log_neg_of_im_pos {u : ℂ} (hu : 0 < u.im) : log u - log (-u) = Real.pi * I := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_sub_pi_of_im_pos hu]

lemma log_neg_sub_log_of_im_neg {u : ℂ} (hu : u.im < 0) : log (-u) - log u = Real.pi * I := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_add_pi_of_im_neg hu]

/-- Horizontal segment: `∫_a^b (x + iy₀ - p)⁻¹ dx = log(b+iy₀-p) - log(a+iy₀-p)` when `y₀ ≠ Im p`. -/
lemma integral_horiz {a b y₀ : ℝ} {p : ℂ} (hy : y₀ ≠ p.im) :
    ∫ x : ℝ in a..b, ((x : ℂ) + y₀ * I - p)⁻¹ =
      log (b + y₀ * I - p) - log (a + y₀ * I - p) := by
  have hslit : ∀ x : ℝ, (x : ℂ) + y₀ * I - p ∈ slitPlane := fun x => by
    rw [mem_slitPlane_iff]; right; simp; intro h; exact hy (by linarith)
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun x : ℝ => log ((x : ℂ) + y₀ * I - p))
      (((x : ℂ) + y₀ * I - p)⁻¹) x := fun x _ => by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + y₀ * I - p) 1 x :=
      ((hasDerivAt_id x).ofReal_comp.add_const _).sub_const _
    have := h1.clog_real (hslit x)
    simpa [one_div] using this
  refine integral_eq_sub_of_hasDerivAt hd ?_
  refine ContinuousOn.intervalIntegrable ?_
  refine ContinuousOn.inv₀ (by fun_prop) fun x _ => slitPlane_ne_zero (hslit x)

/-- Vertical segment right of `p`: `i∫_c^d (x₀ + iy - p)⁻¹ dy = log(x₀+id-p) - log(x₀+ic-p)`. -/
lemma integral_vert_right {c d x₀ : ℝ} {p : ℂ} (hx : p.re < x₀) :
    I • ∫ y : ℝ in c..d, ((x₀ : ℂ) + y * I - p)⁻¹ =
      log (x₀ + d * I - p) - log (x₀ + c * I - p) := by
  have hslit : ∀ y : ℝ, (x₀ : ℂ) + y * I - p ∈ slitPlane := fun y => by
    rw [mem_slitPlane_iff]; left; simp; linarith
  have hd : ∀ y ∈ uIcc c d, HasDerivAt (fun y : ℝ => log ((x₀ : ℂ) + y * I - p))
      (I * ((x₀ : ℂ) + y * I - p)⁻¹) y := fun y _ => by
    have h1 : HasDerivAt (fun y : ℝ => (x₀ : ℂ) + y * I - p) I y := by
      have := ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x₀ : ℂ)
      simpa using this.sub_const p
    have := h1.clog_real (hslit y)
    simpa [div_eq_mul_inv] using this
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  refine integral_eq_sub_of_hasDerivAt hd ?_
  refine ContinuousOn.intervalIntegrable ?_
  exact continuousOn_const.mul
    (ContinuousOn.inv₀ (by fun_prop) fun y _ => slitPlane_ne_zero (hslit y))

/-- Vertical segment left of `p`. -/
lemma integral_vert_left {c d x₀ : ℝ} {p : ℂ} (hx : x₀ < p.re) :
    I • ∫ y : ℝ in c..d, ((x₀ : ℂ) + y * I - p)⁻¹ =
      log (-(x₀ + d * I - p)) - log (-(x₀ + c * I - p)) := by
  have hslit : ∀ y : ℝ, -((x₀ : ℂ) + y * I - p) ∈ slitPlane := fun y => by
    rw [mem_slitPlane_iff]; left; simp; linarith
  have hd : ∀ y ∈ uIcc c d, HasDerivAt (fun y : ℝ => log (-((x₀ : ℂ) + y * I - p)))
      (I * ((x₀ : ℂ) + y * I - p)⁻¹) y := fun y _ => by
    have h0 : HasDerivAt (fun y : ℝ => (x₀ : ℂ) + y * I - p) I y := by
      have := ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x₀ : ℂ)
      simpa using this.sub_const p
    have h1 : HasDerivAt (fun y : ℝ => -((x₀ : ℂ) + y * I - p)) (-I) y := h0.neg
    have h2 := h1.clog_real (hslit y)
    have hne : (x₀ : ℂ) + y * I - p ≠ 0 := fun h => by
      have := hslit y; rw [h, neg_zero] at this; exact slitPlane_ne_zero this rfl
    convert h2 using 1
    field_simp
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  refine integral_eq_sub_of_hasDerivAt hd ?_
  refine ContinuousOn.intervalIntegrable ?_
  refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun y _ h => ?_)
  have := hslit y; rw [h, neg_zero] at this; exact slitPlane_ne_zero this rfl

theorem rectInt_inv {z w p : ℂ} (h1 : z.re < p.re) (h2 : p.re < w.re) (h3 : z.im < p.im)
    (h4 : p.im < w.im) : rectInt (fun u => (u - p)⁻¹) z w = 2 * Real.pi * I := by
  unfold rectInt
  rw [integral_horiz h3.ne, integral_horiz h4.ne', integral_vert_right h2, integral_vert_left h1]
  have e1 := log_sub_log_neg_of_im_pos (u := (z.re : ℂ) + w.im * I - p) (by simp; linarith)
  have e2 := log_neg_sub_log_of_im_neg (u := (z.re : ℂ) + z.im * I - p) (by simp; linarith)
  linear_combination e1 + e2

/-- The closed rectangle. -/
def Rct (z w : ℂ) : Set ℂ := uIcc z.re w.re ×ℂ uIcc z.im w.im

lemma segH_mem {z w : ℂ} {x : ℝ} (hx : x ∈ uIcc z.re w.re) {y : ℝ} (hy : y = z.im ∨ y = w.im) :
    (x : ℂ) + y * I ∈ Rct z w := by
  refine ⟨by simpa using hx, ?_⟩
  simp only [mem_preimage, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
    zero_add, add_zero]
  rcases hy with rfl | rfl
  · exact left_mem_uIcc
  · exact right_mem_uIcc

lemma segV_mem {z w : ℂ} {y : ℝ} (hy : y ∈ uIcc z.im w.im) {x : ℝ} (hx : x = z.re ∨ x = w.re) :
    (x : ℂ) + y * I ∈ Rct z w := by
  refine ⟨?_, by simpa using hy⟩
  simp only [mem_preimage, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
    sub_self, add_zero]
  rcases hx with rfl | rfl
  · exact left_mem_uIcc
  · exact right_mem_uIcc

/-- Linearity of `rectInt` for functions continuous on the rectangle minus an interior point. -/
lemma rectInt_add {f g₁ g₂ : ℂ → ℂ} {z w p : ℂ} (h3 : z.im < p.im) (h4 : p.im < w.im)
    (h1 : z.re < p.re) (h2 : p.re < w.re)
    (hg₁ : ContinuousOn g₁ (Rct z w \ {p})) (hg₂ : ContinuousOn g₂ (Rct z w \ {p}))
    (hf : ∀ u ∈ Rct z w, u ≠ p → f u = g₁ u + g₂ u) :
    rectInt f z w = rectInt g₁ z w + rectInt g₂ z w := by
  have hH : ∀ {g : ℂ → ℂ}, ContinuousOn g (Rct z w \ {p}) → ∀ y, (y = z.im ∨ y = w.im) →
      IntervalIntegrable (fun x : ℝ => g (x + y * I)) volume z.re w.re := by
    intro g hg y hy
    refine ContinuousOn.intervalIntegrable ?_
    refine hg.comp (by fun_prop) fun x hx => ⟨segH_mem hx hy, fun h => ?_⟩
    have := congrArg Complex.im h; simp at this
    rcases hy with rfl | rfl <;> linarith
  have hV : ∀ {g : ℂ → ℂ}, ContinuousOn g (Rct z w \ {p}) → ∀ x, (x = z.re ∨ x = w.re) →
      IntervalIntegrable (fun y : ℝ => g (x + y * I)) volume z.im w.im := by
    intro g hg x hx
    refine ContinuousOn.intervalIntegrable ?_
    refine hg.comp (by fun_prop) fun y hy => ⟨segV_mem hy hx, fun h => ?_⟩
    have := congrArg Complex.re h; simp at this
    rcases hx with rfl | rfl <;> linarith
  have eH : ∀ y, (y = z.im ∨ y = w.im) → ∫ x : ℝ in z.re..w.re, f (x + y * I) =
      (∫ x : ℝ in z.re..w.re, g₁ (x + y * I)) + ∫ x : ℝ in z.re..w.re, g₂ (x + y * I) := by
    intro y hy
    rw [← intervalIntegral.integral_add (hH hg₁ y hy) (hH hg₂ y hy)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    refine hf _ (segH_mem hx hy) fun h => ?_
    have := congrArg Complex.im h; simp at this
    rcases hy with rfl | rfl <;> linarith
  have eV : ∀ x, (x = z.re ∨ x = w.re) → ∫ y : ℝ in z.im..w.im, f (x + y * I) =
      (∫ y : ℝ in z.im..w.im, g₁ (x + y * I)) + ∫ y : ℝ in z.im..w.im, g₂ (x + y * I) := by
    intro x hx
    rw [← intervalIntegral.integral_add (hV hg₁ x hx) (hV hg₂ x hx)]
    refine intervalIntegral.integral_congr fun y hy => ?_
    refine hf _ (segV_mem hy hx) fun h => ?_
    have := congrArg Complex.re h; simp at this
    rcases hx with rfl | rfl <;> linarith
  unfold rectInt
  rw [eH _ (Or.inl rfl), eH _ (Or.inr rfl), eV _ (Or.inl rfl), eV _ (Or.inr rfl)]
  simp only [smul_eq_mul]; ring

lemma rct_mem_nhds {z w p : ℂ} (h1 : z.re < p.re) (h2 : p.re < w.re) (h3 : z.im < p.im)
    (h4 : p.im < w.im) : Rct z w ∈ nhds p := by
  have ho : IsOpen (Ioo z.re w.re ×ℂ Ioo z.im w.im) := isOpen_Ioo.reProdIm isOpen_Ioo
  refine Filter.mem_of_superset (ho.mem_nhds ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩) ?_
  intro u hu
  refine ⟨?_, ?_⟩
  · show u.re ∈ uIcc z.re w.re
    rw [uIcc_of_le (show z.re ≤ w.re by linarith)]; exact Ioo_subset_Icc_self hu.1
  · show u.im ∈ uIcc z.im w.im
    rw [uIcc_of_le (show z.im ≤ w.im by linarith)]; exact Ioo_subset_Icc_self hu.2

/-- **Simple-pole residue formula** on a rectangle. -/
theorem rectInt_pole {h : ℂ → ℂ} {z w p : ℂ} (h1 : z.re < p.re) (h2 : p.re < w.re)
    (h3 : z.im < p.im) (h4 : p.im < w.im) (hh : DifferentiableOn ℂ h (Rct z w)) :
    rectInt (fun u => h u / (u - p)) z w = 2 * Real.pi * I * h p := by
  have hN := rct_mem_nhds h1 h2 h3 h4
  have hd : DifferentiableOn ℂ (dslope h p) (Rct z w) := (Complex.differentiableOn_dslope hN).2 hh
  have hc : ContinuousOn (fun u => h p * (u - p)⁻¹) (Rct z w \ {p}) :=
    continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun u hu => sub_ne_zero.2 hu.2)
  rw [rectInt_add (g₁ := dslope h p) (g₂ := fun u => h p * (u - p)⁻¹) h3 h4 h1 h2
    (hd.continuousOn.mono diff_subset) hc]
  · have h0 : rectInt (dslope h p) z w = 0 :=
      integral_boundary_rect_eq_zero_of_differentiableOn (dslope h p) z w hd
    have hinv := rectInt_inv h1 h2 h3 h4
    have hlin : rectInt (fun u => h p * (u - p)⁻¹) z w =
        h p * rectInt (fun u => (u - p)⁻¹) z w := by
      unfold rectInt
      simp only [intervalIntegral.integral_const_mul, smul_eq_mul]; ring
    rw [h0, hlin, hinv]; ring
  · intro u _ hu
    rw [dslope_of_ne _ hu, slope_def_field]
    field_simp [sub_ne_zero.2 hu]
    ring

end InverseProblemsLean.Hankel
