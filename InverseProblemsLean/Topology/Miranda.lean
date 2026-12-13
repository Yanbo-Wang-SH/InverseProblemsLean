import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-! # The Poincaré–Miranda theorem in two dimensions

Proof by the winding number: the angle of `(V,U)` along the boundary of the rectangle has
winding number `0` (contract the loop inside the rectangle) and `1` (straight-line homotopy to
the angle of the boundary point itself, using the sign conditions). Both facts are read off
from lifts to `ℝ` via the homotopy lifting property of `ℝ → Real.Angle`. -/

open Complex Set unitInterval

namespace InverseProblemsLean.Miranda

/-- `ℝ → Real.Angle` is a covering map. -/
lemma cov : IsCoveringMap (fun r : ℝ => (r : Real.Angle)) :=
  AddCircle.isCoveringMap_coe (2 * Real.pi)

/-- A continuous function on `I` with values in `2πℤ` is constant. -/
lemma const_of_two_pi_int {g : I → ℝ} (hg : Continuous g)
    (hint : ∀ s, ∃ n : ℤ, g s = 2 * Real.pi * n) (a b : I) : g a = g b := by
  obtain ⟨na, ha⟩ := hint a
  obtain ⟨nb, hb⟩ := hint b
  have hpi := Real.pi_pos
  by_contra hne
  have hn : na ≠ nb := fun h => hne (by rw [ha, hb, h])
  have key : ∀ a b : I, ∀ na nb : ℤ, g a = 2 * Real.pi * na → g b = 2 * Real.pi * nb →
      na < nb → False := by
    intro a b na nb ha hb hlt
    have hv : 2 * Real.pi * (na + 1 / 2 : ℝ) ∈ Icc (g a) (g b) := by
      rw [ha, hb]
      have : (na : ℝ) + 1 ≤ nb := by exact_mod_cast hlt
      constructor <;> nlinarith
    obtain ⟨s, hs⟩ := intermediate_value_univ a b hg hv
    obtain ⟨m, hm⟩ := hint s
    rw [hm] at hs
    have h2 : (2 * m : ℝ) = 2 * na + 1 := by
      have := mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) hs
      linarith
    have h3 : (2 * m : ℤ) = 2 * na + 1 := by exact_mod_cast h2
    omega
  rcases lt_or_gt_of_ne hn with h | h
  · exact key a b na nb ha hb h
  · exact key b a nb na hb ha h

lemma angle_eq_int {x y : ℝ} (h : (x : Real.Angle) = y) : ∃ n : ℤ, x - y = 2 * Real.pi * n :=
  Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h

/-- **Homotopy invariance of the winding number.** -/
theorem winding_eq (H : C(I × I, Real.Angle)) (hloop : ∀ s, H (s, 0) = H (s, 1))
    {Γ₀ Γ₁ : I → ℝ} (h0c : Continuous Γ₀) (h1c : Continuous Γ₁)
    (h0 : ∀ t, (Γ₀ t : Real.Angle) = H (0, t)) (h1 : ∀ t, (Γ₁ t : Real.Angle) = H (1, t)) :
    Γ₀ 1 - Γ₀ 0 = Γ₁ 1 - Γ₁ 0 := by
  let f : C(I, ℝ) := ⟨Γ₀, h0c⟩
  have H_0 : ∀ a, H (0, a) = (f a : Real.Angle) := fun a => (h0 a).symm
  let L := cov.liftHomotopy H f H_0
  have hL : ∀ st, (L st : Real.Angle) = H st := fun st =>
    congr_fun (cov.liftHomotopy_lifts H f H_0) st
  have hL0 : ∀ a, L (0, a) = Γ₀ a := fun a => cov.liftHomotopy_zero H f H_0 a
  -- the winding of the rows is constant
  have hw := const_of_two_pi_int (g := fun s => L (s, 1) - L (s, 0)) (by fun_prop)
    (fun s => angle_eq_int (by rw [hL, hL, hloop])) 0 1
  -- the last row of `L` and `Γ₁` differ by a constant
  have hd := const_of_two_pi_int (g := fun t => L (1, t) - Γ₁ t) (by fun_prop)
    (fun t => angle_eq_int (by rw [hL, h1])) 0 1
  simp only [hL0] at hw
  linarith

/-- `max(|cos 2πt|, |sin 2πt|) > 0`. -/
lemma max_pos (t : ℝ) :
    0 < max |Real.cos (2 * Real.pi * t)| |Real.sin (2 * Real.pi * t)| := by
  by_contra h
  push_neg at h
  have h1 : |Real.cos (2 * Real.pi * t)| = 0 := le_antisymm ((le_max_left _ _).trans h) (abs_nonneg _)
  have h2 : |Real.sin (2 * Real.pi * t)| = 0 := le_antisymm ((le_max_right _ _).trans h) (abs_nonneg _)
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [abs_eq_zero] at h1 h2
  rw [h1, h2] at this; norm_num at this

/-- **Poincaré–Miranda theorem** (two dimensions). -/
theorem poincare_miranda {p₁ p₂ q₁ q₂ : ℝ} (hp : p₁ < p₂) (hq : q₁ < q₂) {U V : ℝ → ℝ → ℝ}
    (hU : ContinuousOn (fun x : ℝ × ℝ => U x.1 x.2) (Icc p₁ p₂ ×ˢ Icc q₁ q₂))
    (hV : ContinuousOn (fun x : ℝ × ℝ => V x.1 x.2) (Icc p₁ p₂ ×ˢ Icc q₁ q₂))
    (hU₁ : ∀ x ∈ Icc p₁ p₂, U x q₁ < 0) (hU₂ : ∀ x ∈ Icc p₁ p₂, 0 < U x q₂)
    (hV₁ : ∀ y ∈ Icc q₁ q₂, V p₁ y < 0) (hV₂ : ∀ y ∈ Icc q₁ q₂, 0 < V p₂ y) :
    ∃ x ∈ Icc p₁ p₂, ∃ y ∈ Icc q₁ q₂, U x y = 0 ∧ V x y = 0 := by
  by_contra hcon
  push_neg at hcon
  set R := Icc p₁ p₂ ×ˢ Icc q₁ q₂
  set F : ℝ × ℝ → ℂ := fun x => (V x.1 x.2 : ℂ) + (U x.1 x.2 : ℂ) * Complex.I with hFdef
  have hFre : ∀ x, (F x).re = V x.1 x.2 := fun x => by simp [F]
  have hFim : ∀ x, (F x).im = U x.1 x.2 := fun x => by simp [F]
  have hF : ContinuousOn F R :=
    (continuous_ofReal.comp_continuousOn hV).add
      ((continuous_ofReal.comp_continuousOn hU).mul continuousOn_const)
  have hFne : ∀ x ∈ R, F x ≠ 0 := fun x hx h => by
    have h1 := hFre x; have h2 := hFim x
    rw [h, zero_re] at h1; rw [h, zero_im] at h2
    exact hcon x.1 hx.1 x.2 hx.2 h2.symm h1.symm
  set cx := (p₁ + p₂) / 2
  set cy := (q₁ + q₂) / 2
  set a := (p₂ - p₁) / 2
  set b := (q₂ - q₁) / 2
  have ha : 0 < a := by simp only [a]; linarith
  have hb : 0 < b := by simp only [b]; linarith
  set c : ℝ → ℝ := fun t => Real.cos (2 * Real.pi * t)
  set sn : ℝ → ℝ := fun t => Real.sin (2 * Real.pi * t)
  set m : ℝ → ℝ := fun t => max |c t| |sn t|
  have hm : ∀ t, 0 < m t := max_pos
  have hmc : Continuous m := by simp only [m, c, sn]; fun_prop
  have hX : ∀ t, |c t / m t| ≤ 1 := fun t => by
    rw [abs_div, abs_of_pos (hm t), div_le_one (hm t)]; exact le_max_left _ _
  have hY : ∀ t, |sn t / m t| ≤ 1 := fun t => by
    rw [abs_div, abs_of_pos (hm t), div_le_one (hm t)]; exact le_max_right _ _
  set P : ℝ → ℝ → ℝ × ℝ := fun s t => (cx + a * (s * (c t / m t)), cy + b * (s * (sn t / m t)))
  have h1 : Continuous fun t : ℝ => c t / m t :=
    Continuous.div (by show Continuous fun t : ℝ => Real.cos (2 * Real.pi * t); fun_prop) hmc
      fun t => (hm t).ne'
  have h2 : Continuous fun t : ℝ => sn t / m t :=
    Continuous.div (by show Continuous fun t : ℝ => Real.sin (2 * Real.pi * t); fun_prop) hmc
      fun t => (hm t).ne'
  have hPc : Continuous fun st : I × I => P st.1 st.2 := by
    have hs : Continuous fun st : I × I => (st.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have ht : Continuous fun st : I × I => (st.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    exact (continuous_const.add (continuous_const.mul (hs.mul (h1.comp ht)))).prodMk
      (continuous_const.add (continuous_const.mul (hs.mul (h2.comp ht))))
  have hPR : ∀ s : I, ∀ t : ℝ, P s t ∈ R := fun s t => by
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hx : |(s : ℝ) * (c t / m t)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hs0]; nlinarith [hX t, abs_nonneg (c t / m t)]
    have hy : |(s : ℝ) * (sn t / m t)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hs0]; nlinarith [hY t, abs_nonneg (sn t / m t)]
    have hx' := abs_le.1 hx; have hy' := abs_le.1 hy
    have k1 := mul_le_mul_of_nonneg_left hx'.1 ha.le
    have k2 := mul_le_mul_of_nonneg_left hx'.2 ha.le
    have k3 := mul_le_mul_of_nonneg_left hy'.1 hb.le
    have k4 := mul_le_mul_of_nonneg_left hy'.2 hb.le
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [P, cx, cy, a, b] at k1 k2 k3 k4 ⊢ <;> linarith
  -- the boundary point at `s = 1`
  have hside : ∀ t : ℝ, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      (1 - s) * F (P 1 t) + s * ((c t : ℂ) + (sn t : ℂ) * Complex.I) ≠ 0 := by
    intro t s hs0 hs1 h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [add_re, mul_re, sub_re, one_re, ofReal_re, ofReal_im, sub_im, one_im, I_re,
      I_im, mul_zero, sub_zero, mul_one, zero_re, add_im, mul_im, zero_im, zero_mul, add_zero,
      zero_add, sub_self, hFre, hFim] at hre him
    have hPR1 : P 1 t ∈ R := by simpa using hPR 1 t
    have hmt := hm t
    rcases le_total |sn t| |c t| with hcs | hcs
    · have hmeq : m t = |c t| := max_eq_left hcs
      have hc0 : c t ≠ 0 := by
        intro h0; rw [hmeq, h0, abs_zero] at hmt; exact lt_irrefl _ hmt
      rcases lt_or_gt_of_ne hc0 with hneg | hpos
      · have hx : (P 1 t).1 = p₁ := by
          simp only [P, hmeq, abs_of_neg hneg, cx, a]; field_simp; ring
        have hv := hV₁ _ hPR1.2
        rw [← hx] at hv
        have key : ∀ A B : ℝ, A ≠ 0 → B ≠ 0 → (0 < A ↔ 0 < B) →
            (1 - s) * A + s * B ≠ 0 := by
          intro A B hA hB hAB h0
          rcases lt_or_gt_of_ne hA with hA' | hA'
          · have hB' : B < 0 := lt_of_le_of_ne (not_lt.1 fun h => absurd (hAB.2 h) (not_lt.2 hA'.le)) hB
            rcases eq_or_lt_of_le hs0 with h | h
            · subst h; simp at h0; exact hA h0
            · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 hA'.le)]
          · have hB' : 0 < B := hAB.1 hA'
            rcases eq_or_lt_of_le hs0 with h | h
            · subst h; simp at h0; exact hA h0
            · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hA'.le]
        refine key _ _ ?_ ?_ ?_ hre
        · intro h0; rw [h0] at hv; exact lt_irrefl _ hv
        · assumption
        · constructor <;> intro <;> linarith
      · have hx : (P 1 t).1 = p₂ := by
          simp only [P, hmeq, abs_of_pos hpos, cx, a]; field_simp; ring
        have hv := hV₂ _ hPR1.2
        rw [← hx] at hv
        have key : ∀ A B : ℝ, A ≠ 0 → B ≠ 0 → (0 < A ↔ 0 < B) →
            (1 - s) * A + s * B ≠ 0 := by
          intro A B hA hB hAB h0
          rcases lt_or_gt_of_ne hA with hA' | hA'
          · have hB' : B < 0 := lt_of_le_of_ne (not_lt.1 fun h => absurd (hAB.2 h) (not_lt.2 hA'.le)) hB
            rcases eq_or_lt_of_le hs0 with h | h
            · subst h; simp at h0; exact hA h0
            · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 hA'.le)]
          · have hB' : 0 < B := hAB.1 hA'
            rcases eq_or_lt_of_le hs0 with h | h
            · subst h; simp at h0; exact hA h0
            · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hA'.le]
        refine key _ _ ?_ ?_ ?_ hre
        · intro h0; rw [h0] at hv; exact lt_irrefl _ hv
        · assumption
        · constructor <;> intro <;> linarith
    · have hmeq : m t = |sn t| := max_eq_right hcs
      have hs0' : sn t ≠ 0 := by
        intro h0; rw [hmeq, h0, abs_zero] at hmt; exact lt_irrefl _ hmt
      rcases lt_or_gt_of_ne hs0' with hneg | hpos
      · have hy : (P 1 t).2 = q₁ := by
          simp only [P, hmeq, abs_of_neg hneg, cy, b]; field_simp; ring
        have hu := hU₁ _ hPR1.1
        rw [← hy] at hu
        have key : ∀ A B : ℝ, A ≠ 0 → B ≠ 0 → (0 < A ↔ 0 < B) →
            (1 - s) * A + s * B ≠ 0 := by
          intro A B hA hB hAB h0
          rcases lt_or_gt_of_ne hA with hA' | hA'
          · have hB' : B < 0 := lt_of_le_of_ne (not_lt.1 fun h => absurd (hAB.2 h) (not_lt.2 hA'.le)) hB
            rcases eq_or_lt_of_le hs0 with h | h
            · subst h; simp at h0; exact hA h0
            · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 hA'.le)]
          · have hB' : 0 < B := hAB.1 hA'
            rcases eq_or_lt_of_le hs0 with h | h
            · subst h; simp at h0; exact hA h0
            · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hA'.le]
        refine key _ _ ?_ ?_ ?_ him
        · intro h0; rw [h0] at hu; exact lt_irrefl _ hu
        · assumption
        · constructor <;> intro <;> linarith
      · have hy : (P 1 t).2 = q₂ := by
          simp only [P, hmeq, abs_of_pos hpos, cy, b]; field_simp; ring
        have hu := hU₂ _ hPR1.1
        rw [← hy] at hu
        have key : ∀ A B : ℝ, A ≠ 0 → B ≠ 0 → (0 < A ↔ 0 < B) →
            (1 - s) * A + s * B ≠ 0 := by
          intro A B hA hB hAB h0
          rcases lt_or_gt_of_ne hA with hA' | hA'
          · have hB' : B < 0 := lt_of_le_of_ne (not_lt.1 fun h => absurd (hAB.2 h) (not_lt.2 hA'.le)) hB
            rcases eq_or_lt_of_le hs0 with h | h
            · subst h; simp at h0; exact hA h0
            · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 hA'.le)]
          · have hB' : 0 < B := hAB.1 hA'
            rcases eq_or_lt_of_le hs0 with h | h
            · subst h; simp at h0; exact hA h0
            · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hA'.le]
        refine key _ _ ?_ ?_ ?_ him
        · intro h0; rw [h0] at hu; exact lt_irrefl _ hu
        · assumption
        · constructor <;> intro <;> linarith
  -- the two homotopies
  have hφ1 : Continuous fun st : I × I => F (P st.1 st.2) :=
    hF.comp_continuous hPc fun st => hPR st.1 st.2
  have hP1 : Continuous fun t : I => P 1 t := by
    exact (continuous_const.add (continuous_const.mul (continuous_const.mul
      (h1.comp continuous_subtype_val)))).prodMk
      (continuous_const.add (continuous_const.mul (continuous_const.mul
      (h2.comp continuous_subtype_val))))
  have hφ2 : Continuous fun st : I × I =>
      (1 - (st.1 : ℝ)) * F (P 1 st.2) + (st.1 : ℝ) * ((c st.2 : ℂ) + (sn st.2 : ℂ) * Complex.I) := by
    have hs : Continuous fun st : I × I => (st.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have ht : Continuous fun st : I × I => (st.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    have hFP : Continuous fun st : I × I => F (P 1 st.2) :=
      (hF.comp_continuous hP1 fun t => by simpa using hPR 1 t).comp continuous_snd
    have hcs : Continuous fun st : I × I => ((c st.2 : ℂ) + (sn st.2 : ℂ) * Complex.I) := by
      have h1 : Continuous fun t : ℝ => c t := by
        show Continuous fun t : ℝ => Real.cos (2 * Real.pi * t); fun_prop
      have h2 : Continuous fun t : ℝ => sn t := by
        show Continuous fun t : ℝ => Real.sin (2 * Real.pi * t); fun_prop
      exact (continuous_ofReal.comp (h1.comp ht)).add
        ((continuous_ofReal.comp (h2.comp ht)).mul continuous_const)
    exact ((continuous_const.sub (continuous_ofReal.comp hs)).mul hFP).add
      ((continuous_ofReal.comp hs).mul hcs)
  have hne1 : ∀ st : I × I, F (P st.1 st.2) ≠ 0 := fun st => hFne _ (hPR _ _)
  have hne2 : ∀ st : I × I,
      (1 - (st.1 : ℝ)) * F (P 1 st.2) + (st.1 : ℝ) * ((c st.2 : ℂ) + (sn st.2 : ℂ) * Complex.I) ≠ 0 :=
    fun st => hside st.2 st.1 st.1.2.1 st.1.2.2
  let H1 : C(I × I, Real.Angle) := ⟨fun st => ((arg (F (P st.1 st.2)) : ℝ) : Real.Angle),
    continuous_iff_continuousAt.2 fun st =>
      ContinuousAt.comp (f := fun st : I × I => F (P st.1 st.2))
        (continuousAt_arg_coe_angle (hne1 st)) hφ1.continuousAt⟩
  let H2 : C(I × I, Real.Angle) := ⟨fun st => ((arg ((1 - (st.1 : ℝ)) * F (P 1 st.2) +
      (st.1 : ℝ) * ((c st.2 : ℂ) + (sn st.2 : ℂ) * Complex.I)) : ℝ) : Real.Angle),
    continuous_iff_continuousAt.2 fun st =>
      ContinuousAt.comp (f := fun st : I × I => (1 - (st.1 : ℝ)) * F (P 1 st.2) +
        (st.1 : ℝ) * ((c st.2 : ℂ) + (sn st.2 : ℂ) * Complex.I))
        (continuousAt_arg_coe_angle (hne2 st)) hφ2.continuousAt⟩
  have hc01 : c 1 = c 0 := by
    simp only [c, mul_one, mul_zero, Real.cos_zero, Real.cos_two_pi]
  have hs01 : sn 1 = sn 0 := by
    simp only [sn, mul_one, mul_zero, Real.sin_zero, Real.sin_two_pi]
  have hm01 : m 1 = m 0 := by simp only [m, hc01, hs01]
  have hloop1 : ∀ s, H1 (s, 0) = H1 (s, 1) := fun s => by
    show ((arg (F (P s ((0 : I) : ℝ))) : ℝ) : Real.Angle) = ((arg (F (P s ((1 : I) : ℝ))) : ℝ) : Real.Angle)
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, P, hc01, hs01, hm01]
  have hloop2 : ∀ s, H2 (s, 0) = H2 (s, 1) := fun s => by
    show ((arg ((1 - (s : ℝ)) * F (P 1 ((0 : I) : ℝ)) + (s : ℝ) * ((c ((0 : I) : ℝ) : ℂ) +
      (sn ((0 : I) : ℝ) : ℂ) * Complex.I)) : ℝ) : Real.Angle) =
      ((arg ((1 - (s : ℝ)) * F (P 1 ((1 : I) : ℝ)) + (s : ℝ) * ((c ((1 : I) : ℝ) : ℂ) +
      (sn ((1 : I) : ℝ) : ℂ) * Complex.I)) : ℝ) : Real.Angle)
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, P, hc01, hs01, hm01]
  -- the lift of the middle loop
  let γ : C(I, Real.Angle) := ⟨fun t => H1 (1, t), H1.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  obtain ⟨Λ, hΛ, -⟩ := cov.exists_path_lifts γ (arg (F (P 1 0))) (by
    show ((arg (F (P ((1 : I) : ℝ) ((0 : I) : ℝ))) : ℝ) : Real.Angle) = _
    simp)
  have hΛt : ∀ t, ((Λ t : ℝ) : Real.Angle) = γ t := fun t => congr_fun hΛ t
  -- first homotopy: winding number 0
  have w1 := winding_eq H1 hloop1 (Γ₀ := fun _ => arg (F (cx, cy))) (Γ₁ := Λ)
    continuous_const Λ.continuous (fun t => by
      show _ = ((arg (F (P ((0 : I) : ℝ) t)) : ℝ) : Real.Angle)
      simp [P]) (fun t => hΛt t)
  -- second homotopy: winding number 1
  have w2 := winding_eq H2 hloop2 (Γ₀ := Λ) (Γ₁ := fun t => 2 * Real.pi * t)
    Λ.continuous (by fun_prop) (fun t => by
      rw [hΛt t]
      show ((arg (F (P ((1 : I) : ℝ) t)) : ℝ) : Real.Angle) =
        ((arg ((1 - ((0 : I) : ℝ)) * F (P 1 t) + ((0 : I) : ℝ) * ((c t : ℂ) +
          (sn t : ℂ) * Complex.I)) : ℝ) : Real.Angle)
      simp) (fun t => by
      show _ = ((arg ((1 - ((1 : I) : ℝ)) * F (P 1 t) + ((1 : I) : ℝ) * ((c t : ℂ) +
          (sn t : ℂ) * Complex.I)) : ℝ) : Real.Angle)
      simp only [Set.Icc.coe_one, sub_self, ofReal_zero, zero_mul, zero_add, ofReal_one, one_mul]
      have := arg_cos_add_sin_mul_I_coe_angle ((2 * Real.pi * t : ℝ) : Real.Angle)
      rw [Real.Angle.cos_coe, Real.Angle.sin_coe] at this
      exact this.symm)
  simp only [sub_self, Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero, sub_zero] at w1 w2
  have := Real.pi_pos
  linarith

end InverseProblemsLean.Miranda
