import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The two-constants theorem in a strip

Let `Ξ` be holomorphic and bounded by `B` in `{|Im z| < Θ}`, with `|Ξ| ≤ ε₁ ≤ B` on `[a-ℓ, a]`.
Then for real `x ≥ a`, `|Ξ(x)| ≤ B (ε₁/B)^{h₀(x)}`, `h₀(x) = (𝔟/π) e^{-π(x-a)/(2Θ)}`,
`𝔟 = (1 - e^{-πℓ/Θ})^{1/2}`.

Proof: the explicit conformal chain `s ↦ q = e^{iπs} ↦ X = -i b (1+q)/(1-q) ↦
z = a + (Θ'/π)(log(X+i) + log(X-i))` maps the strip `0 < Re s < 1` into the slit strip, the line
`Re s = 1` onto the segment and `Re s = 0` into the closed strip; Hadamard's three-lines theorem
(applied to `Ξ(z(s))^n g(s)`, `g` killing the three bad boundary points, and `n → ∞`) gives the
harmonic-measure bound, and `arctan u ≥ sin(arctan u)` gives `h₀`. -/

open Complex Set Filter Topology Complex.HadamardThreeLines

namespace InverseProblemsLean.TwoConst

noncomputable def qf (s : ℂ) : ℂ := cexp (Real.pi * I * s)

noncomputable def Xf (b : ℝ) (s : ℂ) : ℂ := -(I * b) * ((1 + qf s) / (1 - qf s))

noncomputable def Lf (X : ℂ) : ℂ := log (X + I) + log (X - I)

noncomputable def zf (Θ a b : ℝ) (s : ℂ) : ℂ := a + (Θ / Real.pi : ℝ) * Lf (Xf b s)

lemma qf_im (s : ℂ) : (qf s).im = Real.exp (-(Real.pi * s.im)) * Real.sin (Real.pi * s.re) := by
  unfold qf
  have hr : ((Real.pi : ℂ) * I * s).re = -(Real.pi * s.im) := by simp
  have hi : ((Real.pi : ℂ) * I * s).im = Real.pi * s.re := by simp
  rw [exp_im, hr, hi]

lemma qf_im_nonneg {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1) : 0 ≤ (qf s).im := by
  rw [qf_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by nlinarith [Real.pi_pos]))

lemma qf_im_pos {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : 0 < (qf s).im := by
  rw [qf_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Real.pi_pos]))

lemma div_im_aux (q : ℂ) : ((1 + q) / (1 - q)).im = 2 * q.im / normSq (1 - q) := by
  rw [div_im]
  simp only [add_im, one_im, zero_add, sub_re, one_re, add_re, sub_im, zero_sub]
  ring

lemma Xf_re (b : ℝ) (s : ℂ) : (Xf b s).re = b * (2 * (qf s).im / normSq (1 - qf s)) := by
  unfold Xf
  rw [← div_im_aux]
  simp [mul_re, mul_im]

lemma Xf_re_nonneg {b : ℝ} (hb : 0 ≤ b) {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1) :
    0 ≤ (Xf b s).re := by
  rw [Xf_re]
  exact mul_nonneg hb (div_nonneg (by linarith [qf_im_nonneg h0 h1]) (normSq_nonneg _))

lemma qf_ne_one {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : qf s ≠ 1 := by
  intro h
  have := qf_im_pos h0 h1
  rw [h, one_im] at this; linarith

lemma Xf_re_pos {b : ℝ} (hb : 0 < b) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    0 < (Xf b s).re := by
  rw [Xf_re]
  have hq := qf_im_pos h0 h1
  have hn : 0 < normSq (1 - qf s) := normSq_pos.2 (sub_ne_zero.2 (qf_ne_one h0 h1).symm)
  positivity

/-- slit-plane membership of `X ± i` -/
lemma add_I_mem {X : ℂ} (hX : 0 ≤ X.re) (hne : X ≠ -I) : X + I ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hX.lt_or_eq with h | h
  · left; simpa using h
  · right
    intro him
    apply hne
    apply Complex.ext <;> simp at * <;> linarith

lemma sub_I_mem {X : ℂ} (hX : 0 ≤ X.re) (hne : X ≠ I) : X - I ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hX.lt_or_eq with h | h
  · left; simpa using h
  · right
    intro him
    apply hne
    apply Complex.ext <;> simp at * <;> linarith

lemma abs_Lf_im_le {X : ℂ} (hX : 0 ≤ X.re) : |(Lf X).im| ≤ Real.pi := by
  unfold Lf
  rw [add_im, log_im, log_im]
  have h1 := abs_arg_le_pi_div_two_iff.2 (show 0 ≤ (X + I).re by simpa using hX)
  have h2 := abs_arg_le_pi_div_two_iff.2 (show 0 ≤ (X - I).re by simpa using hX)
  calc |arg (X + I) + arg (X - I)| ≤ |arg (X + I)| + |arg (X - I)| := abs_add_le _ _
    _ ≤ Real.pi / 2 + Real.pi / 2 := add_le_add h1 h2
    _ = Real.pi := by ring

lemma abs_Lf_im_lt {X : ℂ} (hX : 0 < X.re) : |(Lf X).im| < Real.pi := by
  unfold Lf
  rw [add_im, log_im, log_im]
  have h1 := abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (X + I).re by simpa using hX))
  have h2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (X - I).re by simpa using hX))
  calc |arg (X + I) + arg (X - I)| ≤ |arg (X + I)| + |arg (X - I)| := abs_add_le _ _
    _ < Real.pi / 2 + Real.pi / 2 := add_lt_add h1 h2
    _ = Real.pi := by ring

lemma zf_im (Θ a b : ℝ) (s : ℂ) : (zf Θ a b s).im = Θ / Real.pi * (Lf (Xf b s)).im := by
  unfold zf; simp

lemma zf_re (Θ a b : ℝ) (s : ℂ) : (zf Θ a b s).re = a + Θ / Real.pi * (Lf (Xf b s)).re := by
  unfold zf; simp

lemma abs_zf_im_le {Θ : ℝ} (hΘ : 0 ≤ Θ) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) {s : ℂ}
    (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1) : |(zf Θ a b s).im| ≤ Θ := by
  rw [zf_im, abs_mul, abs_of_nonneg (by positivity)]
  have := abs_Lf_im_le (Xf_re_nonneg hb h0 h1)
  calc Θ / Real.pi * |(Lf (Xf b s)).im| ≤ Θ / Real.pi * Real.pi :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = Θ := by field_simp

lemma qf_re (s : ℂ) : (qf s).re = Real.exp (-(Real.pi * s.im)) * Real.cos (Real.pi * s.re) := by
  unfold qf
  have hr : ((Real.pi : ℂ) * I * s).re = -(Real.pi * s.im) := by simp
  have hi : ((Real.pi : ℂ) * I * s).im = Real.pi * s.re := by simp
  rw [exp_re, hr, hi]

/-- `Lf (i y) = log(1 - y²)` for `|y| < 1`. -/
lemma Lf_I_mul {y : ℝ} (hy1 : -1 < y) (hy2 : y < 1) :
    Lf (I * y) = ((Real.log (1 - y ^ 2) : ℝ) : ℂ) := by
  unfold Lf
  have e1 : I * y + I = ((1 + y : ℝ) : ℂ) * I := by push_cast; ring
  have e2 : I * y - I = ((1 - y : ℝ) : ℂ) * (-I) := by push_cast; ring
  rw [e1, e2]
  apply Complex.ext
  · rw [add_re, log_re, log_re, norm_mul, norm_mul, norm_I, norm_neg, norm_I, mul_one, mul_one,
      norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith),
      abs_of_pos (by linarith), ← Real.log_mul (by linarith) (by linarith), ofReal_re]
    congr 1; ring
  · rw [add_im, log_im, log_im, arg_ofReal_mul (by linarith), arg_ofReal_mul (by linarith), arg_I,
      arg_neg_I, ofReal_im]; ring

/-- **Segment**: the line `Re s = 1` is mapped into `[a - ℓ, a]`. -/
lemma zf_re_one {Θ a b ℓ : ℝ} (hΘ : 0 < Θ) (hb0 : 0 ≤ b)
    (hb : b ^ 2 = 1 - Real.exp (-(Real.pi * ℓ / Θ))) {s : ℂ} (hs : s.re = 1) :
    ∃ x ∈ Icc (a - ℓ) a, zf Θ a b s = x := by
  have hpi := Real.pi_pos
  set r := Real.exp (-(Real.pi * s.im))
  have hr : 0 < r := Real.exp_pos _
  have hq : qf s = -(r : ℂ) := by
    apply Complex.ext
    · rw [qf_re, hs, mul_one, Real.cos_pi, neg_re, ofReal_re]; ring
    · rw [qf_im, hs, mul_one, Real.sin_pi]; simp
  set ρ := (1 - r) / (1 + r)
  have hρ1 : -1 < ρ := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hρ2 : ρ < 1 := by rw [div_lt_iff₀ (by linarith)]; linarith
  set y := -(b * ρ)
  have hX : Xf b s = I * y := by
    unfold Xf; rw [hq]; simp only [y, ρ]; push_cast
    field_simp
    ring
  have hb1 : b ^ 2 < 1 := by rw [hb]; linarith [Real.exp_pos (-(Real.pi * ℓ / Θ))]
  have hy2 : y ^ 2 ≤ b ^ 2 := by
    simp only [y]; rw [neg_sq, mul_pow]
    have : ρ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg b]
  have hyb : y ^ 2 < 1 := lt_of_le_of_lt hy2 hb1
  have hy1 : -1 < y := by nlinarith
  have hy1' : y < 1 := by nlinarith
  refine ⟨a + Θ / Real.pi * Real.log (1 - y ^ 2), ⟨?_, ?_⟩, ?_⟩
  · have hlog : Real.log (1 - b ^ 2) ≤ Real.log (1 - y ^ 2) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [hb, show 1 - (1 - Real.exp (-(Real.pi * ℓ / Θ))) = Real.exp (-(Real.pi * ℓ / Θ)) by ring,
      Real.log_exp] at hlog
    have : Θ / Real.pi * (-(Real.pi * ℓ / Θ)) = -ℓ := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ Θ / Real.pi by positivity)]
  · have : Real.log (1 - y ^ 2) ≤ 0 := Real.log_nonpos (by linarith) (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ Θ / Real.pi by positivity)]
  · unfold zf; rw [hX, Lf_I_mul hy1 hy1']; push_cast; ring

/-- `Lf X = log(1 + X²)` for real `X`. -/
lemma Lf_ofReal (X : ℝ) : Lf X = ((Real.log (1 + X ^ 2) : ℝ) : ℂ) := by
  unfold Lf
  have hc : (X : ℂ) - I = (starRingEnd ℂ) ((X : ℂ) + I) := by simp [conj_ofReal]; ring
  have hpi : arg ((X : ℂ) + I) ≠ Real.pi := by
    rw [Ne, arg_eq_pi_iff]; simp
  have hsq : ‖(X : ℂ) + I‖ ^ 2 = 1 + X ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; simp; ring
  apply Complex.ext
  · rw [add_re, log_re, log_re, hc, Complex.norm_conj, ofReal_re, ← hsq, Real.log_pow]
    push_cast; ring
  · rw [add_im, log_im, log_im, hc, arg_conj, if_neg hpi, ofReal_im]; ring

/-- The real point `t₀ = (2/π) arctan(b/X₀)` is mapped to `X₀`. -/
lemma Xf_target {b X0 : ℝ} (hb : 0 < b) (hX : 0 < X0) :
    Xf b (((2 / Real.pi) * Real.arctan (b / X0) : ℝ) : ℂ) = X0 := by
  have hpi := Real.pi_pos
  set φ := Real.arctan (b / X0)
  set c := Real.cos φ
  set sn := Real.sin φ
  have hc : 0 < c := Real.cos_arctan_pos _
  have hs : 0 < sn := Real.sin_arctan_pos.2 (by positivity)
  have hcs : c ^ 2 + sn ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq φ
  have hratio : c / sn = X0 / b := by
    simp only [c, sn, φ]
    rw [Real.cos_arctan, Real.sin_arctan]
    have : 0 < √(1 + (b / X0) ^ 2) := by positivity
    field_simp
  have hq : qf (((2 / Real.pi) * φ : ℝ) : ℂ) = ((c : ℂ) + sn * I) ^ 2 := by
    unfold qf
    rw [show (Real.pi : ℂ) * I * (((2 / Real.pi) * φ : ℝ) : ℂ) = ((2 : ℕ) : ℂ) * ((φ : ℂ) * I) by
      push_cast; field_simp, Complex.exp_nat_mul, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hden : (1 : ℂ) - ((c : ℂ) + sn * I) ^ 2 ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 : ((1 : ℂ) - ((c : ℂ) + sn * I) ^ 2).re = 1 - c ^ 2 + sn ^ 2 := by simp [sq]; ring
    rw [h2, zero_re] at h1
    nlinarith
  have hfrac : (1 + ((c : ℂ) + sn * I) ^ 2) / (1 - ((c : ℂ) + sn * I) ^ 2) = ((c / sn : ℝ) : ℂ) * I := by
    rw [div_eq_iff hden]
    have hsn : (sn : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    have hcs' : (c : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    rw [ofReal_div, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hsn]
    linear_combination ((sn : ℂ) ^ 3 + 2 * c ^ 2 * sn + c * sn ^ 2 * I) * I_sq +
      ((c : ℂ) * I - sn) * hcs'
  unfold Xf
  rw [hq, hfrac, hratio]
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  calc -(I * (b : ℂ)) * (((X0 / b : ℝ) : ℂ) * I) = -((b : ℂ) * ((X0 : ℂ) / b)) * I ^ 2 := by
        push_cast; ring
    _ = X0 := by rw [mul_div_cancel₀ _ hb', I_sq]; ring

/-- the lower bound `t₀ ≥ (2/π) b/√(X₀² + b²)` -/
lemma target_ge {b X0 : ℝ} (hb : 0 < b) (hX : 0 < X0) :
    2 / Real.pi * (b / Real.sqrt (X0 ^ 2 + b ^ 2)) ≤ (2 / Real.pi) * Real.arctan (b / X0) := by
  have hpi := Real.pi_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 := Real.sin_le (Real.arctan_nonneg.2 (by positivity : 0 ≤ b / X0))
  rw [Real.sin_arctan] at h1
  refine le_trans (le_of_eq ?_) h1
  have hX2 : Real.sqrt (X0 ^ 2 + b ^ 2) = X0 * Real.sqrt (1 + (b / X0) ^ 2) := by
    rw [← Real.sqrt_sq hX.le, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; field_simp; rw [Real.sq_sqrt (sq_nonneg _)]
  rw [hX2]
  have : 0 < Real.sqrt (1 + (b / X0) ^ 2) := by positivity
  field_simp

lemma qf_ne_one' {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1) (hs : s ≠ 0) : qf s ≠ 1 := by
  intro h
  have hpi := Real.pi_pos
  have hn : ‖qf s‖ = Real.exp (-(Real.pi * s.im)) := by
    unfold qf; rw [norm_exp]; congr 1; simp
  rw [h, norm_one] at hn
  have him : s.im = 0 := by
    have := Real.exp_eq_one_iff _ |>.1 hn.symm
    nlinarith
  have hre := congrArg Complex.re h
  rw [qf_re, him, mul_zero, neg_zero, Real.exp_zero, one_mul, one_re] at hre
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).1 hre
  apply hs
  apply Complex.ext
  · simp; nlinarith
  · simpa using him

lemma closure_vstrip : closure (verticalStrip 0 1) = verticalClosedStrip 0 1 := by
  rw [verticalClosedStrip, ← closure_Ioo zero_ne_one, ← closure_preimage_re]; rfl

/-- the auxiliary factor killing the three bad boundary points -/
noncomputable def hfun (X : ℂ) : ℂ := (X * X + 1) / ((X + 1) * (X + 1))

noncomputable def gg (b : ℝ) (s : ℂ) : ℂ := s / (s + 1) * hfun (Xf b s)

lemma gg_fun (b : ℝ) : gg b = fun s => s / (s + 1) * (hfun ∘ Xf b) s := by
  funext x; simp only [gg, Function.comp]

lemma gg_sq (b : ℝ) (s : ℂ) :
    gg b s = s / (s + 1) * (((Xf b s) ^ 2 + 1) / ((Xf b s) + 1) ^ 2) := by
  simp only [gg, hfun, sq]

lemma continuousAt_hfun {X : ℂ} (h : X + 1 ≠ 0) : ContinuousAt hfun X := by
  have h2 : (X + 1) * (X + 1) ≠ 0 := mul_ne_zero h h
  unfold hfun
  fun_prop (disch := exact h2)

lemma differentiableAt_hfun {X : ℂ} (h : X + 1 ≠ 0) : DifferentiableAt ℂ hfun X := by
  have h2 : (X + 1) * (X + 1) ≠ 0 := mul_ne_zero h h
  unfold hfun
  fun_prop (disch := exact h2)

lemma norm_div_add_one_le {s : ℂ} (h : 0 ≤ s.re) : ‖s / (s + 1)‖ ≤ 1 := by
  have hs1 : s + 1 ≠ 0 := by
    intro h'; have := congrArg Complex.re h'; rw [add_re, one_re, zero_re] at this; linarith
  rw [norm_div, div_le_one (norm_pos_iff.2 hs1)]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply]
  simp; nlinarith

lemma norm_sq_add_one_le {X : ℂ} (h : 0 ≤ X.re) : ‖(X ^ 2 + 1) / (X + 1) ^ 2‖ ≤ 1 := by
  have hX1 : X + 1 ≠ 0 := by intro h'; have := congrArg Complex.re h'; simp at this; linarith
  rw [norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.2 hX1) 2)]
  calc ‖X ^ 2 + 1‖ ≤ ‖X ^ 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ = ‖X‖ ^ 2 + 1 := by rw [norm_pow, norm_one]
    _ ≤ ‖X + 1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
        simp; nlinarith

lemma norm_gg_le {b : ℝ} (hb : 0 ≤ b) {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1) : ‖gg b s‖ ≤ 1 := by
  rw [gg_sq]
  rw [norm_mul]
  exact mul_le_one₀ (norm_div_add_one_le h0) (norm_nonneg _)
    (norm_sq_add_one_le (Xf_re_nonneg hb h0 h1))

lemma gg_ne_zero {b : ℝ} (hb : 0 < b) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : gg b s ≠ 0 := by
  rw [gg_sq]
  have hX := Xf_re_pos hb h0 h1
  have hs0 : s ≠ 0 := by intro h; rw [h, zero_re] at h0; linarith
  have hs1 : s + 1 ≠ 0 := by
    intro h'; have := congrArg Complex.re h'; rw [add_re, one_re, zero_re] at this; linarith
  have hX1 : Xf b s + 1 ≠ 0 := by
    intro h'; have := congrArg Complex.re h'; rw [add_re, one_re, zero_re] at this; linarith
  have hX2 : Xf b s ^ 2 + 1 ≠ 0 := by
    intro h'
    have h'' : (Xf b s - I) * (Xf b s + I) = 0 := by linear_combination h' + 0 * I_sq - I_sq
    rcases mul_eq_zero.1 h'' with h3 | h3
    · have := congrArg Complex.re h3; simp at this; linarith
    · have := congrArg Complex.re h3; simp at this; linarith
  exact mul_ne_zero (div_ne_zero hs0 hs1) (div_ne_zero hX2 (pow_ne_zero 2 hX1))

lemma continuousAt_Xf {b : ℝ} {s : ℂ} (h : qf s ≠ 1) : ContinuousAt (Xf b) s := by
  unfold Xf
  have hq : Continuous qf := by unfold qf; fun_prop
  refine continuousAt_const.mul ((continuousAt_const.add hq.continuousAt).div
    (continuousAt_const.sub hq.continuousAt) (sub_ne_zero.2 (Ne.symm h)))

lemma differentiableAt_Xf {b : ℝ} {s : ℂ} (h : qf s ≠ 1) : DifferentiableAt ℂ (Xf b) s := by
  unfold Xf
  have hq : Differentiable ℂ qf := by unfold qf; fun_prop
  exact (differentiableAt_const _).mul (((differentiableAt_const _).add (hq s)).div
    ((differentiableAt_const _).sub (hq s)) (sub_ne_zero.2 (Ne.symm h)))

lemma zf_eq (Θ a b : ℝ) : zf Θ a b = fun s => (a : ℂ) + ((Θ / Real.pi : ℝ) : ℂ) *
    (log (Xf b s + I) + log (Xf b s - I)) := rfl

lemma continuousAt_zf {Θ a b : ℝ} (hb : 0 ≤ b) {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1)
    (hs : s ≠ 0) (hI : Xf b s ≠ I) (hnI : Xf b s ≠ -I) : ContinuousAt (zf Θ a b) s := by
  have hq := qf_ne_one' h0 h1 hs
  have hX := continuousAt_Xf (b := b) hq
  have hre := Xf_re_nonneg hb h0 h1
  have c1 : ContinuousAt (fun s => log (Xf b s + I)) s :=
    (continuousAt_clog (add_I_mem hre hnI)).comp (f := fun s => Xf b s + I) (hX.add continuousAt_const)
  have c2 : ContinuousAt (fun s => log (Xf b s - I)) s :=
    (continuousAt_clog (sub_I_mem hre hI)).comp (f := fun s => Xf b s - I) (hX.sub continuousAt_const)
  rw [zf_eq]
  exact continuousAt_const.add (continuousAt_const.mul (c1.add c2))

lemma differentiableAt_zf {Θ a b : ℝ} (hb : 0 < b) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    DifferentiableAt ℂ (zf Θ a b) s := by
  have hq := qf_ne_one h0 h1
  have hX := differentiableAt_Xf (b := b) hq
  have hre := Xf_re_pos hb h0 h1
  have hnI : Xf b s ≠ -I := by intro h; rw [h] at hre; simp at hre
  have hI : Xf b s ≠ I := by intro h; rw [h] at hre; simp at hre
  have d1 : DifferentiableAt ℂ (fun s => log (Xf b s + I)) s :=
    (hX.add (differentiableAt_const _)).clog (add_I_mem hre.le hnI)
  have d2 : DifferentiableAt ℂ (fun s => log (Xf b s - I)) s :=
    (hX.sub (differentiableAt_const _)).clog (sub_I_mem hre.le hI)
  rw [zf_eq]
  exact (differentiableAt_const _).add ((differentiableAt_const _).mul (d1.add d2))


lemma gg_zero (b : ℝ) : gg b 0 = 0 := by simp [gg]

lemma continuousAt_gg {b : ℝ} (hb : 0 ≤ b) {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1) (hs : s ≠ 0) :
    ContinuousAt (gg b) s := by
  have hq := qf_ne_one' h0 h1 hs
  have hX := continuousAt_Xf (b := b) hq
  have hre := Xf_re_nonneg hb h0 h1
  have hs1 : s + 1 ≠ 0 := by
    intro h'; have := congrArg Complex.re h'; rw [add_re, one_re, zero_re] at this; linarith
  have hX1 : Xf b s + 1 ≠ 0 := by
    intro h'; have := congrArg Complex.re h'; rw [add_re, one_re, zero_re] at this; linarith
  have c1 : ContinuousAt (fun s : ℂ => s / (s + 1)) s := by fun_prop (disch := exact hs1)
  have c2 : ContinuousAt (hfun ∘ Xf b) s := (continuousAt_hfun hX1).comp hX
  rw [gg_fun]; exact c1.mul c2

lemma continuousOn_gg {b : ℝ} (hb : 0 ≤ b) : ContinuousOn (gg b) (verticalClosedStrip 0 1) := by
  intro s hs
  have h0 : 0 ≤ s.re := hs.1
  have h1 : s.re ≤ 1 := hs.2
  by_cases hs0 : s = 0
  · subst hs0
    rw [ContinuousWithinAt, gg_zero]
    have h01 : (0 : ℂ) + 1 ≠ 0 := by simp
    have hc : ContinuousAt (fun z : ℂ => ‖z / (z + 1)‖) 0 := by fun_prop (disch := exact h01)
    have h := hc.tendsto
    simp only [zero_div, norm_zero] at h
    refine squeeze_zero_norm' (a := fun z : ℂ => ‖z / (z + 1)‖) ?_ (h.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [gg_sq, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_sq_add_one_le (Xf_re_nonneg hb hz.1 hz.2))
  · exact (continuousAt_gg hb h0 h1 hs0).continuousWithinAt

lemma differentiableAt_gg {b : ℝ} (hb : 0 < b) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    DifferentiableAt ℂ (gg b) s := by
  have hq := qf_ne_one h0 h1
  have hX := differentiableAt_Xf (b := b) hq
  have hre := Xf_re_pos hb h0 h1
  have hs1 : s + 1 ≠ 0 := by
    intro h'; have := congrArg Complex.re h'; rw [add_re, one_re, zero_re] at this; linarith
  have hX1 : Xf b s + 1 ≠ 0 := by
    intro h'; have := congrArg Complex.re h'; rw [add_re, one_re, zero_re] at this; linarith
  have d1 : DifferentiableAt ℂ (fun s : ℂ => s / (s + 1)) s := by fun_prop (disch := exact hs1)
  have d2 : DifferentiableAt ℂ (hfun ∘ Xf b) s := (differentiableAt_hfun hX1).comp s hX
  rw [gg_fun]; exact d1.mul d2

lemma rpow_pow_comm {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (y : ℝ) : (x ^ n) ^ y = (x ^ y) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm, Real.rpow_mul hx, Real.rpow_natCast]

/-- **Core harmonic-measure bound**: `|Ξ(z(t))| ≤ B^{1-t} ε₁^t` for `0 < t < 1`. -/
theorem core {Θ Θ' a b B ε1 : ℝ} (hΘ' : 0 < Θ') (hΘΘ' : Θ' < Θ) (hb0 : 0 < b)
    {Ξ : ℂ → ℂ} (hd : DifferentiableOn ℂ Ξ {z : ℂ | |z.im| < Θ})
    (hB : ∀ z : ℂ, |z.im| < Θ → ‖Ξ z‖ ≤ B)
    (hε : ∀ s : ℂ, s.re = 1 → ‖Ξ (zf Θ' a b s)‖ ≤ ε1) (hε0 : 0 ≤ ε1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ‖Ξ (zf Θ' a b t)‖ ≤ B ^ (1 - t) * ε1 ^ t := by
  have hpi := Real.pi_pos
  set F : ℂ → ℂ := fun s => Ξ (zf Θ' a b s) with hFdef
  have hFB : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖F s‖ ≤ B := fun s h0 h1 =>
    hB _ (lt_of_le_of_lt (abs_zf_im_le hΘ'.le a hb0.le h0 h1) hΘΘ')
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hFB (1 / 2) (by norm_num) (by norm_num))
  have hopen : IsOpen {z : ℂ | |z.im| < Θ} :=
    isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  have hΞat : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → DifferentiableAt ℂ Ξ (zf Θ' a b s) := fun s h0 h1 =>
    hd.differentiableAt (hopen.mem_nhds (lt_of_le_of_lt (abs_zf_im_le hΘ'.le a hb0.le h0 h1) hΘΘ'))
  -- continuity / differentiability of `zf` at good points
  have hzc : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → s ≠ 0 → Xf b s ≠ I → Xf b s ≠ -I →
      ContinuousAt (zf Θ' a b) s := fun s h0 h1 hs hI hnI =>
    continuousAt_zf hb0.le h0 h1 hs hI hnI
  have hzd : ∀ s : ℂ, 0 < s.re → s.re < 1 → DifferentiableAt ℂ (zf Θ' a b) s :=
    fun s h0 h1 => differentiableAt_zf hb0 h0 h1
  have hgg0 : gg b 0 = 0 := gg_zero b
  have hggc : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → s ≠ 0 → ContinuousAt (gg b) s :=
    fun s h0 h1 hs => continuousAt_gg hb0.le h0 h1 hs
  have hggcl : ContinuousOn (gg b) (verticalClosedStrip 0 1) := continuousOn_gg hb0.le
  have hggd : ∀ s : ℂ, 0 < s.re → s.re < 1 → DifferentiableAt ℂ (gg b) s :=
    fun s h0 h1 => differentiableAt_gg hb0 h0 h1
  -- the three-lines estimate for `F^n g`
  have key : ∀ n : ℕ, ‖F t‖ ^ n * ‖gg b t‖ ≤ (B ^ (1 - t) * ε1 ^ t) ^ n := by
    intro n
    set fn : ℂ → ℂ := fun s => F s ^ n * gg b s with hfn
    have hbound : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖fn s‖ ≤ B ^ n * ‖gg b s‖ := by
      intro s h0 h1
      simp only [fn]; rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hFB s h0 h1) n)
        (norm_nonneg _)
    have hcont : ContinuousOn fn (verticalClosedStrip 0 1) := by
      intro s hs
      have h0 : 0 ≤ s.re := hs.1
      have h1 : s.re ≤ 1 := hs.2
      by_cases hg : gg b s = 0
      · have hfs : fn s = 0 := by simp only [fn]; rw [hg, mul_zero]
        rw [ContinuousWithinAt, hfs]
        have hgt := hggcl s hs
        rw [ContinuousWithinAt, hg] at hgt
        refine squeeze_zero_norm' ?_ (by simpa using hgt.norm.const_mul (B ^ n))
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact hbound z hz.1 hz.2
      · have hs0 : s ≠ 0 := by intro h; rw [h, hgg0] at hg; exact hg rfl
        have hXI : Xf b s ≠ I := by
          intro h; apply hg; rw [gg_sq, h, I_sq]; simp
        have hXnI : Xf b s ≠ -I := by
          intro h; apply hg; rw [gg_sq, h, neg_sq, I_sq]; simp
        have hFc : ContinuousAt F s :=
          (hΞat s h0 h1).continuousAt.comp (hzc s h0 h1 hs0 hXI hXnI)
        exact ((hFc.pow n).mul (hggc s h0 h1 hs0)).continuousWithinAt
    have hdiff : DiffContOnCl ℂ fn (verticalStrip 0 1) := by
      refine ⟨fun s hs => ?_, by rw [closure_vstrip]; exact hcont⟩
      have h0 : 0 < s.re := hs.1
      have h1 : s.re < 1 := hs.2
      have hF : DifferentiableAt ℂ F s := (hΞat s h0.le h1.le).comp s (hzd s h0 h1)
      exact ((hF.pow n).mul (hggd s h0 h1)).differentiableWithinAt
    have hBdd : BddAbove ((norm ∘ fn) '' verticalClosedStrip 0 1) := by
      refine ⟨B ^ n, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact (hbound s hs.1 hs.2).trans
        (mul_le_of_le_one_right (by positivity) (norm_gg_le hb0.le hs.1 hs.2))
    have h3 := norm_le_interp_of_mem_verticalClosedStrip₀₁' fn
      (z := (t : ℂ)) (a := B ^ n) (b := ε1 ^ n)
      (by simp [verticalClosedStrip]; exact ⟨ht0.le, ht1.le⟩) hdiff hBdd
      (fun z hz => (hbound z (le_of_eq hz.symm) (by rw [show z.re = 0 from hz]; norm_num)).trans
        (mul_le_of_le_one_right (by positivity)
          (norm_gg_le hb0.le (le_of_eq (show z.re = 0 from hz).symm)
            (by rw [show z.re = 0 from hz]; norm_num))))
      (fun z hz => by
        have hz1 : z.re = 1 := hz
        simp only [fn]; rw [norm_mul, norm_pow]
        exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hε z hz1) n)
          (norm_gg_le hb0.le (by rw [hz1]; norm_num) (le_of_eq hz1)) (norm_nonneg _)
          (by positivity)).trans_eq (mul_one _))
    simp only [fn, ofReal_re] at h3
    rw [norm_mul, norm_pow, rpow_pow_comm hB0, rpow_pow_comm hε0, ← mul_pow] at h3
    exact h3
  -- `n → ∞`
  have hgpos : 0 < ‖gg b t‖ := norm_pos_iff.2 (gg_ne_zero hb0 (by simpa using ht0) (by simpa using ht1))
  set M := B ^ (1 - t) * ε1 ^ t
  have hM : 0 ≤ M := by positivity
  by_contra hcon
  push_neg at hcon
  set r := ‖F t‖
  have hr : 0 < r := lt_of_le_of_lt hM hcon
  have hlt : M / r < 1 := by rw [div_lt_one hr]; exact hcon
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hM hr.le) hlt
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hgpos)).exists
  have h := key n
  have : r ^ n * ‖gg b t‖ > r ^ n * (M / r) ^ n :=
    mul_lt_mul_of_pos_left hn (pow_pos hr n)
  rw [← mul_pow, mul_div_cancel₀ _ hr.ne'] at this
  linarith

/-- **Two-constants theorem in a strip.** -/
theorem two_const {Θ a ℓ B ε1 : ℝ} (hΘ : 0 < Θ) (hℓ : 0 < ℓ) {Ξ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ Ξ {z : ℂ | |z.im| < Θ}) (hB : ∀ z : ℂ, |z.im| < Θ → ‖Ξ z‖ ≤ B)
    (hε : ∀ x ∈ Icc (a - ℓ) a, ‖Ξ x‖ ≤ ε1) (hε0 : 0 < ε1) (hεB : ε1 ≤ B) {x : ℝ} (hx : a ≤ x) :
    ‖Ξ x‖ ≤ B * (ε1 / B) ^ (Real.sqrt (1 - Real.exp (-(Real.pi * ℓ / Θ))) / Real.pi *
      Real.exp (-(Real.pi * (x - a) / (2 * Θ)))) := by
  have hpi := Real.pi_pos
  have hB0 : 0 < B := lt_of_lt_of_le hε0 hεB
  set bΘ := Real.sqrt (1 - Real.exp (-(Real.pi * ℓ / Θ)))
  set h0 := bΘ / Real.pi * Real.exp (-(Real.pi * (x - a) / (2 * Θ)))
  have hr0 : 0 < ε1 / B := div_pos hε0 hB0
  have hr1 : ε1 / B ≤ 1 := (div_le_one hB0).2 hεB
  have hbΘ1 : bΘ ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith [Real.exp_pos (-(Real.pi * ℓ / Θ))]
  have hbΘ0 : 0 ≤ bΘ := Real.sqrt_nonneg _
  have hfin : ∀ t : ℝ, h0 ≤ t → B * (ε1 / B) ^ t ≤ B * (ε1 / B) ^ h0 := fun t ht =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 ht) hB0.le
  rcases hx.lt_or_eq with hxa | hxa
  swap
  · -- `x = a`
    subst hxa
    have h1 : ‖Ξ a‖ ≤ ε1 := hε a ⟨by linarith, le_rfl⟩
    have hh0 : h0 ≤ 1 := by
      have : Real.exp (-(Real.pi * (a - a) / (2 * Θ))) = 1 := by simp
      simp only [h0, this, mul_one]
      rw [div_le_one hpi]; linarith [Real.two_le_pi]
    refine h1.trans (le_trans (le_of_eq ?_) (hfin 1 hh0))
    rw [Real.rpow_one]; field_simp
  -- `x > a`
  set c := Real.pi * (x - a) / 2
  have hc : 0 < c := by simp only [c]; nlinarith
  set Θ' := c / (c / Θ + Real.log 2)
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hΘ' : 0 < Θ' := by positivity
  have hΘ'Θ : Θ' < Θ := by
    simp only [Θ']
    rw [div_lt_iff₀ (by positivity)]
    have : c = c / Θ * Θ := by field_simp
    nlinarith
  have hcΘ' : c / Θ' = c / Θ + Real.log 2 := by simp only [Θ']; field_simp
  set b' := Real.sqrt (1 - Real.exp (-(Real.pi * ℓ / Θ')))
  have hexp' : Real.exp (-(Real.pi * ℓ / Θ')) < 1 := by
    have : 0 < Real.pi * ℓ / Θ' := by positivity
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hb'0 : 0 < b' := Real.sqrt_pos.2 (by linarith)
  have hb'sq : b' ^ 2 = 1 - Real.exp (-(Real.pi * ℓ / Θ')) := Real.sq_sqrt (by linarith)
  have hb'1 : b' ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith [Real.exp_pos (-(Real.pi * ℓ / Θ'))]
  have hbb' : bΘ ≤ b' := by
    apply Real.sqrt_le_sqrt
    have : Real.pi * ℓ / Θ ≤ Real.pi * ℓ / Θ' := div_le_div_of_nonneg_left (by positivity) hΘ' hΘ'Θ.le
    have := Real.exp_le_exp.2 (neg_le_neg this)
    linarith
  set E := Real.exp (Real.pi * (x - a) / Θ')
  have hE1 : 1 < E := Real.one_lt_exp_iff.2 (by positivity)
  set X0 := Real.sqrt (E - 1)
  have hX0 : 0 < X0 := Real.sqrt_pos.2 (by linarith)
  have hX0sq : X0 ^ 2 = E - 1 := Real.sq_sqrt (by linarith)
  set t0 := (2 / Real.pi) * Real.arctan (b' / X0)
  have hat := Real.arctan_lt_pi_div_two (b' / X0)
  have hat0 : 0 < Real.arctan (b' / X0) := Real.arctan_pos.2 (by positivity)
  have ht0 : 0 < t0 := by positivity
  have ht1 : t0 < 1 := by
    simp only [t0]; rw [div_mul_eq_mul_div, div_lt_one hpi]; linarith
  have hseg : ∀ s : ℂ, s.re = 1 → ‖Ξ (zf Θ' a b' s)‖ ≤ ε1 := by
    intro s hs
    obtain ⟨y, hy, hzy⟩ := zf_re_one (a := a) hΘ' hb'0.le hb'sq hs
    rw [hzy]; exact hε y hy
  have hcore := core hΘ' hΘ'Θ hb'0 hd hB hseg hε0.le ht0 ht1
  have hz : zf Θ' a b' (t0 : ℂ) = x := by
    unfold zf
    rw [Xf_target hb'0 hX0, Lf_ofReal, show 1 + X0 ^ 2 = E by rw [hX0sq]; ring, Real.log_exp]
    push_cast
    field_simp
    ring
  rw [hz] at hcore
  have heq : B ^ (1 - t0) * ε1 ^ t0 = B * (ε1 / B) ^ t0 := by
    rw [Real.div_rpow hε0.le hB0.le, Real.rpow_sub hB0, Real.rpow_one]
    have := Real.rpow_pos_of_pos hB0 t0
    field_simp
  -- `t₀ ≥ h₀`
  have hge := target_ge hb'0 hX0
  have hsq : Real.sqrt (X0 ^ 2 + b' ^ 2) ≤ 2 * Real.exp (c / Θ) := by
    have h1 : X0 ^ 2 + b' ^ 2 ≤ E := by rw [hX0sq]; nlinarith
    have h2 : Real.sqrt E = 2 * Real.exp (c / Θ) := by
      rw [show E = Real.exp (c / Θ') ^ 2 by
        rw [← Real.exp_natCast_mul]; simp only [E, c]; congr 1; push_cast; ring]
      rw [Real.sqrt_sq (Real.exp_pos _).le, hcΘ', Real.exp_add, Real.exp_log (by norm_num)]; ring
    exact (Real.sqrt_le_sqrt h1).trans h2.le
  have hh0 : h0 ≤ t0 := by
    refine le_trans ?_ hge
    have hs0 : 0 < Real.sqrt (X0 ^ 2 + b' ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hexpc : Real.exp (-(Real.pi * (x - a) / (2 * Θ))) = (Real.exp (c / Θ))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; simp only [c]; field_simp
    simp only [h0]
    rw [hexpc]
    have hec := Real.exp_pos (c / Θ)
    calc bΘ / Real.pi * (Real.exp (c / Θ))⁻¹ = 2 / Real.pi * (bΘ / (2 * Real.exp (c / Θ))) := by
          field_simp
      _ ≤ 2 / Real.pi * (b' / Real.sqrt (X0 ^ 2 + b' ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div₀ hb'0.le hbb' hs0 hsq
  calc ‖Ξ x‖ ≤ B ^ (1 - t0) * ε1 ^ t0 := by exact_mod_cast hcore
    _ = B * (ε1 / B) ^ t0 := heq
    _ ≤ B * (ε1 / B) ^ h0 := hfin t0 hh0

end InverseProblemsLean.TwoConst
