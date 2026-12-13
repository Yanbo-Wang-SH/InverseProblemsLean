import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Growth of `Γ` on vertical lines

For `0 < a < 1` and `Re s > 0`,
`B(s,a) = Γ(a) s^{-a} + D(s)` with `|D(s)| ≤ 1/|s|`,
where `D(s) = ∫₀^∞ e^{-sv} h(v) dv`, `h(v) = (1-e^{-v})^{a-1} - v^{a-1}`; the proof uses only that
`h` increases from `0` to `1`. Since `Γ(s+a) = Γ(s)Γ(a)/B(s,a)`, this gives
`|Γ(s+a)| ≍ |s|^{a} |Γ(s)|` on vertical lines, which together with
`|Γ(1/2+it)|² = π/cosh(πt)` yields the two-sided Stirling bound. -/

open MeasureTheory Set Filter Topology Real

namespace InverseProblemsLean.GammaVertical

variable {a : ℝ}

/-- `h(v) = (1-e^{-v})^{a-1} - v^{a-1}`. -/
noncomputable def h (a v : ℝ) : ℝ := (1 - Real.exp (-v)) ^ (a - 1) - v ^ (a - 1)

/-- Its derivative. -/
noncomputable def h' (a v : ℝ) : ℝ :=
  (a - 1) * (1 - Real.exp (-v)) ^ (a - 2) * Real.exp (-v) - (a - 1) * v ^ (a - 2)

lemma one_sub_exp_pos {v : ℝ} (hv : 0 < v) : 0 < 1 - Real.exp (-v) := by
  have := Real.exp_lt_exp.2 (show -v < 0 by linarith)
  rw [Real.exp_zero] at this
  linarith

lemma hasDerivAt_h {v : ℝ} (hv : 0 < v) : HasDerivAt (h a) (h' a v) v := by
  have hw := one_sub_exp_pos hv
  have h1 : HasDerivAt (fun v => 1 - Real.exp (-v)) (Real.exp (-v)) v := by
    have := ((Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v)).const_sub 1
    simpa using this
  have h2 := h1.rpow_const (p := a - 1) (Or.inl hw.ne')
  have h3 := Real.hasDerivAt_rpow_const (x := v) (p := a - 1) (Or.inl hv.ne')
  have H : HasDerivAt (h a) _ v := h2.sub h3
  convert H using 1
  unfold h'
  have e1 : a - 1 - 1 = a - 2 := by ring
  rw [e1]; ring

lemma one_sub_exp_le {v : ℝ} : 1 - Real.exp (-v) ≤ v := by
  have := Real.add_one_le_exp (-v); linarith

lemma mul_exp_le_one_sub_exp {v : ℝ} (hv : 0 ≤ v) : v * Real.exp (-v) ≤ 1 - Real.exp (-v) := by
  have h1 := Real.add_one_le_exp v
  have h2 : Real.exp v * Real.exp (-v) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-v)
  nlinarith

lemma mul_exp_half_le {v : ℝ} (hv : 0 ≤ v) : v * Real.exp (-(v / 2)) ≤ 1 - Real.exp (-v) := by
  -- e^{v/2} - e^{-v/2} = 2 sinh(v/2) ≥ v
  have hs : v / 2 ≤ Real.sinh (v / 2) := Real.self_le_sinh_iff.2 (by linarith)
  rw [Real.sinh_eq] at hs
  have e1 : Real.exp (v / 2) * Real.exp (-(v / 2)) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (-(v / 2)) * Real.exp (-(v / 2)) = Real.exp (-v) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 := Real.exp_pos (-(v / 2))
  nlinarith

lemma h'_nonneg (ha0 : 0 < a) (ha1 : a < 1) {v : ℝ} (hv : 0 < v) : 0 ≤ h' a v := by
  have hw := one_sub_exp_pos hv
  -- (1-e^{-v})^{a-2} e^{-v} ≤ v^{a-2}
  have hkey : (1 - Real.exp (-v)) ^ (a - 2) * Real.exp (-v) ≤ v ^ (a - 2) := by
    have hlow : v * Real.exp (-(v / 2)) ≤ 1 - Real.exp (-v) := mul_exp_half_le hv.le
    have hpos : 0 < v * Real.exp (-(v / 2)) := by positivity
    have h1 : (1 - Real.exp (-v)) ^ (a - 2) ≤ (v * Real.exp (-(v / 2))) ^ (a - 2) :=
      Real.rpow_le_rpow_of_nonpos hpos hlow (by linarith)
    have h2 : (v * Real.exp (-(v / 2))) ^ (a - 2) = v ^ (a - 2) * Real.exp ((2 - a) * v / 2) := by
      rw [Real.mul_rpow hv.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
    have h3 : Real.exp ((2 - a) * v / 2) * Real.exp (-v) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      nlinarith [mul_pos ha0 hv]
    calc (1 - Real.exp (-v)) ^ (a - 2) * Real.exp (-v)
        ≤ v ^ (a - 2) * Real.exp ((2 - a) * v / 2) * Real.exp (-v) := by
          rw [← h2]; gcongr
      _ = v ^ (a - 2) * (Real.exp ((2 - a) * v / 2) * Real.exp (-v)) := by ring
      _ ≤ v ^ (a - 2) * 1 := by gcongr
      _ = v ^ (a - 2) := mul_one _
  unfold h'
  have : (a - 1) * (1 - Real.exp (-v)) ^ (a - 2) * Real.exp (-v) - (a - 1) * v ^ (a - 2)
      = (1 - a) * (v ^ (a - 2) - (1 - Real.exp (-v)) ^ (a - 2) * Real.exp (-v)) := by ring
  rw [this]
  exact mul_nonneg (by linarith) (by linarith)

lemma h_zero (ha1 : a < 1) : h a 0 = 0 := by
  unfold h
  rw [neg_zero, Real.exp_zero, sub_self, Real.zero_rpow (by linarith), sub_self]

lemma h_nonneg (ha1 : a < 1) {v : ℝ} (hv : 0 < v) : 0 ≤ h a v := by
  unfold h
  have := Real.rpow_le_rpow_of_nonpos (one_sub_exp_pos hv) one_sub_exp_le
    (show a - 1 ≤ 0 by linarith)
  linarith

lemma h_le (ha0 : 0 < a) (ha1 : a < 1) {v : ℝ} (hv : 0 < v) :
    h a v ≤ (1 - a) * v ^ a * Real.exp ((1 - a) * v) := by
  unfold h
  have hpos : 0 < v * Real.exp (-v) := by positivity
  have h1 : (1 - Real.exp (-v)) ^ (a - 1) ≤ (v * Real.exp (-v)) ^ (a - 1) :=
    Real.rpow_le_rpow_of_nonpos hpos (mul_exp_le_one_sub_exp hv.le) (by linarith)
  have h2 : (v * Real.exp (-v)) ^ (a - 1) = v ^ (a - 1) * Real.exp ((1 - a) * v) := by
    rw [Real.mul_rpow hv.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
  set x := (1 - a) * v
  have hx : 0 ≤ x := by simp only [x]; nlinarith
  have h3 : Real.exp x - 1 ≤ x * Real.exp x := by
    have := Real.add_one_le_exp (-x)
    have e : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have := Real.exp_pos x
    nlinarith
  have hva : v ^ (a - 1) * v = v ^ a := by
    rw [← Real.rpow_add_one hv.ne']; ring_nf
  have hP : 0 ≤ v ^ (a - 1) := Real.rpow_nonneg hv.le _
  calc (1 - Real.exp (-v)) ^ (a - 1) - v ^ (a - 1)
      ≤ v ^ (a - 1) * Real.exp x - v ^ (a - 1) := by rw [← h2]; linarith
    _ = v ^ (a - 1) * (Real.exp x - 1) := by ring
    _ ≤ v ^ (a - 1) * (x * Real.exp x) := by gcongr
    _ = (1 - a) * (v ^ (a - 1) * v) * Real.exp x := by simp only [x]; ring
    _ = (1 - a) * v ^ a * Real.exp x := by rw [hva]

lemma continuousWithinAt_h (ha0 : 0 < a) (ha1 : a < 1) : ContinuousWithinAt (h a) (Ici 0) 0 := by
  rw [ContinuousWithinAt, h_zero ha1]
  have hU : Tendsto (fun v : ℝ => (1 - a) * v ^ a * Real.exp ((1 - a) * v)) (𝓝[Ici 0] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun v : ℝ => (1 - a) * v ^ a * Real.exp ((1 - a) * v)) 0 := by
      apply ContinuousAt.mul
      · exact continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr ha0.le))
      · fun_prop
    have := hc.tendsto
    rw [Real.zero_rpow ha0.ne'] at this
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with v hv
    rcases (mem_Ici.1 hv).eq_or_lt with h0 | h0
    · rw [← h0, h_zero ha1]
    · exact h_nonneg ha1 h0
  · filter_upwards [self_mem_nhdsWithin] with v hv
    rcases (mem_Ici.1 hv).eq_or_lt with h0 | h0
    · rw [← h0, h_zero ha1, Real.zero_rpow ha0.ne']; simp
    · exact h_le ha0 ha1 h0

lemma tendsto_h (ha1 : a < 1) : Tendsto (h a) atTop (𝓝 1) := by
  have h1 : Tendsto (fun v => 1 - Real.exp (-v)) atTop (𝓝 1) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.const_sub (1:ℝ)
    simpa using this
  have h2 : Tendsto (fun v => (1 - Real.exp (-v)) ^ (a - 1)) atTop (𝓝 1) := by
    have hc := Real.continuousAt_rpow_const 1 (a - 1) (Or.inl one_ne_zero)
    have hc' : Tendsto (fun x : ℝ => x ^ (a - 1)) (𝓝 1) (𝓝 1) := by simpa using hc.tendsto
    exact hc'.comp h1
  have h3 : Tendsto (fun v : ℝ => v ^ (a - 1)) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (y := 1 - a) (by linarith)
    simpa using this
  have := h2.sub h3
  rw [sub_zero] at this
  exact this

lemma integrableOn_h' (ha0 : 0 < a) (ha1 : a < 1) : IntegrableOn (h' a) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (continuousWithinAt_h ha0 ha1)
    (fun v hv => hasDerivAt_h hv) (fun v hv => h'_nonneg ha0 ha1 hv) (tendsto_h ha1)

lemma integral_h' (ha0 : 0 < a) (ha1 : a < 1) : ∫ v in Ioi (0:ℝ), h' a v = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (continuousWithinAt_h ha0 ha1)
    (fun v hv => hasDerivAt_h hv) (fun v hv => h'_nonneg ha0 ha1 hv) (tendsto_h ha1),
    h_zero ha1, sub_zero]

lemma h_le_one (ha0 : 0 < a) (ha1 : a < 1) {v : ℝ} (hv : 0 ≤ v) : h a v ≤ 1 := by
  have hmono : MonotoneOn (h a) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx
      rcases (mem_Ici.1 hx).eq_or_lt with h0 | h0
      · rw [← h0]; exact continuousWithinAt_h ha0 ha1
      · exact (hasDerivAt_h h0).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun x hx => (hasDerivAt_h hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [(hasDerivAt_h hx).deriv]; exact h'_nonneg ha0 ha1 hx
  refine ge_of_tendsto (tendsto_h ha1) ?_
  filter_upwards [eventually_ge_atTop v] with w hw
  exact hmono hv (le_trans hv hw) hw

lemma abs_h_le_one (ha0 : 0 < a) (ha1 : a < 1) {v : ℝ} (hv : 0 ≤ v) : |h a v| ≤ 1 := by
  rw [abs_le]
  refine ⟨?_, h_le_one ha0 ha1 hv⟩
  rcases hv.eq_or_lt with h0 | h0
  · rw [← h0, h_zero ha1]; norm_num
  · linarith [h_nonneg ha1 h0]

lemma continuousOn_h : ContinuousOn (h a) (Ioi 0) := fun v hv =>
  (hasDerivAt_h hv).continuousAt.continuousWithinAt

lemma continuousOn_h' : ContinuousOn (h' a) (Ioi 0) := by
  intro v hv
  have hv' : 0 < v := hv
  have hw := one_sub_exp_pos hv'
  apply ContinuousAt.continuousWithinAt
  unfold h'
  apply ContinuousAt.sub
  · apply ContinuousAt.mul _ (by fun_prop)
    apply ContinuousAt.mul continuousAt_const
    exact ContinuousAt.rpow_const (by fun_prop) (Or.inl hw.ne')
  · exact continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hv'.ne'))

/-- `D(s) = ∫₀^∞ h(v) e^{-sv} dv`. -/
noncomputable def D (a : ℝ) (s : ℂ) : ℂ :=
  ∫ x in Ioi (0:ℝ), ((h a x : ℝ) : ℂ) * Complex.exp (-(s * x))

lemma norm_cexp_neg_mul (s : ℂ) (x : ℝ) : ‖Complex.exp (-(s * x))‖ = Real.exp (-(s.re * x)) := by
  rw [Complex.norm_exp]; congr 1; simp

/-- **Key estimate** `|D(s)| ≤ 1/|s|` for `Re s > 0`. -/
theorem norm_D_le (ha0 : 0 < a) (ha1 : a < 1) {s : ℂ} (hs : 0 < s.re) : ‖D a s‖ ≤ 1 / ‖s‖ := by
  have hs0 : s ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs; exact lt_irrefl _ hs
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 hs0
  set u : ℝ → ℂ := fun x => ((h a x : ℝ) : ℂ)
  set u' : ℝ → ℂ := fun x => ((h' a x : ℝ) : ℂ)
  set w : ℝ → ℂ := fun x => -(Complex.exp (-(s * x))) / s
  set w' : ℝ → ℂ := fun x => Complex.exp (-(s * x))
  have hu : ∀ x ∈ Ioi (0:ℝ), HasDerivAt u (u' x) x := fun x hx =>
    (hasDerivAt_h hx).ofReal_comp
  have hw : ∀ x ∈ Ioi (0:ℝ), HasDerivAt w (w' x) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -(s * (x:ℂ))) (-s) x := by
      have := ((hasDerivAt_id (x:ℂ)).const_mul s).neg.comp_ofReal (z := x)
      simpa using this
    have h2 := (h1.cexp.neg).div_const s
    convert h2 using 1
    simp only [w']; field_simp
  have hexp_int : IntegrableOn (fun x : ℝ => Real.exp (-(s.re * x))) (Ioi 0) := by
    have := exp_neg_integrableOn_Ioi 0 hs
    simpa [neg_mul] using this
  have hmeas_u : AEStronglyMeasurable u (volume.restrict (Ioi 0)) :=
    (Complex.continuous_ofReal.comp_continuousOn continuousOn_h).aestronglyMeasurable
      measurableSet_Ioi
  have hmeas_u' : AEStronglyMeasurable u' (volume.restrict (Ioi 0)) :=
    (Complex.continuous_ofReal.comp_continuousOn continuousOn_h').aestronglyMeasurable
      measurableSet_Ioi
  have hcw : Continuous w := by simp only [w]; fun_prop
  have hcw' : Continuous w' := by simp only [w']; fun_prop
  have huv' : IntegrableOn (u * w') (Ioi 0) := by
    refine hexp_int.mono' (hmeas_u.mul hcw'.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Pi.mul_apply, u, w', norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_cexp_neg_mul]
    calc |h a x| * Real.exp (-(s.re * x)) ≤ 1 * Real.exp (-(s.re * x)) := by
          gcongr; exact abs_h_le_one ha0 ha1 (le_of_lt hx)
      _ = _ := one_mul _
  have hu'w : IntegrableOn (u' * w) (Ioi 0) := by
    refine ((integrableOn_h' ha0 ha1).div_const ‖s‖).mono'
      (hmeas_u'.mul hcw.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Pi.mul_apply, u', w, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div,
      norm_neg, norm_cexp_neg_mul, abs_of_nonneg (h'_nonneg ha0 ha1 hx)]
    have he : Real.exp (-(s.re * x)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 < x := hx; nlinarith
    calc h' a x * (Real.exp (-(s.re * x)) / ‖s‖) ≤ h' a x * (1 / ‖s‖) := by
          gcongr; exact h'_nonneg ha0 ha1 hx
      _ = h' a x / ‖s‖ := by ring
  have h_zero : Tendsto (u * w) (𝓝[>] 0) (𝓝 0) := by
    have hu0 : Tendsto u (𝓝[>] 0) (𝓝 0) := by
      have := (continuousWithinAt_h ha0 ha1).tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
      rw [h_zero ha1] at this
      have := (Complex.continuous_ofReal.tendsto 0).comp this
      rw [Complex.ofReal_zero] at this
      exact this
    have hw0 : Tendsto w (𝓝[>] 0) (𝓝 (w 0)) := (hcw.tendsto 0).mono_left nhdsWithin_le_nhds
    have := hu0.mul hw0
    rw [zero_mul] at this
    exact this
  have h_infty : Tendsto (u * w) atTop (𝓝 0) := by
    have hu1 : Tendsto u atTop (𝓝 1) := by
      have := (Complex.continuous_ofReal.tendsto 1).comp (tendsto_h ha1)
      rw [Complex.ofReal_one] at this
      exact this
    have hw1 : Tendsto w atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : Tendsto (fun x : ℝ => Real.exp (-(s.re * x)) / ‖s‖) atTop (𝓝 0) := by
        have := (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
          (tendsto_id.const_mul_atTop hs))).div_const ‖s‖
        simpa [Function.comp_def] using this
      refine this.congr fun x => ?_
      simp only [w, norm_div, norm_neg, norm_cexp_neg_mul]
    have := hu1.mul hw1
    rw [mul_zero] at this
    exact this
  have ibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hw huv' hu'w h_zero h_infty
  have hD : D a s = ∫ x in Ioi (0:ℝ), u x * w' x := rfl
  rw [hD, ibp]
  simp only [sub_zero, zero_sub, neg_zero, norm_neg]
  calc ‖∫ x in Ioi (0:ℝ), u' x * w x‖ ≤ ∫ x in Ioi (0:ℝ), h' a x / ‖s‖ := by
        apply norm_integral_le_of_norm_le ((integrableOn_h' ha0 ha1).div_const _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        simp only [u', w, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div,
          norm_neg, norm_cexp_neg_mul, abs_of_nonneg (h'_nonneg ha0 ha1 hx)]
        have he : Real.exp (-(s.re * x)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; have : 0 < x := hx; nlinarith
        calc h' a x * (Real.exp (-(s.re * x)) / ‖s‖) ≤ h' a x * (1 / ‖s‖) := by
              gcongr; exact h'_nonneg ha0 ha1 hx
          _ = h' a x / ‖s‖ := by ring
    _ = 1 / ‖s‖ := by rw [integral_div, integral_h' ha0 ha1]

/-- `L(s) = ∫₀^∞ v^{a-1} e^{-sv} dv`. -/
noncomputable def L (a : ℝ) (s : ℂ) : ℂ :=
  ∫ v in Ioi (0:ℝ), ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-(s * v))

lemma integrableOn_rpow_exp (ha0 : 0 < a) {b : ℝ} (hb : 0 < b) (q : ℝ) (hq : -1 < q) :
    IntegrableOn (fun v : ℝ => v ^ q * Real.exp (-(b * v))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := q) (b := b) hq one_pos hb
  refine this.congr_fun (fun v _ => ?_) measurableSet_Ioi
  simp [Real.rpow_one, neg_mul]

lemma differentiableOn_L (ha0 : 0 < a) : DifferentiableOn ℂ (L a) {s : ℂ | 0 < s.re} := by
  intro s0 hs0
  simp only [mem_setOf_eq] at hs0
  set r := s0.re / 2
  have hr : 0 < r := by simp only [r]; linarith
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable
      (fun v : ℝ => ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-(s * v))) (volume.restrict (Ioi 0)) := by
    intro s
    have h1 : ContinuousOn (fun v : ℝ => ((v ^ (a - 1) : ℝ) : ℂ)) (Ioi 0) := fun v hv =>
      (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hv)))).continuousWithinAt
    have h2 : Continuous fun v : ℝ => Complex.exp (-(s * v)) := by fun_prop
    exact (h1.mul h2.continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hint0 : Integrable (fun v : ℝ => ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-(s0 * v)))
      (volume.restrict (Ioi 0)) := by
    refine (integrableOn_rpow_exp ha0 (b := s0.re) hs0 (a - 1) (by linarith)).mono' (hmeas s0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hv) _),
      norm_cexp_neg_mul]
  have hF'meas : AEStronglyMeasurable
      (fun v : ℝ => -(v:ℂ) * (((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-(s0 * v))))
      (volume.restrict (Ioi 0)) :=
    (Complex.continuous_ofReal.neg.aestronglyMeasurable).mul (hmeas s0)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s (v : ℝ) => ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-(s * v)))
    (F' := fun s (v : ℝ) => -(v:ℂ) * (((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-(s * v))))
    (bound := fun v => v ^ a * Real.exp (-(r * v))) (μ := volume.restrict (Ioi 0))
    (Metric.ball_mem_nhds s0 hr) (Eventually.of_forall hmeas) hint0 hF'meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv s hs
      have hv0 : 0 < v := hv
      have hre : r ≤ s.re := by
        rw [Metric.mem_ball, dist_eq_norm] at hs
        have := (Complex.abs_re_le_norm (s - s0)).trans hs.le
        rw [Complex.sub_re] at this
        have := neg_abs_le (s.re - s0.re)
        simp only [r] at *; linarith
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hv0.le, Real.norm_of_nonneg (Real.rpow_nonneg hv0.le _),
        norm_cexp_neg_mul]
      have e : v * v ^ (a - 1) = v ^ a := by
        rw [mul_comm, ← Real.rpow_add_one hv0.ne']; ring_nf
      calc v * (v ^ (a - 1) * Real.exp (-(s.re * v))) = v ^ a * Real.exp (-(s.re * v)) := by
            rw [← mul_assoc, e]
        _ ≤ v ^ a * Real.exp (-(r * v)) := by
            gcongr)
    (integrableOn_rpow_exp ha0 hr a (by linarith))
    (Eventually.of_forall fun v s _ => by
      have h1 : HasDerivAt (fun s : ℂ => -(s * (v:ℂ))) (-(1 * (v:ℂ))) s :=
        ((hasDerivAt_id' s).mul_const (v:ℂ)).neg
      rw [one_mul] at h1
      have := (h1.cexp).const_mul (((v ^ (a - 1) : ℝ) : ℂ))
      convert this using 1; ring)
  exact hmain.2.differentiableAt.differentiableWithinAt

/-- `∫₀^∞ v^{a-1} e^{-sv} dv = (1/s)^a Γ(a)` for `Re s > 0` (analytic continuation). -/
theorem L_eq (ha0 : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    L a s = (1 / s) ^ (a : ℂ) * Complex.Gamma a := by
  set U : Set ℂ := {s : ℂ | 0 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hslit : ∀ s ∈ U, 1 / s ∈ Complex.slitPlane := by
    intro s hs
    left
    have hs0 : s ≠ 0 := fun h0 => by
      simp only [U, mem_setOf_eq, h0, Complex.zero_re] at hs; exact lt_irrefl _ hs
    rw [one_div, Complex.inv_re]
    exact div_pos hs (Complex.normSq_pos.2 hs0)
  have hR : DifferentiableOn ℂ (fun s : ℂ => (1 / s) ^ (a : ℂ) * Complex.Gamma a) U := by
    intro s hs
    have hs0 : s ≠ 0 := fun h0 => by
      simp only [U, mem_setOf_eq, h0, Complex.zero_re] at hs; exact lt_irrefl _ hs
    have h1 : DifferentiableAt ℂ (fun s : ℂ => 1 / s) s := by
      simpa [one_div] using (differentiableAt_inv hs0)
    exact ((h1.cpow (differentiableAt_const _) (hslit s hs)).mul_const _).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ (fun s => L a s - (1 / s) ^ (a : ℂ) * Complex.Gamma a) U :=
    ((differentiableOn_L ha0).sub hR).analyticOnNhd hU
  have hreal : ∀ r : ℝ, 0 < r → L a r = (1 / (r:ℂ)) ^ (a : ℂ) * Complex.Gamma a := by
    intro r hr
    have := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (a:ℂ)) (by simpa using ha0) hr
    rw [← this]
    unfold L
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    rw [Complex.ofReal_cpow (le_of_lt hv)]
    push_cast; ring_nf
  have h1U : (1:ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1:ℂ), L a z - (1 / z) ^ (a : ℂ) * Complex.Gamma a = 0 := by
    rw [Filter.frequently_iff]
    intro W hW
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hW
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), hball ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have : ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    · intro h
      have := congrArg Complex.re h
      simp at this; linarith
    · rw [hreal _ (by positivity), sub_self]
  have := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hUc h1U hfreq hs
  simpa [sub_eq_zero] using this

lemma integrable_L_integrand (ha0 : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun v : ℝ => ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-(s * v))) (Ioi 0) := by
  have h1 : ContinuousOn (fun v : ℝ => ((v ^ (a - 1) : ℝ) : ℂ)) (Ioi 0) := fun v hv =>
    (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hv)))).continuousWithinAt
  have h2 : Continuous fun v : ℝ => Complex.exp (-(s * v)) := by fun_prop
  refine (integrableOn_rpow_exp ha0 (b := s.re) hs (a - 1) (by linarith)).mono'
    ((h1.mul h2.continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hv) _),
    norm_cexp_neg_mul]

lemma integrable_D_integrand (ha0 : 0 < a) (ha1 : a < 1) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun v : ℝ => ((h a v : ℝ) : ℂ) * Complex.exp (-(s * v))) (Ioi 0) := by
  have hexp_int : IntegrableOn (fun x : ℝ => Real.exp (-(s.re * x))) (Ioi 0) := by
    have := exp_neg_integrableOn_Ioi 0 hs
    simpa [neg_mul] using this
  have hm : AEStronglyMeasurable (fun v : ℝ => ((h a v : ℝ) : ℂ) * Complex.exp (-(s * v)))
      (volume.restrict (Ioi 0)) :=
    ((Complex.continuous_ofReal.comp_continuousOn continuousOn_h).mul
      (by fun_prop : Continuous fun v : ℝ => Complex.exp (-(s * v))).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  refine hexp_int.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_neg_mul]
  calc |h a x| * Real.exp (-(s.re * x)) ≤ 1 * Real.exp (-(s.re * x)) := by
        gcongr; exact abs_h_le_one ha0 ha1 (le_of_lt hx)
    _ = _ := one_mul _

lemma image_exp_neg : (fun v : ℝ => Real.exp (-v)) '' Ioi 0 = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Real.exp_pos _, ?_⟩
    have := Real.exp_lt_exp.2 (show -v < 0 by have : 0 < v := hv; linarith)
    rwa [Real.exp_zero] at this
  · rintro ⟨h0, h1⟩
    refine ⟨-Real.log x, ?_, ?_⟩
    · show 0 < -Real.log x
      have := Real.log_neg h0 h1; linarith
    · simp [Real.exp_log h0]

/-- The Beta integral in exponential variables. -/
lemma betaIntegral_eq (ha0 : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    Complex.betaIntegral s a =
      ∫ v in Ioi (0:ℝ), (((1 - Real.exp (-v)) ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-(s * v)) := by
  unfold Complex.betaIntegral
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← image_exp_neg]
  rw [integral_image_eq_integral_abs_deriv_smul (f := fun v : ℝ => Real.exp (-v)) measurableSet_Ioi
    (f' := fun v => -Real.exp (-v))
    (fun v _ => ((Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v)).hasDerivWithinAt
      |>.congr_deriv (by ring))
    (fun v _ w _ hvw => by simpa using hvw)
    (fun t : ℝ => (t:ℂ) ^ (s - 1) * (1 - (t:ℂ)) ^ ((a:ℂ) - 1))]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv0 : 0 < v := hv
  have hw : 0 < 1 - Real.exp (-v) := one_sub_exp_pos hv0
  simp only [abs_neg, abs_of_pos (Real.exp_pos _), Complex.real_smul]
  have e1 : ((Real.exp (-v) : ℝ) : ℂ) ^ (s - 1) = Complex.exp ((s - 1) * ((-v : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos _).ne'),
      ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, mul_comm]
  have e2 : (1 - ((Real.exp (-v) : ℝ) : ℂ)) ^ ((a:ℂ) - 1) = (((1 - Real.exp (-v)) ^ (a - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hw.le]; push_cast; ring_nf
  rw [e1, e2, Complex.ofReal_exp]
  have e3 : Complex.exp ((-v : ℝ) : ℂ) * (Complex.exp ((s - 1) * ((-v : ℝ) : ℂ)))
      = Complex.exp (-(s * v)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← e3]; ring

/-- **Beta decomposition** `B(s,a) = Γ(a)(1/s)^a + D(s)`. -/
theorem betaIntegral_decomp (ha0 : 0 < a) (ha1 : a < 1) {s : ℂ} (hs : 0 < s.re) :
    Complex.betaIntegral s a = (1 / s) ^ (a : ℂ) * Complex.Gamma a + D a s := by
  rw [betaIntegral_eq ha0 hs, ← L_eq ha0 hs, L, D,
    ← integral_add (integrable_L_integrand ha0 hs) (integrable_D_integrand ha0 ha1 hs)]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  simp only [h]; push_cast; ring

end InverseProblemsLean.GammaVertical
