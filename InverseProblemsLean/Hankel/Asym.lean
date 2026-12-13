import InverseProblemsLean.Hankel.Sector
import InverseProblemsLean.Hankel.SmallAlpha
import InverseProblemsLean.Hankel.MellinRot

/-! # Asymptotic expansion of the Mittag-Leffler function in a sector

* `HF_lines`: for `p > 0`, `π/2 < θ ≤ π`,
  `-∫_ℝ e^{e^w} e^{pw}|_{w=v-iθ} dv + ∫_ℝ e^{e^w} e^{pw}|_{w=v+iθ} dv = 2πi/Γ(1-p)`.
* `ML_asym`: for `0 < α < 1`, `0 < δ ≤ απ`, `|arg z| ≥ απ/2 + δ` and every `m`,
  `|E_α(z) + Σ_{k=1}^m z^{-k}/Γ(1-αk)| ≤ Γ((m+1)α) κ₀^{-(m+1)α} / (π sin(δ/2) |z|^{m+1})`,
  `κ₀ = sin(δ/(2α))` (Podlubny Thm 1.4 with explicit constants). -/

open Complex MeasureTheory Set Filter Topology intervalIntegral

namespace InverseProblemsLean.Hankel

lemma norm_HF_p (p : ℝ) (w : ℂ) :
    ‖HF (1 - (p : ℂ)) w‖ = Real.exp (Real.exp w.re * Real.cos w.im + p * w.re) := by
  rw [norm_HF]; congr 1; simp

lemma tendsto_gκ_atTop {p κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun x : ℝ => Real.exp (-κ * Real.exp x + p * x)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun x => (Real.exp_pos _).le) ?_
    Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [eventually_ge_atTop (2 * (1 + |p|) / κ), eventually_ge_atTop 0] with x hx hx0
  apply Real.exp_le_exp.2
  have h1 := Real.quadratic_le_exp_of_nonneg hx0
  have h2 : 2 * (1 + |p|) ≤ κ * x := by rw [div_le_iff₀ hκ] at hx; linarith
  have h3 : p * x ≤ |p| * x := mul_le_mul_of_nonneg_right (le_abs_self p) hx0
  nlinarith [mul_le_mul_of_nonneg_left h1 hκ.le, sq_nonneg x]

/-- The Hankel moments along two horizontal lines. -/
theorem HF_lines {p θ : ℝ} (hp : 0 < p) (hθ1 : Real.pi / 2 < θ) (hθ2 : θ ≤ Real.pi) :
    -(∫ v : ℝ, HF (1 - (p : ℂ)) (v + ((-θ : ℝ) : ℂ) * I)) + ∫ v : ℝ, HF (1 - (p : ℂ)) (v + (θ : ℂ) * I) =
      2 * Real.pi * I / Gamma (1 - (p : ℂ)) := by
  set f := HF (1 - (p : ℂ)) with hf
  set κ := -Real.cos θ
  have hκ : 0 < κ := by
    simp only [κ]
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hθ2 hθ1
    rw [Real.cos_pi_div_two] at this; linarith
  have hθ0 : 0 < θ := by linarith [Real.pi_pos]
  set G : ℝ → ℝ := fun x => Real.exp (-κ * Real.exp x + p * x)
  have hGi : Integrable G := integrable_gκ hp hκ
  have hG0 : Tendsto G atTop (𝓝 0) := tendsto_gκ_atTop hκ
  have hfd : Differentiable ℂ f := differentiable_HF _
  have hbound : ∀ y₁ y₂ : ℝ, (∀ y ∈ Icc y₁ y₂, Real.cos y ≤ -κ) →
      ∀ x : ℝ, ∀ y ∈ Icc y₁ y₂, ‖f (x + y * I)‖ ≤ G x := by
    intro y₁ y₂ hcos x y hy
    rw [hf, norm_HF_p]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    apply Real.exp_le_exp.2
    have := hcos y hy
    nlinarith [Real.exp_pos x]
  have hline : ∀ c' : ℝ, Real.cos c' = -κ → ∀ v : ℝ, ‖f (v + c' * I)‖ = G v := by
    intro c' hc v
    rw [hf, norm_HF_p]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, hc, G]
    ring_nf
  have hray_i : ∀ c' : ℝ, Real.cos c' = -κ → Integrable fun v : ℝ => f (v + c' * I) := by
    intro c' hc
    refine hGi.mono' (hfd.continuous.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun v => (hline c' hc v).le)
  have hcθ : Real.cos θ = -κ := by simp only [κ, neg_neg]
  have hcθ' : Real.cos (-θ) = -κ := by rw [Real.cos_neg]; exact hcθ
  -- for every `a`, the rotated Hankel integral equals `2πi/Γ(1-p)`
  have hrot : ∀ a : ℝ, HIntθ f θ a = 2 * Real.pi * I / Gamma (1 - (p : ℂ)) := by
    intro a
    have hGa : IntegrableOn G (Ioi a) := hGi.integrableOn
    have hcont : ∀ y₁ y₂ : ℝ, ContinuousOn f {w | a ≤ w.re ∧ y₁ ≤ w.im ∧ w.im ≤ y₂} :=
      fun _ _ => hfd.continuous.continuousOn
    have hrect : ∀ y₁ y₂ : ℝ, ∀ R, a ≤ R → DifferentiableOn ℂ f (Rct ⟨a, y₁⟩ ⟨R, y₂⟩) :=
      fun _ _ _ _ => hfd.differentiableOn
    have hup := rotate_rays (f := f) (b := a) hθ2 (hrect θ Real.pi) hGa hG0
      (fun x _ y hy => hbound θ Real.pi (fun y hy => by
        have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hy.1]) hy.2 hy.1
        simp only [κ]; linarith) x y hy) (hcont _ _)
    have hlo := rotate_rays (f := f) (b := a) (show -Real.pi ≤ -θ by linarith)
      (hrect (-Real.pi) (-θ)) hGa hG0
      (fun x _ y hy => hbound (-Real.pi) (-θ) (fun y hy => by
        have h := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hy.2]) (by linarith [hy.1])
          (show θ ≤ -y by linarith [hy.2])
        rw [Real.cos_neg] at h; simp only [κ]; linarith) x y hy) (hcont _ _)
    have hii : ∀ u v : ℝ, IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume u v :=
      fun u v => (hfd.continuous.comp (by fun_prop)).intervalIntegrable u v
    have hadd : ∫ y in (-Real.pi)..Real.pi, f (a + y * I) =
        (∫ y in (-Real.pi)..(-θ), f (a + y * I)) + (∫ y in (-θ)..θ, f (a + y * I)) +
          ∫ y in θ..Real.pi, f (a + y * I) := by
      rw [integral_add_adjacent_intervals (hii _ _) (hii _ _),
        integral_add_adjacent_intervals (hii _ _) (hii _ _)]
    have hH := HInt_eq (1 - (p : ℂ)) a
    unfold HInt at hH
    rw [← hf, hadd] at hH
    unfold HIntθ
    rw [← hH]
    push_cast at hup hlo ⊢
    linear_combination hlo + hup
  -- the limit `a → -∞`
  have hvert : Tendsto (fun a : ℝ => I * ∫ y in (-θ)..θ, f (a + y * I)) atBot (𝓝 0) := by
    have hlim : Tendsto (fun a : ℝ => (2 * θ) * (Real.exp 1 * Real.exp (p * a))) atBot (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hp)).const_mul
        (2 * θ * Real.exp 1)
      simp only [mul_zero] at this
      refine this.congr fun a => ?_
      simp only [Function.comp_apply, id]; ring
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_le_atBot 0] with a ha
    rw [norm_mul, norm_I, one_mul]
    have hb : ∀ y ∈ uIoc (-θ) θ, ‖f (a + y * I)‖ ≤ Real.exp 1 * Real.exp (p * a) := by
      intro y _
      rw [hf, norm_HF_p, Real.exp_add]
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      calc Real.exp a * Real.cos y ≤ Real.exp a * 1 :=
            mul_le_mul_of_nonneg_left (Real.cos_le_one y) (Real.exp_pos a).le
        _ ≤ 1 := by rw [mul_one]; exact Real.exp_le_one_iff.2 ha
    refine (norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
    rw [abs_of_pos (show (0:ℝ) < θ - -θ by linarith)]
    ring
  have hT : Tendsto (fun a => HIntθ f θ a) atBot
      (𝓝 (-(∫ v : ℝ, f (v + ((-θ : ℝ) : ℂ) * I)) + 0 + ∫ v : ℝ, f (v + (θ : ℂ) * I))) := by
    have hr1 := (aecover_Ioi (μ := volume) (l := atBot) (a := id) tendsto_id).integral_tendsto_of_countably_generated
      (hray_i _ hcθ')
    have hr2 := (aecover_Ioi (μ := volume) (l := atBot) (a := id) tendsto_id).integral_tendsto_of_countably_generated
      (hray_i _ hcθ)
    exact (hr1.neg.add hvert).add hr2
  have hc' : Tendsto (fun a => HIntθ f θ a) atBot (𝓝 (2 * Real.pi * I / Gamma (1 - (p : ℂ)))) := by
    simp_rw [hrot]; exact tendsto_const_nhds
  have := tendsto_nhds_unique hT hc'
  rw [add_zero] at this
  exact this

lemma geom_expand {u z : ℂ} (hz : z ≠ 0) (hu : u - z ≠ 0) (m : ℕ) :
    u / (u - z) = -(∑ k ∈ Finset.range m, (u / z) ^ (k + 1)) + (u / z) ^ m * (u / (u - z)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have e : (u / z) ^ m * (u / (u - z)) =
        -(u / z) ^ (m + 1) + (u / z) ^ (m + 1) * (u / (u - z)) := by
      rw [pow_succ]; field_simp; ring
    calc u / (u - z) = -(∑ k ∈ Finset.range m, (u / z) ^ (k + 1)) + (u / z) ^ m * (u / (u - z)) := ih
      _ = _ := by rw [e]; ring

/-- **Asymptotic expansion of `E_α` in the sector `|arg z| ≥ απ/2 + δ`**, explicit remainder. -/
theorem ML_asym {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ α * Real.pi)
    {z : ℂ} (hz : z ≠ 0) (hz' : α * Real.pi / 2 + δ ≤ |arg z|) (m : ℕ) :
    ‖InverseProblemsLean.Fractional.mittagLeffler α 1 z +
        ∑ k ∈ Finset.range m, (z ^ (k + 1))⁻¹ / Gamma (1 - ((((k + 1 : ℕ) : ℝ) * α : ℝ) : ℂ))‖ ≤
      Real.Gamma ((m + 1) * α) * Real.sin (δ / (2 * α)) ^ (-((m + 1) * α)) /
        (Real.pi * Real.sin (δ / 2) * ‖z‖ ^ (m + 1)) := by
  have hpi := Real.pi_pos
  set κ0 := Real.sin (δ / (2 * α))
  have hκ0 : 0 < κ0 := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by rw [div_lt_iff₀ (by positivity)]; nlinarith)
  set s0 := Real.sin (δ / 2)
  have hs0 : 0 < s0 := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  set χ := arg z
  set r := ‖z‖
  have hr : 0 < r := norm_pos_iff.2 hz
  have hχ : |χ| ≤ Real.pi := abs_arg_le_pi z
  set θ := min Real.pi ((|χ| - δ / 2) / α)
  have hθlow : Real.pi / 2 + δ / (2 * α) ≤ θ := by
    refine le_min ?_ ?_
    · rw [show Real.pi / 2 + δ / (2 * α) = (α * Real.pi + δ) / (2 * α) by field_simp]
      rw [div_le_iff₀ (by positivity)]; nlinarith
    · rw [le_div_iff₀ hα]; field_simp; nlinarith
  have hθ1 : Real.pi / 2 < θ :=
    lt_of_lt_of_le (by linarith [show 0 < δ / (2 * α) by positivity]) hθlow
  have hθ2 : θ ≤ Real.pi := min_le_left _ _
  have hαθ : α * θ ≤ |χ| - δ / 2 := by
    have := min_le_right Real.pi ((|χ| - δ / 2) / α)
    calc α * θ ≤ α * ((|χ| - δ / 2) / α) := mul_le_mul_of_nonneg_left this hα.le
      _ = |χ| - δ / 2 := by field_simp
  set c := r * s0
  have hc : 0 < c := mul_pos hr hs0
  have hden : ∀ w : ℂ, |w.im| ≤ θ → c ≤ ‖cexp (α * w) - z‖ := by
    intro w hw
    have hφ : |α * w.im| ≤ |χ| - δ / 2 := by
      rw [abs_mul, abs_of_pos hα]; exact (mul_le_mul_of_nonneg_left hw hα.le).trans hαθ
    have hΔ1 : δ / 2 ≤ |α * w.im - χ| := by
      have := abs_sub_abs_le_abs_sub χ (α * w.im); rw [abs_sub_comm] at this; linarith
    have hΔ2 : |α * w.im - χ| ≤ 2 * Real.pi - δ / 2 := by
      have := abs_sub (α * w.im) χ; linarith
    have hcos := cos_le_of_abs (by positivity) (by linarith) hΔ1 hΔ2
    have hc0 : 0 ≤ Real.cos (δ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by nlinarith⟩
    have hsq := normSq_exp_sub α w z
    have hρ := Real.exp_pos (α * w.re)
    rw [← sq_le_sq₀ hc.le (norm_nonneg _), hsq]
    have hcs := Real.sin_sq_add_cos_sq (δ / 2)
    simp only [c, s0, χ, r] at *
    nlinarith [sq_nonneg (Real.exp (α * w.re) - ‖z‖ * Real.cos (δ / 2)),
      mul_le_mul_of_nonneg_left hcos (mul_nonneg hρ.le hr.le)]
  have hE := ML_nopole hα hθ1 hθ2 hc hden
  set κ := -Real.cos θ
  have hκ : κ0 ≤ κ := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hθ2 hθlow
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
    simp only [κ, κ0]; linarith
  have hκpos : 0 < κ := lt_of_lt_of_le hκ0 hκ
  have hθ0 : 0 < θ := by linarith
  -- notation
  set pk : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ) * α
  have hpk : ∀ k, 0 < pk k := fun k => by simp only [pk]; positivity
  set a : ℕ → ℂ := fun k => (z ^ (k + 1))⁻¹
  set R : ℂ → ℂ := fun w => cexp (α * w) ^ m * Phi α z w
  -- pointwise decomposition in the strip
  have hdec : ∀ w : ℂ, |w.im| ≤ θ → Phi α z w =
      -(∑ k ∈ Finset.range m, a k * HF (1 - (pk k : ℂ)) w) + (z ^ m)⁻¹ * R w := by
    intro w hw
    set u := cexp (α * w)
    have hu : u - z ≠ 0 := by
      intro h; have := hden w hw; rw [h, norm_zero] at this; linarith
    have hP : Phi α z w = cexp (cexp w) * (u / (u - z)) := by unfold Phi; ring
    have hH : ∀ k, HF (1 - (pk k : ℂ)) w = cexp (cexp w) * u ^ (k + 1) := by
      intro k; unfold HF
      rw [← Complex.exp_nat_mul]; congr 2; simp only [pk]; push_cast; ring
    have h1 : ∑ k ∈ Finset.range m, cexp (cexp w) * (u / z) ^ (k + 1) =
        ∑ k ∈ Finset.range m, a k * HF (1 - (pk k : ℂ)) w :=
      Finset.sum_congr rfl fun k _ => by rw [hH k, div_pow]; simp only [a]; ring
    have h2 : R w = u ^ m * (cexp (cexp w) * (u / (u - z))) := by simp only [R]; rw [hP]
    rw [hP, geom_expand hz hu m, mul_add, mul_neg, Finset.mul_sum, h1, h2, div_pow]
    ring
  -- line bounds
  have hcos_line : ∀ c' : ℝ, |c'| = θ → Real.cos c' = -κ := by
    intro c' hc'
    rcases abs_eq hθ0.le |>.1 hc' with h' | h'
    · rw [h']; simp only [κ, neg_neg]
    · rw [h', Real.cos_neg]; simp only [κ, neg_neg]
  have him : ∀ c' v : ℝ, ((v : ℂ) + c' * I).im = c' := fun c' v => by simp
  have hre : ∀ c' v : ℝ, ((v : ℂ) + c' * I).re = v := fun c' v => by simp
  have hHF_int : ∀ k, ∀ c' : ℝ, |c'| = θ →
      Integrable fun v : ℝ => HF (1 - (pk k : ℂ)) (v + c' * I) := by
    intro k c' hc'
    refine (integrable_gκ (hpk k) hκpos).mono'
      ((differentiable_HF _).continuous.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun v => le_of_eq ?_)
    rw [norm_HF_p, him, hre, hcos_line c' hc']; ring_nf
  have hRb : ∀ c' : ℝ, |c'| = θ → ∀ v : ℝ,
      ‖R (v + c' * I)‖ ≤ Real.exp (-κ * Real.exp v + ((m + 1) * α) * v) / c := by
    intro c' hc' v
    have n1 : ‖cexp (α * ((v : ℂ) + c' * I))‖ = Real.exp (α * v) := by
      rw [norm_exp]; congr 1; simp
    have n2 : ‖cexp (cexp ((v : ℂ) + c' * I))‖ = Real.exp (Real.exp v * -κ) := by
      rw [norm_exp, exp_re, hre, him, hcos_line c' hc']
    have hd := hden ((v : ℂ) + c' * I) (by rw [him, hc'])
    have hpos : 0 < ‖cexp (↑α * (↑v + ↑c' * I)) - z‖ := lt_of_lt_of_le hc hd
    have hR : ‖R (v + c' * I)‖ = Real.exp (α * v) ^ m *
        (Real.exp (Real.exp v * -κ) * Real.exp (α * v) / ‖cexp (↑α * (↑v + ↑c' * I)) - z‖) := by
      simp only [R]; unfold Phi
      rw [norm_mul, norm_pow, norm_div, norm_mul, n1, n2]
    rw [hR, show Real.exp (-κ * Real.exp v + ((m + 1) * α) * v) =
      Real.exp (α * v) ^ m * (Real.exp (Real.exp v * -κ) * Real.exp (α * v)) by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring]
    rw [show Real.exp (α * v) ^ m * (Real.exp (Real.exp v * -κ) * Real.exp (α * v)) / c =
      Real.exp (α * v) ^ m * (Real.exp (Real.exp v * -κ) * (Real.exp (α * v) / c)) by ring,
      mul_div_assoc (Real.exp (Real.exp v * -κ))]
    gcongr
  have hR_int : ∀ c' : ℝ, |c'| = θ → Integrable fun v : ℝ => R (v + c' * I) := by
    intro c' hc'
    refine ((integrable_gκ (by positivity : 0 < (m + 1) * α) hκpos).div_const c).mono' ?_
      (Eventually.of_forall (hRb c' hc'))
    have h1 : Continuous fun v : ℝ => cexp (cexp ((v : ℂ) + c' * I)) * cexp (α * ((v : ℂ) + c' * I)) := by
      fun_prop
    have h2 : Continuous fun v : ℝ => cexp (α * ((v : ℂ) + c' * I)) - z := by fun_prop
    have h3 := h1.div h2 fun v h => by
      have := hden ((v : ℂ) + c' * I) (by rw [him, hc']); rw [h, norm_zero] at this; linarith
    have h4 : Continuous fun v : ℝ => cexp (α * ((v : ℂ) + c' * I)) ^ m := by fun_prop
    exact (h4.mul h3).aestronglyMeasurable
  have hRnorm : ∀ c' : ℝ, |c'| = θ → ‖∫ v : ℝ, R (v + c' * I)‖ ≤
      Real.Gamma ((m + 1) * α) * κ ^ (-((m + 1) * α)) / c := by
    intro c' hc'
    refine (norm_integral_le_of_norm_le
      ((integrable_gκ (by positivity : 0 < (m + 1) * α) hκpos).div_const c)
      (Eventually.of_forall (hRb c' hc'))).trans (le_of_eq ?_)
    rw [MeasureTheory.integral_div, integral_gκ (by positivity) hκpos]
  -- integrate the decomposition along a line
  have hline : ∀ c' : ℝ, |c'| = θ → ∫ v : ℝ, Phi α z (v + c' * I) =
      -(∑ k ∈ Finset.range m, a k * ∫ v : ℝ, HF (1 - (pk k : ℂ)) (v + c' * I)) +
        (z ^ m)⁻¹ * ∫ v : ℝ, R (v + c' * I) := by
    intro c' hc'
    rw [integral_congr_ae (Eventually.of_forall fun v => hdec _ (by rw [him, hc']))]
    have i1 : Integrable fun v : ℝ => ∑ k ∈ Finset.range m, a k * HF (1 - (pk k : ℂ)) (v + c' * I) :=
      integrable_finsetSum _ fun k _ => (hHF_int k c' hc').const_mul _
    have hadd := integral_add (μ := volume)
      (f := fun v : ℝ => -(∑ k ∈ Finset.range m, a k * HF (1 - (pk k : ℂ)) (v + c' * I)))
      (g := fun v : ℝ => (z ^ m)⁻¹ * R (v + c' * I)) i1.neg ((hR_int c' hc').const_mul _)
    rw [hadd, MeasureTheory.integral_neg,
      integral_finsetSum _ fun k _ => (hHF_int k c' hc').const_mul _, MeasureTheory.integral_const_mul]
    simp_rw [MeasureTheory.integral_const_mul]
  have hθabs : |θ| = θ := abs_of_pos hθ0
  have hθabs' : |(-θ)| = θ := by rw [abs_neg, hθabs]
  have hB := hline (-θ) hθabs'
  have hT := hline θ hθabs
  rw [hB, hT] at hE
  have hmom : ∀ k ∈ Finset.range m,
      a k * (∫ v : ℝ, HF (1 - (pk k : ℂ)) (v + ((-θ : ℝ) : ℂ) * I)) -
        a k * (∫ v : ℝ, HF (1 - (pk k : ℂ)) (v + (θ : ℂ) * I)) =
      -(2 * Real.pi * I * (a k / Gamma (1 - (pk k : ℂ)))) := by
    intro k _
    have := HF_lines (hpk k) hθ1 hθ2
    push_cast at this ⊢
    rw [mul_div_assoc'] at *
    linear_combination (-(a k)) * this
  set S := ∑ k ∈ Finset.range m, a k / Gamma (1 - (pk k : ℂ))
  have hsum : (∑ k ∈ Finset.range m, a k * ∫ v : ℝ, HF (1 - (pk k : ℂ)) (v + ((-θ : ℝ) : ℂ) * I)) -
      (∑ k ∈ Finset.range m, a k * ∫ v : ℝ, HF (1 - (pk k : ℂ)) (v + (θ : ℂ) * I)) =
      -(2 * Real.pi * I * S) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hmom, Finset.sum_neg_distrib, Finset.mul_sum]
  push_cast at hsum
  set RB := ∫ v : ℝ, R (v + ((-θ : ℝ) : ℂ) * I)
  set RT := ∫ v : ℝ, R (v + (θ : ℂ) * I)
  have key : 2 * Real.pi * I * (InverseProblemsLean.Fractional.mittagLeffler α 1 z + S) =
      (z ^ m)⁻¹ * (-RB + RT) := by
    push_cast at hE ⊢
    linear_combination hE + hsum
  have hS : S = ∑ k ∈ Finset.range m, (z ^ (k + 1))⁻¹ / Gamma (1 - ((((k + 1 : ℕ) : ℝ) * α : ℝ) : ℂ)) := rfl
  change ‖InverseProblemsLean.Fractional.mittagLeffler α 1 z + S‖ ≤ _
  have h2π : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_I, mul_one, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs,
      abs_of_pos hpi]
  have hRB := hRnorm (-θ) hθabs'
  have hRT := hRnorm θ hθabs
  set K := Real.Gamma ((m + 1) * α) * κ ^ (-((m + 1) * α)) / c
  have hnorm : 2 * Real.pi * ‖InverseProblemsLean.Fractional.mittagLeffler α 1 z + S‖ ≤ (r ^ m)⁻¹ * (2 * K) := by
    rw [← h2π, ← norm_mul, key, norm_mul, norm_inv, norm_pow]
    gcongr
    exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
  have hκα : κ ^ (-((m + 1) * α)) ≤ κ0 ^ (-((m + 1) * α)) :=
    Real.rpow_le_rpow_of_nonpos hκ0 hκ (by nlinarith)
  have hG : 0 < Real.Gamma ((m + 1) * α) := Real.Gamma_pos_of_pos (by positivity)
  have hrm : 0 < r ^ m := pow_pos hr m
  have h1 : ‖InverseProblemsLean.Fractional.mittagLeffler α 1 z + S‖ ≤ (r ^ m)⁻¹ * K / Real.pi := by
    rw [le_div_iff₀ hpi]; linarith
  refine h1.trans ?_
  simp only [K, c]
  rw [pow_succ]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : Real.Gamma ((m + 1) * α) * κ ^ (-((m + 1) * α)) ≤
      Real.Gamma ((m + 1) * α) * κ0 ^ (-((m + 1) * α)) := mul_le_mul_of_nonneg_left hκα hG.le
  have e : (r ^ m)⁻¹ * (Real.Gamma ((m + 1) * α) * κ ^ (-((m + 1) * α)) / (r * s0)) *
      (Real.pi * s0 * (r ^ m * r)) = Real.Gamma ((m + 1) * α) * κ ^ (-((m + 1) * α)) * Real.pi := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right this hpi.le

/-- **Asymptotics of `E_α` along a rotated ray**, in the form with our explicit constant: for
`g(z) = e^{z/2} E_α(-e^{iβ} e^z)`, `z ∈ ℝ`,
`|g(z) - Σ_{k=1}^m (-1)^{k+1} e^{-ikβ} e^{-(k-1/2)z}/Γ(1-αk)| ≤ K_m e^{-(m+1/2)z}`,
`K_m = Γ((m+1)α) κ₀^{-(m+1)α}/(π sin(δ/2))`, `δ = min(π - απ/2 - |β|, απ)`, `κ₀ = sin(δ/(2α))`. -/
theorem ml_ray_asym {α β : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : |β| < Real.pi - α * Real.pi / 2)
    (m : ℕ) (z : ℝ) :
    ‖cexp ((z : ℂ) / 2) * InverseProblemsLean.Fractional.mittagLeffler α 1 (-(cexp (β * I) * Real.exp z)) -
        ∑ k ∈ Finset.range m, (-1) ^ k * cexp (-(((k + 1 : ℕ) : ℂ) * β * I)) /
          Gamma (1 - ((((k + 1 : ℕ) : ℝ) * α : ℝ) : ℂ)) * Real.exp (-((k + 1 : ℝ) - 1 / 2) * z)‖ ≤
      Real.Gamma ((m + 1) * α) *
        Real.sin (min (Real.pi - α * Real.pi / 2 - |β|) (α * Real.pi) / (2 * α)) ^ (-((m + 1) * α)) /
        (Real.pi * Real.sin (min (Real.pi - α * Real.pi / 2 - |β|) (α * Real.pi) / 2)) *
        Real.exp (-((m : ℝ) + 1 / 2) * z) := by
  have hpi := Real.pi_pos
  set δ := min (Real.pi - α * Real.pi / 2 - |β|) (α * Real.pi)
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hβπ : |β| < Real.pi := by nlinarith
  set Z : ℂ := -(cexp (β * I) * Real.exp z)
  have hZ' : Z = -(((Real.exp z : ℝ) : ℂ) * cexp (β * I)) := by simp only [Z]; ring
  have hZ0 : Z ≠ 0 := by
    rw [hZ']; exact neg_ne_zero.2 (mul_ne_zero (ofReal_ne_zero.2 (Real.exp_pos z).ne')
      (Complex.exp_ne_zero _))
  have harg : α * Real.pi / 2 + δ ≤ |arg Z| := by
    rw [hZ', abs_arg_neg (Real.exp_pos z) hβπ]
    have := min_le_left (Real.pi - α * Real.pi / 2 - |β|) (α * Real.pi); linarith
  have hnZ : ‖Z‖ = Real.exp z := by
    rw [hZ', norm_neg, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos z)]
  have h := ML_asym hα hα1 hδ0 (min_le_right _ _) hZ0 harg m
  rw [hnZ] at h
  -- the terms
  have hterm : ∀ k : ℕ, cexp ((z : ℂ) / 2) * (Z ^ (k + 1))⁻¹ =
      -((-1) ^ k * cexp (-(((k + 1 : ℕ) : ℂ) * β * I)) * Real.exp (-((k + 1 : ℝ) - 1 / 2) * z)) := by
    intro k
    have hp : Z ^ (k + 1) = (-1) ^ (k + 1) * (cexp (((k + 1 : ℕ) : ℂ) * β * I) *
        cexp (((k + 1 : ℕ) : ℂ) * z)) := by
      simp only [Z]
      rw [neg_pow, mul_pow, ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 2 <;> push_cast <;> ring_nf
    rw [hp]
    have e1 : cexp ((z : ℂ) / 2) * (cexp (((k + 1 : ℕ) : ℂ) * z))⁻¹ =
        (Real.exp (-((k + 1 : ℝ) - 1 / 2) * z) : ℂ) := by
      rw [← Complex.exp_neg, ← Complex.exp_add, ofReal_exp]; congr 1; push_cast; ring
    have e2 : (cexp (((k + 1 : ℕ) : ℂ) * β * I))⁻¹ = cexp (-(((k + 1 : ℕ) : ℂ) * β * I)) := by
      rw [Complex.exp_neg]
    rw [mul_inv, mul_inv, ← e2, ← e1, pow_succ, mul_inv]
    have : ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k := by
      rw [← inv_pow, inv_neg, inv_one]
    rw [this]; ring
  have hsum : cexp ((z : ℂ) / 2) * (InverseProblemsLean.Fractional.mittagLeffler α 1 Z +
      ∑ k ∈ Finset.range m, (Z ^ (k + 1))⁻¹ / Gamma (1 - ((((k + 1 : ℕ) : ℝ) * α : ℝ) : ℂ))) =
      cexp ((z : ℂ) / 2) * InverseProblemsLean.Fractional.mittagLeffler α 1 Z -
        ∑ k ∈ Finset.range m, (-1) ^ k * cexp (-(((k + 1 : ℕ) : ℂ) * β * I)) /
          Gamma (1 - ((((k + 1 : ℕ) : ℝ) * α : ℝ) : ℂ)) * Real.exp (-((k + 1 : ℝ) - 1 / 2) * z) := by
    rw [mul_add, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_div_assoc, hterm k]; ring
  rw [← hsum, norm_mul]
  have hn : ‖cexp ((z : ℂ) / 2)‖ = Real.exp (z / 2) := by
    rw [norm_exp]; congr 1; simp
  rw [hn]
  have hE : Real.exp (-((m : ℝ) + 1 / 2) * z) = Real.exp (z / 2) / Real.exp z ^ (m + 1) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_sub]; congr 1; push_cast; ring
  rw [hE]
  calc Real.exp (z / 2) * ‖_‖ ≤ Real.exp (z / 2) * (Real.Gamma ((m + 1) * α) *
        Real.sin (δ / (2 * α)) ^ (-((m + 1) * α)) / (Real.pi * Real.sin (δ / 2) * Real.exp z ^ (m + 1))) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by field_simp

end InverseProblemsLean.Hankel
