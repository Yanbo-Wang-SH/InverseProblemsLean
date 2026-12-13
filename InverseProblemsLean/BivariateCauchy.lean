import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Bivariate Cauchy estimates

Let `f(w,v)` be continuous on the closed bidisc `|w| ≤ r₁, |v| ≤ r₂`, holomorphic in each
variable separately (in the sense of `DiffContOnCl`), and bounded by `M` on the torus
`|w| = r₁, |v| = r₂`. Then
`f(ζ,χ) = ∑_{a,g} c_{ag} ζ^a χ^g` on the open bidisc, with `|c_{ag}| ≤ M r₁^{-a} r₂^{-g}`.
Typical use: the expansion of `1 - 4p²/P²`. -/

open MeasureTheory Set Metric Complex Real Filter

namespace InverseProblemsLean.BivariateCauchy

variable {f : ℂ → ℂ → ℂ} {r₁ r₂ M : ℝ}

/-- Inner Cauchy coefficient integral. -/
noncomputable def Gin (f : ℂ → ℂ → ℂ) (r₂ : ℝ) (g : ℕ) (w : ℂ) : ℂ :=
  ∮ v in C(0, r₂), (v⁻¹) ^ g • v⁻¹ • f w v

/-- The double Cauchy coefficient. -/
noncomputable def coef (f : ℂ → ℂ → ℂ) (r₁ r₂ : ℝ) (a g : ℕ) : ℂ :=
  ((2 * π * I)⁻¹) ^ 2 * ∮ w in C(0, r₁), (w⁻¹) ^ a • w⁻¹ • Gin f r₂ g w

lemma circleIntegral_pow_smul (F : ℂ → ℂ) (R : ℝ) (x : ℂ) (n : ℕ) :
    (∮ z in C(0, R), (x / (z - 0)) ^ n • (z - 0)⁻¹ • F z)
      = x ^ n * ∮ z in C(0, R), (z⁻¹) ^ n • z⁻¹ • F z := by
  rw [← smul_eq_mul, ← circleIntegral.integral_smul]
  congr 1; ext z
  simp only [sub_zero, smul_eq_mul, div_eq_mul_inv, mul_pow]; ring

/-- One-variable expansion with explicit coefficients. -/
lemma hasSum_one_var {F : ℂ → ℂ} {R : ℝ} (hF : DiffContOnCl ℂ F (ball 0 R)) {x : ℂ}
    (hx : x ∈ ball (0:ℂ) R) :
    HasSum (fun n : ℕ => x ^ n * ((2 * π * I)⁻¹ * ∮ z in C(0, R), (z⁻¹) ^ n • z⁻¹ • F z))
      (F x) := by
  have hR : 0 < R := pos_of_mem_ball hx
  have hci : CircleIntegrable F 0 R := by
    apply ContinuousOn.circleIntegrable hR.le
    have := hF.continuousOn
    rw [closure_ball _ hR.ne'] at this
    exact this.mono sphere_subset_closedBall
  have hx' : ‖x‖ < R := by simpa using hx
  have h := (hasSum_two_pi_I_cauchyPowerSeries_integral hci hx').const_smul (2 * π * I)⁻¹
  rw [zero_add, hF.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hx] at h
  refine h.congr_fun fun n => ?_
  rw [smul_eq_mul, circleIntegral_pow_smul]; ring

lemma norm_Gin_le (hr₂ : 0 < r₂) {w : ℂ} (hM : ∀ v ∈ sphere (0:ℂ) r₂, ‖f w v‖ ≤ M) (g : ℕ) :
    ‖Gin f r₂ g w‖ ≤ 2 * π * M * (r₂⁻¹) ^ g := by
  have h := circleIntegral.norm_integral_le_of_norm_le_const (c := 0) hr₂.le
    (f := fun v => (v⁻¹) ^ g • v⁻¹ • f w v) (C := (r₂⁻¹) ^ g * r₂⁻¹ * M) (fun v hv => by
      have hv' : ‖v‖ = r₂ := by simpa using hv
      simp only [smul_eq_mul, norm_mul, norm_pow, norm_inv, hv']
      have := hM v hv
      calc (r₂⁻¹) ^ g * (r₂⁻¹ * ‖f w v‖) ≤ (r₂⁻¹) ^ g * (r₂⁻¹ * M) := by gcongr
        _ = _ := by ring)
  refine h.trans (le_of_eq ?_)
  field_simp

/-- Continuity of the torus parametrisation of `f`. -/
lemma continuous_torus (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hc : ContinuousOn (Function.uncurry f) (closedBall 0 r₁ ×ˢ closedBall 0 r₂)) :
    Continuous fun p : ℝ × ℝ => f (circleMap 0 r₁ p.1) (circleMap 0 r₂ p.2) := by
  have : (fun p : ℝ × ℝ => f (circleMap 0 r₁ p.1) (circleMap 0 r₂ p.2)) =
      Function.uncurry f ∘ fun p : ℝ × ℝ => (circleMap 0 r₁ p.1, circleMap 0 r₂ p.2) := rfl
  rw [this]
  refine hc.comp_continuous (by fun_prop) fun p => ⟨?_, ?_⟩
  · exact sphere_subset_closedBall (circleMap_mem_sphere 0 hr₁ _)
  · exact sphere_subset_closedBall (circleMap_mem_sphere 0 hr₂ _)

lemma continuous_Gin (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂)
    (hc : ContinuousOn (Function.uncurry f) (closedBall 0 r₁ ×ˢ closedBall 0 r₂)) (g : ℕ) :
    Continuous fun θ => Gin f r₂ g (circleMap 0 r₁ θ) := by
  have hF0 := continuous_torus hr₁ hr₂.le hc
  have hinv : Continuous fun p : ℝ × ℝ => (circleMap 0 r₂ p.2)⁻¹ :=
    ((continuous_circleMap 0 r₂).comp continuous_snd).inv₀
      fun p => circleMap_ne_center hr₂.ne'
  have hcm : Continuous fun p : ℝ × ℝ => deriv (circleMap 0 r₂) p.2 := by
    simp only [deriv_circleMap]
    exact ((continuous_circleMap 0 r₂).comp continuous_snd).mul continuous_const
  have hG : Continuous (Function.uncurry fun (θ φ : ℝ) => deriv (circleMap 0 r₂) φ •
      ((circleMap 0 r₂ φ)⁻¹ ^ g • (circleMap 0 r₂ φ)⁻¹ •
        f (circleMap 0 r₁ θ) (circleMap 0 r₂ φ))) := by
    simp only [smul_eq_mul]
    exact hcm.mul ((hinv.pow g).mul (hinv.mul hF0))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    hG 0 (2 * π)

lemma norm_K : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
    Real.norm_of_nonneg Real.pi_pos.le, mul_one]

/-- **Coefficient bound** `|c_{ag}| ≤ M r₁^{-a} r₂^{-g}`. -/
theorem norm_coef_le (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hM : ∀ w ∈ sphere (0:ℂ) r₁, ∀ v ∈ sphere (0:ℂ) r₂, ‖f w v‖ ≤ M) (a g : ℕ) :
    ‖coef f r₁ r₂ a g‖ ≤ M * (r₁⁻¹) ^ a * (r₂⁻¹) ^ g := by
  have hint := circleIntegral.norm_integral_le_of_norm_le_const (c := 0) hr₁.le
    (f := fun w => (w⁻¹) ^ a • w⁻¹ • Gin f r₂ g w)
    (C := (r₁⁻¹) ^ a * r₁⁻¹ * (2 * π * M * (r₂⁻¹) ^ g)) (fun w hw => by
      have hw' : ‖w‖ = r₁ := by simpa using hw
      simp only [smul_eq_mul, norm_mul, norm_pow, norm_inv, hw']
      have := norm_Gin_le hr₂ (hM w hw) g
      calc (r₁⁻¹) ^ a * (r₁⁻¹ * ‖Gin f r₂ g w‖)
          ≤ (r₁⁻¹) ^ a * (r₁⁻¹ * (2 * π * M * (r₂⁻¹) ^ g)) := by gcongr
        _ = _ := by ring)
  unfold coef
  rw [norm_mul, norm_pow, norm_K]
  calc ((2 * π)⁻¹) ^ 2 * ‖∮ w in C(0, r₁), (w⁻¹) ^ a • w⁻¹ • Gin f r₂ g w‖
      ≤ ((2 * π)⁻¹) ^ 2 * (2 * π * r₁ * ((r₁⁻¹) ^ a * r₁⁻¹ * (2 * π * M * (r₂⁻¹) ^ g))) := by
        gcongr
    _ = _ := by field_simp

/-- **Bivariate Cauchy expansion.** -/
theorem hasSum_bivariate (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hc : ContinuousOn (Function.uncurry f) (closedBall 0 r₁ ×ˢ closedBall 0 r₂))
    (h₁ : ∀ v ∈ ball (0:ℂ) r₂, DiffContOnCl ℂ (fun w => f w v) (ball 0 r₁))
    (h₂ : ∀ w ∈ sphere (0:ℂ) r₁, DiffContOnCl ℂ (f w) (ball 0 r₂))
    (hM : ∀ w ∈ sphere (0:ℂ) r₁, ∀ v ∈ sphere (0:ℂ) r₂, ‖f w v‖ ≤ M)
    {ζ χ : ℂ} (hζ : ζ ∈ ball (0:ℂ) r₁) (hχ : χ ∈ ball (0:ℂ) r₂) :
    HasSum (fun p : ℕ × ℕ => coef f r₁ r₂ p.1 p.2 * ζ ^ p.1 * χ ^ p.2) (f ζ χ) := by
  set K : ℂ := (2 * π * I)⁻¹ with hKdef
  have hζn : ‖ζ‖ < r₁ := by simpa using hζ
  have hχn : ‖χ‖ < r₂ := by simpa using hχ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (circleMap 0 r₁ 0)
    (circleMap_mem_sphere 0 hr₁.le 0) (circleMap 0 r₂ 0) (circleMap_mem_sphere 0 hr₂.le 0))
  -- (2) exchange of the `g`-sum with the outer circle integral
  have hT : HasSum (fun g : ℕ => ∮ w in C(0, r₁), (w - ζ)⁻¹ • (χ ^ g * (K * Gin f r₂ g w)))
      (∮ w in C(0, r₁), (w - ζ)⁻¹ • f w χ) := by
    set q := ‖χ‖ * r₂⁻¹
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by
      simp only [q]; rw [← div_eq_mul_inv, div_lt_one hr₂]; exact hχn
    set B := r₁ * (r₁ - ‖ζ‖)⁻¹ * ((2 * π)⁻¹ * (2 * π * M))
    have hB : 0 ≤ B := by
      have : 0 < r₁ - ‖ζ‖ := by linarith
      positivity
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun g _ => B * q ^ g) (fun g => ?_) (fun g => ?_) ?_ ?_ ?_
    · have h1 := continuous_circleMap_inv (R := r₁) hζ
      have h2 := continuous_Gin hr₁.le hr₂ hc g
      have h3 : Continuous fun θ => deriv (circleMap 0 r₁) θ := by
        simp only [deriv_circleMap]; exact (continuous_circleMap 0 r₁).mul continuous_const
      exact (h3.smul (h1.smul (continuous_const.mul (continuous_const.mul h2)))).aestronglyMeasurable
    · refine Eventually.of_forall fun θ _ => ?_
      have hw : circleMap 0 r₁ θ ∈ sphere (0:ℂ) r₁ := circleMap_mem_sphere 0 hr₁.le θ
      have hwn : ‖circleMap 0 r₁ θ‖ = r₁ := by simpa using hw
      have hd : ‖circleMap 0 r₁ θ - ζ‖⁻¹ ≤ (r₁ - ‖ζ‖)⁻¹ := by
        have : r₁ - ‖ζ‖ ≤ ‖circleMap 0 r₁ θ - ζ‖ := by
          have := norm_sub_norm_le (circleMap 0 r₁ θ) ζ; linarith
        exact inv_anti₀ (by linarith) this
      have hG := norm_Gin_le hr₂ (hM _ hw) g
      simp only [smul_eq_mul, norm_mul, deriv_circleMap, Complex.norm_I, mul_one, norm_inv,
        norm_pow, hwn, hKdef, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      have e : (r₂⁻¹) ^ g * ‖χ‖ ^ g = q ^ g := by simp only [q]; rw [mul_pow, mul_comm]
      calc r₁ * (‖circleMap 0 r₁ θ - ζ‖⁻¹ * (‖χ‖ ^ g * ((2 * π)⁻¹ * ‖Gin f r₂ g (circleMap 0 r₁ θ)‖)))
          ≤ r₁ * ((r₁ - ‖ζ‖)⁻¹ * (‖χ‖ ^ g * ((2 * π)⁻¹ * (2 * π * M * (r₂⁻¹) ^ g)))) := by
            gcongr
        _ = B * ((r₂⁻¹) ^ g * ‖χ‖ ^ g) := by simp only [B]; ring
        _ = B * q ^ g := by rw [e]
    · exact Eventually.of_forall fun θ _ =>
        (summable_geometric_of_lt_one hq0 hq1).mul_left B
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ => ?_
      have hw : circleMap 0 r₁ θ ∈ sphere (0:ℂ) r₁ := circleMap_mem_sphere 0 hr₁.le θ
      have := hasSum_one_var (h₂ _ hw) hχ
      exact (this.const_smul (circleMap 0 r₁ θ - ζ)⁻¹).const_smul (deriv (circleMap 0 r₁) θ)
  -- (1) outer Cauchy formula
  have hout : K • (∮ w in C(0, r₁), (w - ζ)⁻¹ • f w χ) = f ζ χ :=
    (h₁ χ hχ).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hζ
  have hS : HasSum (fun g : ℕ => K * ∮ w in C(0, r₁), (w - ζ)⁻¹ • (χ ^ g * (K * Gin f r₂ g w)))
      (f ζ χ) := by
    rw [← hout]; exact hT.mul_left K
  -- (4) each fibre
  have hfib : ∀ g : ℕ, HasSum (fun a : ℕ => coef f r₁ r₂ a g * ζ ^ a * χ ^ g)
      (K * ∮ w in C(0, r₁), (w - ζ)⁻¹ • (χ ^ g * (K * Gin f r₂ g w))) := by
    intro g
    have hci : CircleIntegrable (Gin f r₂ g) 0 r₁ :=
      (continuous_Gin hr₁.le hr₂ hc g).intervalIntegrable _ _
    have h := hasSum_two_pi_I_cauchyPowerSeries_integral hci hζn
    rw [zero_add] at h
    have e1 : (∮ w in C(0, r₁), (w - ζ)⁻¹ • (χ ^ g * (K * Gin f r₂ g w)))
        = (χ ^ g * K) * ∮ w in C(0, r₁), (w - ζ)⁻¹ • Gin f r₂ g w := by
      rw [← smul_eq_mul (χ ^ g * K), ← circleIntegral.integral_smul]
      congr 1; ext w; simp only [smul_eq_mul]; ring
    rw [e1, ← mul_assoc]
    refine (h.mul_left (K * (χ ^ g * K))).congr_fun fun a => ?_
    rw [circleIntegral_pow_smul]
    simp only [coef]; ring
  -- (5) summability over ℕ × ℕ
  have hsum : Summable (fun p : ℕ × ℕ => coef f r₁ r₂ p.1 p.2 * ζ ^ p.1 * χ ^ p.2) := by
    have hq1 : ‖ζ‖ * r₁⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hr₁]; exact hζn
    have hq2 : ‖χ‖ * r₂⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hr₂]; exact hχn
    have hs := (summable_geometric_of_lt_one (by positivity) hq1).mul_of_nonneg
      (summable_geometric_of_lt_one (by positivity) hq2) (fun _ => by positivity)
      (fun _ => by positivity)
    refine Summable.of_norm_bounded (hs.mul_left M) fun p => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have := norm_coef_le hr₁ hr₂ hM p.1 p.2
    calc ‖coef f r₁ r₂ p.1 p.2‖ * ‖ζ‖ ^ p.1 * ‖χ‖ ^ p.2
        ≤ M * (r₁⁻¹) ^ p.1 * (r₂⁻¹) ^ p.2 * ‖ζ‖ ^ p.1 * ‖χ‖ ^ p.2 := by gcongr
      _ = M * ((‖ζ‖ * r₁⁻¹) ^ p.1 * (‖χ‖ * r₂⁻¹) ^ p.2) := by rw [mul_pow, mul_pow]; ring
  -- (6) identify the sum
  have hsw : Summable (fun p : ℕ × ℕ => coef f r₁ r₂ p.2 p.1 * ζ ^ p.2 * χ ^ p.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.2 hsum
  have h6 := hsw.hasSum.prod_fiberwise (fun g => hfib g)
  have heq := h6.unique hS
  have : (∑' p : ℕ × ℕ, coef f r₁ r₂ p.2 p.1 * ζ ^ p.2 * χ ^ p.1)
      = ∑' p : ℕ × ℕ, coef f r₁ r₂ p.1 p.2 * ζ ^ p.1 * χ ^ p.2 :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => coef f r₁ r₂ p.1 p.2 * ζ ^ p.1 * χ ^ p.2)
  rw [← heq, this]
  exact hsum.hasSum

end InverseProblemsLean.BivariateCauchy
