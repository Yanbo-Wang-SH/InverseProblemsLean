import InverseProblemsLean.PDE.BallDiv

/-!
# Outgoing solutions and the boundary terms of the Morawetz identity

`Outgoing k a b`: `v = a + ib` satisfies the radiation condition in the form
`|v| ≤ C/r`, `|∇v − ik x̂ v| ≤ C/r²` for `r ≥ R_o`.

* `mQ_sphere_eq`: on the sphere `r = R`, with `β = R`, `α = 1`, `N = 1`, the normal component of
  the Morawetz field is `R(2|ε·x̂|² − |ε|²) + 2 Re(v̄ ε·x̂)`, `ε = ∇v − ik x̂ v`; hence it is
  `O(R⁻³)` for outgoing `v` (`mQ_sphere_bound`).
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **outgoing** (strong Sommerfeld radiation condition) -/
def Outgoing (k : ℝ) (a b : E → ℝ) : Prop :=
  ∃ R C : ℝ, 0 < R ∧ ∀ x : E, R ≤ ‖x‖ → a x ^ 2 + b x ^ 2 ≤ C / ‖x‖ ^ 2 ∧
    ‖gradv a x + (k * b x / ‖x‖) • x‖ ^ 2 + ‖gradv b x - (k * a x / ‖x‖) • x‖ ^ 2 ≤
      C / ‖x‖ ^ 4

lemma norm_gradv_sq (a : E → ℝ) (x : E) : ‖gradv a x‖ ^ 2 = gradSq a x := by
  rw [← real_inner_self_eq_norm_sq, gradv_inner, fderiv_gradv_self]

/-- the normal component of the Morawetz field on a sphere, in terms of `ε = ∇v − ik x̂ v` -/
lemma mQ_sphere_eq (k R : ℝ) (β N α a b : E → ℝ) {θ : E} (hθ : ‖θ‖ = 1) (hR : 0 < R)
    (hβ : β (R • θ) = R) (hα : α (R • θ) = 1) (hN : N (R • θ) = 1) :
    ⟪mQ k β N α a b (R • θ), θ⟫_ℝ =
      R * (2 * (⟪gradv a (R • θ) + (k * b (R • θ)) • θ, θ⟫_ℝ ^ 2 +
          ⟪gradv b (R • θ) - (k * a (R • θ)) • θ, θ⟫_ℝ ^ 2) -
        (‖gradv a (R • θ) + (k * b (R • θ)) • θ‖ ^ 2 +
          ‖gradv b (R • θ) - (k * a (R • θ)) • θ‖ ^ 2)) +
      2 * (a (R • θ) * ⟪gradv a (R • θ) + (k * b (R • θ)) • θ, θ⟫_ℝ +
        b (R • θ) * ⟪gradv b (R • θ) - (k * a (R • θ)) • θ, θ⟫_ℝ) := by
  have hθθ : ⟪θ, θ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hθ]; norm_num
  have hxa : fderiv ℝ a (R • θ) (R • θ) = R * ⟪gradv a (R • θ), θ⟫_ℝ := by
    rw [← gradv_inner, real_inner_smul_right]
  have hxb : fderiv ℝ b (R • θ) (R • θ) = R * ⟪gradv b (R • θ), θ⟫_ℝ := by
    rw [← gradv_inner, real_inner_smul_right]
  have hGa : gradSq a (R • θ) = ⟪gradv a (R • θ), gradv a (R • θ)⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, norm_gradv_sq]
  have hGb : gradSq b (R • θ) = ⟪gradv b (R • θ), gradv b (R • θ)⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, norm_gradv_sq]
  have c1 : ⟪θ, gradv a (R • θ)⟫_ℝ = ⟪gradv a (R • θ), θ⟫_ℝ := real_inner_comm _ _
  have c2 : ⟪θ, gradv b (R • θ)⟫_ℝ = ⟪gradv b (R • θ), θ⟫_ℝ := real_inner_comm _ _
  simp only [mQ, mPa, mPb, mW, hβ, hα, hN, inner_add_left, real_inner_smul_left, hxa, hxb,
    hGa, hGb]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, hθθ, c1, c2]
  ring


lemma abs_le_of_sq_le {t m : ℝ} (h : t ^ 2 ≤ m ^ 2) (hm : 0 ≤ m) : |t| ≤ m :=
  abs_le.2 ⟨by nlinarith [sq_nonneg (t + m)], by nlinarith [sq_nonneg (t - m)]⟩

/-- the normal component is `O(R⁻³)` for outgoing fields -/
lemma mQ_sphere_bound {k R C : ℝ} {β N α a b : E → ℝ} {θ : E} (hθ : ‖θ‖ = 1) (hR : 0 < R)
    (hβ : β (R • θ) = R) (hα : α (R • θ) = 1) (hN : N (R • θ) = 1)
    (h1 : a (R • θ) ^ 2 + b (R • θ) ^ 2 ≤ C / R ^ 2)
    (h2 : ‖gradv a (R • θ) + (k * b (R • θ)) • θ‖ ^ 2 +
      ‖gradv b (R • θ) - (k * a (R • θ)) • θ‖ ^ 2 ≤ C / R ^ 4) :
    |⟪mQ k β N α a b (R • θ), θ⟫_ℝ| ≤ 3 * C / R ^ 3 := by
  rw [mQ_sphere_eq k R β N α a b hθ hR hβ hα hN]
  set A := a (R • θ); set B := b (R • θ)
  set ea := gradv a (R • θ) + (k * B) • θ
  set eb := gradv b (R • θ) - (k * A) • θ
  set p := ⟪ea, θ⟫_ℝ; set q := ⟪eb, θ⟫_ℝ
  have hp : p ^ 2 ≤ ‖ea‖ ^ 2 := by
    have := abs_real_inner_le_norm ea θ
    rw [hθ, mul_one] at this
    nlinarith [abs_nonneg p, sq_abs p, norm_nonneg ea]
  have hq : q ^ 2 ≤ ‖eb‖ ^ 2 := by
    have := abs_real_inner_le_norm eb θ
    rw [hθ, mul_one] at this
    nlinarith [abs_nonneg q, sq_abs q, norm_nonneg eb]
  have hC : 0 ≤ C := by
    have : 0 ≤ C / R ^ 2 := le_trans (by positivity) h1
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => by
      nlinarith [h.2, pow_pos hR 2]
  set S := ‖ea‖ ^ 2 + ‖eb‖ ^ 2
  have hS0 : 0 ≤ S := by positivity
  have hcross : |A * p + B * q| ≤ C / R ^ 3 := by
    refine abs_le_of_sq_le ?_ (by positivity)
    have e1 : (A * p + B * q) ^ 2 ≤ (A ^ 2 + B ^ 2) * (p ^ 2 + q ^ 2) := by
      nlinarith [sq_nonneg (A * q - B * p)]
    have e2 : (A ^ 2 + B ^ 2) * (p ^ 2 + q ^ 2) ≤ (C / R ^ 2) * (C / R ^ 4) :=
      mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    have e3 : (C / R ^ 2) * (C / R ^ 4) = (C / R ^ 3) ^ 2 := by field_simp
    linarith
  have hmain : |R * (2 * (p ^ 2 + q ^ 2) - S)| ≤ R * S := by
    rw [abs_mul, abs_of_pos hR]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨by nlinarith [sq_nonneg p, sq_nonneg q],
      by linarith⟩) hR.le
  have hRS : R * S ≤ C / R ^ 3 := by
    have : R * S ≤ R * (C / R ^ 4) := mul_le_mul_of_nonneg_left h2 hR.le
    have e : R * (C / R ^ 4) = C / R ^ 3 := by field_simp
    linarith
  calc |R * (2 * (p ^ 2 + q ^ 2) - S) + 2 * (A * p + B * q)|
      ≤ |R * (2 * (p ^ 2 + q ^ 2) - S)| + |2 * (A * p + B * q)| := abs_add_le _ _
    _ ≤ C / R ^ 3 + 2 * (C / R ^ 3) := by
        have : |2 * (A * p + B * q)| = 2 * |A * p + B * q| := by
          rw [abs_mul]; norm_num
        linarith
    _ = 3 * C / R ^ 3 := by ring

/-! ## a smooth version of `‖x‖` away from the origin -/

/-- `φ_c(t) = t` for `t ≥ c`, `= c` for `t ≤ 0`, positive -/
noncomputable def phiC (c t : ℝ) : ℝ := t + (c - t) * Real.smoothTransition ((c - t) / c)

lemma phiC_pos {c : ℝ} (hc : 0 < c) (t : ℝ) : 0 < phiC c t := by
  unfold phiC
  set s := Real.smoothTransition ((c - t) / c)
  have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
  rcases le_or_gt t 0 with ht | ht
  · have : s = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hc]; linarith)
    rw [this]; linarith
  · rcases le_or_gt c t with hct | hct
    · nlinarith
    · nlinarith

lemma phiC_eq {c t : ℝ} (hc : 0 < c) (ht : c ≤ t) : phiC c t = t := by
  unfold phiC
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le)]
  ring

lemma phiC_contDiff {c : ℝ} : ContDiff ℝ ∞ (phiC c) := by
  unfold phiC
  exact contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const c)))

/-- `rsm c x = √(φ_c(‖x‖²))`, smooth, `= ‖x‖` for `‖x‖² ≥ c` -/
noncomputable def rsm (c : ℝ) (x : E) : ℝ := √(phiC c (‖x‖ ^ 2))

lemma rsm_contDiff {c : ℝ} (hc : 0 < c) : ContDiff ℝ ∞ (rsm (E := E) c) := by
  unfold rsm
  have h1 : ContDiff ℝ ∞ fun x : E => phiC c (‖x‖ ^ 2) :=
    phiC_contDiff.comp (contDiff_norm_sq ℝ)
  exact contDiff_iff_contDiffAt.2 fun x =>
    (h1.contDiffAt).sqrt (phiC_pos hc _).ne'

lemma rsm_eq {c : ℝ} (hc : 0 < c) {x : E} (hx : c ≤ ‖x‖ ^ 2) : rsm c x = ‖x‖ := by
  unfold rsm; rw [phiC_eq hc hx, Real.sqrt_sq (norm_nonneg _)]

lemma fderiv_rsm {c : ℝ} (hc : 0 < c) {x : E} (hx : c < ‖x‖ ^ 2) (v : E) :
    fderiv ℝ (rsm c) x v = ⟪x, v⟫_ℝ / ‖x‖ := by
  have hev : rsm c =ᶠ[𝓝 x] fun y : E => ‖y‖ := by
    have ho : IsOpen {y : E | c < ‖y‖ ^ 2} := isOpen_lt continuous_const (continuous_norm.pow 2)
    filter_upwards [ho.mem_nhds hx] with y hy using rsm_eq hc hy.le
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; nlinarith
  rw [hev.fderiv_eq, fderiv_norm_apply hx0]

lemma abs_fderiv_rsm_le {c : ℝ} (hc : 0 < c) {x : E} (hx : c < ‖x‖ ^ 2) (v : E) :
    |fderiv ℝ (rsm c) x v| ≤ ‖v‖ := by
  have hx0 : 0 < ‖x‖ := by
    rcases (norm_nonneg x).lt_or_eq with h | h
    · exact h
    · rw [← h] at hx; nlinarith
  rw [fderiv_rsm hc hx, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
  calc |⟪x, v⟫_ℝ| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
    _ = ‖v‖ * ‖x‖ := mul_comm _ _


lemma mQ_congr {k : ℝ} {β β' N α a b : E → ℝ} {x : E} (h : β x = β' x) :
    mQ k β N α a b x = mQ k β' N α a b x := by
  simp only [mQ, mPa, mPb, h]

/-- the bulk term of the Morawetz–Ludwig identity is nonnegative -/
lemma ml_bulk_nonneg {k ga gb A B p q : ℝ} (hp : |p| ≤ ga) (hq : |q| ≤ gb) (hga : 0 ≤ ga)
    (hgb : 0 ≤ gb) :
    0 ≤ ga ^ 2 + gb ^ 2 + k ^ 2 * (A ^ 2 + B ^ 2) + 2 * k * (B * p - A * q) := by
  have h1 : |2 * k * (B * p - A * q)| ≤ 2 * |k| * (|B| * ga + |A| * gb) := by
    rw [abs_mul, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |B * p - A * q| ≤ |B * p| + |A * q| := abs_sub _ _
      _ = |B| * |p| + |A| * |q| := by rw [abs_mul, abs_mul]
      _ ≤ |B| * ga + |A| * gb := by gcongr
  have h2 : 2 * |k| * (|B| * ga + |A| * gb) ≤ ga ^ 2 + gb ^ 2 + k ^ 2 * (A ^ 2 + B ^ 2) := by
    nlinarith [sq_nonneg (ga - |k| * |B|), sq_nonneg (gb - |k| * |A|), sq_abs k, sq_abs A,
      sq_abs B]
  linarith [neg_abs_le (2 * k * (B * p - A * q))]

section measure

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

lemma abs_sphere_integral_le {f : sphere (0 : E) 1 → ℝ} {M : ℝ} (hM : ∀ θ, |f θ| ≤ M) :
    |∫ θ, f θ ∂μ.toSphere| ≤ M * μ.toSphere.real univ := by
  have := norm_integral_le_of_norm_le_const (μ := μ.toSphere) (f := f) (C := M)
    (Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact hM θ)
  rw [Real.norm_eq_abs] at this
  rwa [Measure.real] at *

/-- **[GPS, Lemma 4.5] (base case, `β = R`, `2α = d − 1`)**: for an outgoing solution of
`Δv + k²v = 0` outside `B_{R₀}`, the boundary term of the Morawetz identity on `∂B_R` is `≤ 0` -/
theorem ml_base (hd : finrank ℝ E = 3) {k R0 R : ℝ} (hR0 : 0 < R0) (hR : R0 < R) {a b : E → ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hL : ∀ x : E, R0 < ‖x‖ → Δ a x + k ^ 2 * a x = 0 ∧ Δ b x + k ^ 2 * b x = 0)
    (hout : Outgoing k a b) :
    ∫ θ : sphere (0 : E) 1, ⟪mQ k (fun _ => R) (fun _ => 1) (fun _ => 1) a b (R • (θ : E)), θ⟫_ℝ
      ∂μ.toSphere ≤ 0 := by
  obtain ⟨Ro, C, hRo, hC⟩ := hout
  have hR0' : 0 < R := hR0.trans hR
  set c := R0 ^ 2 with hc
  have hc0 : 0 < c := by positivity
  set F := mQ k (rsm c) (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) a b with hFdef
  have hF : ContDiff ℝ 1 F := contDiff_mQ ha hb contDiff_const contDiff_const
    ((rsm_contDiff hc0).of_le (by exact_mod_cast le_top)) k
  set I : ℝ → ℝ := fun R' => ∫ θ : sphere (0 : E) 1, ⟪F (R' • (θ : E)), θ⟫_ℝ ∂μ.toSphere with hI
  have hnorm : ∀ {R' : ℝ}, 0 < R' → ∀ θ : sphere (0 : E) 1, ‖R' • (θ : E)‖ = R' := fun hR' θ => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR', norm_eq_of_mem_sphere θ, mul_one]
  -- the value on `∂B_R`
  have hIR : I R = ∫ θ : sphere (0 : E) 1,
      ⟪mQ k (fun _ => R) (fun _ => 1) (fun _ => 1) a b (R • (θ : E)), θ⟫_ℝ ∂μ.toSphere := by
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [hFdef]
    rw [mQ_congr (β' := fun _ => R) ((rsm_eq hc0 (by rw [hnorm hR0' θ]; nlinarith)).trans (hnorm hR0' θ))]
  -- monotonicity in the radius
  have hmono : ∀ R1, R ≤ R1 → R ^ 2 * I R ≤ R1 ^ 2 * I R1 := by
    intro R1 hR1
    have hdiv := divergence_annulus μ hF hR0' hR1
    rw [hd] at hdiv
    norm_num at hdiv
    have hpos : 0 ≤ ∫ x in ball (0 : E) R1 \ ball (0 : E) R, divg F x ∂μ := by
      refine setIntegral_nonneg (measurableSet_ball.diff measurableSet_ball) fun x hx => ?_
      have hxR : R ≤ ‖x‖ := by
        have := hx.2; rw [mem_ball_zero_iff, not_lt] at this; exact this
      have hx0 : R0 < ‖x‖ := hR.trans_le hxR
      have hcx : c < ‖x‖ ^ 2 := by rw [hc]; nlinarith [hR0]
      rw [hFdef, morawetz_identity ha hb contDiff_const contDiff_const
        ((rsm_contDiff hc0).of_le (by exact_mod_cast le_top)) k x]
      obtain ⟨hLa, hLb⟩ := hL x hx0
      simp only [hd]
      have e1 : Δ a x + k ^ 2 * 1 * a x = 0 := by rw [mul_one]; exact hLa
      have e2 : Δ b x + k ^ 2 * 1 * b x = 0 := by rw [mul_one]; exact hLb
      rw [e1, e2, ← norm_gradv_sq a x, ← norm_gradv_sq b x]
      have := ml_bulk_nonneg (k := k) (A := a x) (B := b x)
        (abs_fderiv_rsm_le hc0 hcx (gradv a x)) (abs_fderiv_rsm_le hc0 hcx (gradv b x))
        (norm_nonneg _) (norm_nonneg _)
      have z : fderiv ℝ (fun _ : E => (1:ℝ)) x = 0 := fderiv_const_apply 1
      rw [z]
      simp only [ContinuousLinearMap.zero_apply]
      push_cast
      linarith
    have : (∫ x in ball (0 : E) R1 \ ball (0 : E) R, divg F x ∂μ) = R1 ^ 2 * I R1 - R ^ 2 * I R := by
      rw [hdiv]
    linarith
  -- decay of the outer term
  set σ := μ.toSphere.real univ
  have hdecay : ∀ R1, max R Ro ≤ R1 → R1 ^ 2 * I R1 ≤ 3 * C * σ / R1 := by
    intro R1 hR1
    have hR1p : 0 < R1 := hR0'.trans_le ((le_max_left _ _).trans hR1)
    have hb' : |I R1| ≤ 3 * C / R1 ^ 3 * σ := by
      refine abs_sphere_integral_le μ fun θ => ?_
      have hθ : ‖(θ : E)‖ = 1 := norm_eq_of_mem_sphere θ
      have hx := hnorm hR1p θ
      obtain ⟨h1, h2⟩ := hC (R1 • (θ : E)) (by rw [hx]; exact (le_max_right _ _).trans hR1)
      rw [hx] at h1 h2
      have e : ∀ t : ℝ, (k * t / R1) • (R1 • (θ : E)) = (k * t) • (θ : E) := fun t => by
        rw [smul_smul]; congr 1; field_simp
      rw [e, e] at h2
      exact mQ_sphere_bound hθ hR1p ((rsm_eq hc0 (by rw [hx]; nlinarith [le_max_left R Ro])).trans hx)
        rfl rfl h1 h2
    have := le_abs_self (I R1)
    have hσ : 0 ≤ σ := measureReal_nonneg
    calc R1 ^ 2 * I R1 ≤ R1 ^ 2 * (3 * C / R1 ^ 3 * σ) :=
          mul_le_mul_of_nonneg_left (this.trans hb') (by positivity)
      _ = 3 * C * σ / R1 := by field_simp
  have hlim : Tendsto (fun R1 : ℝ => 3 * C * σ / R1) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hle : R ^ 2 * I R ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (max R Ro)] with R1 hR1
    exact (hmono R1 ((le_max_left _ _).trans hR1)).trans (hdecay R1 hR1)
  rw [← hIR]
  by_contra hcon
  push_neg at hcon
  nlinarith [pow_pos hR0' 2]


lemma mQ_congr_alpha {k : ℝ} {β N α α' a b : E → ℝ} {x : E} (h : α x = α' x) :
    mQ k β N α a b x = mQ k β N α' a b x := by
  simp only [mQ, mPa, mPb, h]

end measure

/-- a bound for the derivative of the smooth transition function -/
lemma exists_deriv_sT_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ D := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hs : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := 1)) fun t ht => ?_
    simp only [mem_Icc, not_and_or, not_le] at ht
    exact deriv_sT_eq_zero ht
  obtain ⟨D, hD⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max D 0, le_max_right _ _, fun t => (by simpa using hD t : |_| ≤ D).trans (le_max_left _ _)⟩

/-- the cut-off `χ`: `= c₀` on `B_R`, `= 1` off `B_{2R}` -/
noncomputable def chiR (c0 R : ℝ) (x : E) : ℝ :=
  c0 + (1 - c0) * Real.smoothTransition ((‖x‖ ^ 2 - R ^ 2) / (3 * R ^ 2))

lemma chiR_contDiff (c0 R : ℝ) : ContDiff ℝ 1 (chiR (E := E) c0 R) := by
  unfold chiR
  exact contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)))

lemma chiR_inner {c0 R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) : chiR c0 R x = c0 := by
  unfold chiR
  rw [Real.smoothTransition.zero_of_nonpos]; · ring
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) (by positivity)

lemma chiR_outer {c0 R : ℝ} (hR : 0 < R) {x : E} (hx : 2 * R ≤ ‖x‖) : chiR c0 R x = 1 := by
  unfold chiR
  rw [Real.smoothTransition.one_of_one_le]; · ring
  rw [le_div_iff₀ (by positivity)]; nlinarith

lemma chiR_ge {c0 R : ℝ} (hc0 : c0 ≤ 1) (x : E) : c0 ≤ chiR c0 R x := by
  unfold chiR
  have := Real.smoothTransition.nonneg ((‖x‖ ^ 2 - R ^ 2) / (3 * R ^ 2))
  nlinarith

lemma chiR_le {c0 R : ℝ} (hc0 : c0 ≤ 1) (x : E) : chiR c0 R x ≤ 1 := by
  unfold chiR
  have := Real.smoothTransition.le_one ((‖x‖ ^ 2 - R ^ 2) / (3 * R ^ 2))
  nlinarith

lemma fderiv_chiR {c0 R : ℝ} (x v : E) :
    fderiv ℝ (chiR c0 R) x v = (1 - c0) * deriv Real.smoothTransition
      ((‖x‖ ^ 2 - R ^ 2) / (3 * R ^ 2)) * (2 * ⟪x, v⟫_ℝ / (3 * R ^ 2)) := by
  have hs : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition
      ((‖x‖ ^ 2 - R ^ 2) / (3 * R ^ 2))) ((‖x‖ ^ 2 - R ^ 2) / (3 * R ^ 2)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have hn : HasFDerivAt (fun y : E => (‖y‖ ^ 2 - R ^ 2) / (3 * R ^ 2))
      ((3 * R ^ 2)⁻¹ • (2 • innerSL ℝ x)) x := by
    have := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (R ^ 2)).const_mul (3 * R ^ 2)⁻¹
    convert this using 1
    funext y; field_simp
  have h := ((hs.comp_hasFDerivAt x hn).const_mul (1 - c0)).const_add c0
  rw [HasFDerivAt.fderiv (f := chiR c0 R) h]
  simp; ring

lemma abs_fderiv_chiR_le {c0 R D : ℝ} (hc0 : 0 ≤ c0) (hc1 : c0 ≤ 1) (hR : 0 < R)
    (hD : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ D) {x : E} (hx : ‖x‖ ≤ 2 * R) (v : E) :
    |fderiv ℝ (chiR c0 R) x v| ≤ 4 * D / (3 * R) * ‖v‖ := by
  rw [fderiv_chiR]
  have h1 := hD ((‖x‖ ^ 2 - R ^ 2) / (3 * R ^ 2))
  have h2 : |⟪x, v⟫_ℝ| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
  have hD0 : 0 ≤ D := (abs_nonneg _).trans h1
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - c0), abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 3 * R ^ 2), abs_mul, abs_two]
  calc (1 - c0) * |deriv Real.smoothTransition ((‖x‖ ^ 2 - R ^ 2) / (3 * R ^ 2))| *
        (2 * |⟪x, v⟫_ℝ| / (3 * R ^ 2))
      ≤ 1 * D * (2 * (2 * R * ‖v‖) / (3 * R ^ 2)) := by
        gcongr
        · linarith
        · exact h2.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg v))
    _ = 4 * D / (3 * R) * ‖v‖ := by field_simp; ring


/-- the bulk term in the transition annulus is nonnegative -/
lemma gps_bulk_nonneg {k c0 χ η ga gb A B p q : ℝ} (hc0 : 0 < c0) (hχ0 : c0 ≤ χ) (hχ1 : χ ≤ 1)
    (hp : |p| ≤ η * ga) (hq : |q| ≤ η * gb) (hga : 0 ≤ ga) (hgb : 0 ≤ gb)
    (hη0 : 0 ≤ η) (hη : η ^ 2 ≤ 4 * c0 * k ^ 2) :
    0 ≤ χ * (ga ^ 2 + gb ^ 2) + (2 - χ) * k ^ 2 * (A ^ 2 + B ^ 2) + (A * p + B * q) := by
  have h1 : |A * p + B * q| ≤ η * (|A| * ga + |B| * gb) := by
    calc |A * p + B * q| ≤ |A| * |p| + |B| * |q| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |A| * (η * ga) + |B| * (η * gb) := by gcongr
      _ = η * (|A| * ga + |B| * gb) := by ring
  have h2 : η * (|A| * ga) ≤ c0 * ga ^ 2 + k ^ 2 * A ^ 2 := by
    have e1 := mul_le_mul_of_nonneg_right hη (sq_nonneg |A|)
    rw [sq_abs] at e1
    have e2 : 4 * c0 * (η * (|A| * ga)) ≤ 4 * c0 * (c0 * ga ^ 2 + k ^ 2 * A ^ 2) := by
      nlinarith [sq_nonneg (2 * c0 * ga - η * |A|), sq_abs A]
    exact le_of_mul_le_mul_left e2 (by positivity)
  have h3 : η * (|B| * gb) ≤ c0 * gb ^ 2 + k ^ 2 * B ^ 2 := by
    have e1 := mul_le_mul_of_nonneg_right hη (sq_nonneg |B|)
    rw [sq_abs] at e1
    have e2 : 4 * c0 * (η * (|B| * gb)) ≤ 4 * c0 * (c0 * gb ^ 2 + k ^ 2 * B ^ 2) := by
      nlinarith [sq_nonneg (2 * c0 * gb - η * |B|), sq_abs B]
    exact le_of_mul_le_mul_left e2 (by positivity)
  have h4 : c0 * (ga ^ 2 + gb ^ 2) ≤ χ * (ga ^ 2 + gb ^ 2) :=
    mul_le_mul_of_nonneg_right hχ0 (by positivity)
  have h5 : k ^ 2 * (A ^ 2 + B ^ 2) ≤ (2 - χ) * k ^ 2 * (A ^ 2 + B ^ 2) := by
    have : 0 ≤ k ^ 2 * (A ^ 2 + B ^ 2) := by positivity
    nlinarith
  linarith [neg_abs_le (A * p + B * q)]


section measure2

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **[GPS, Lemma 4.6], generalized**: with `β = 2R` and `2α = d − 2 + c₀` (`0 < c₀ ≤ 1`), the
boundary term on `∂B_R` is `≤ 0` for outgoing solutions of `Δv + k²v = 0` outside `B_{R₀}`,
provided `(4D/(3R))² ≤ 4c₀k²` (`D` a bound for the derivative of the transition function) -/
theorem gps_boundary (hd : finrank ℝ E = 3) {D : ℝ}
    (hD : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ D) {k R0 R c0 : ℝ} (hR0 : 0 < R0)
    (hR : R0 < R) (hc0 : 0 < c0) (hc1 : c0 ≤ 1) (hkR : (4 * D / (3 * R)) ^ 2 ≤ 4 * c0 * k ^ 2)
    {a b : E → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hL : ∀ x : E, R0 < ‖x‖ → Δ a x + k ^ 2 * a x = 0 ∧ Δ b x + k ^ 2 * b x = 0)
    (hout : Outgoing k a b) :
    ∫ θ : sphere (0 : E) 1, ⟪mQ k (fun _ => 2 * R) (fun _ => 1) (fun _ => (1 + c0) / 2) a b
      (R • (θ : E)), θ⟫_ℝ ∂μ.toSphere ≤ 0 := by
  have hR0' : 0 < R := hR0.trans hR
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  set α' : E → ℝ := fun x => 1 / 2 * (1 + chiR c0 R x) with hα'
  have hχc := chiR_contDiff (E := E) c0 R
  have hαc : ContDiff ℝ 1 α' := contDiff_const.mul (contDiff_const.add hχc)
  have hfα : ∀ x v, fderiv ℝ α' x v = 1 / 2 * fderiv ℝ (chiR c0 R) x v := by
    intro x v
    have hχd := (hχc.differentiable (by norm_num)) x
    have h := (hχd.hasFDerivAt.const_add 1).const_mul (1 / 2 : ℝ)
    rw [HasFDerivAt.fderiv (f := α') h]
    simp
  set F := mQ k (fun _ => 2 * R) (fun _ => (1:ℝ)) α' a b with hFdef
  have hF : ContDiff ℝ 1 F := contDiff_mQ ha hb contDiff_const hαc contDiff_const k
  have hnorm : ∀ {R' : ℝ}, 0 < R' → ∀ θ : sphere (0 : E) 1, ‖R' • (θ : E)‖ = R' := fun hR' θ => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR', norm_eq_of_mem_sphere θ, mul_one]
  have hdiv := divergence_annulus μ hF hR0' (by linarith : R ≤ 2 * R)
  rw [hd] at hdiv
  norm_num at hdiv
  -- the bulk term
  have hpos : 0 ≤ ∫ x in ball (0 : E) (2 * R) \ ball (0 : E) R, divg F x ∂μ := by
    refine setIntegral_nonneg (measurableSet_ball.diff measurableSet_ball) fun x hx => ?_
    have hxR : R ≤ ‖x‖ := by
      have := hx.2; rw [mem_ball_zero_iff, not_lt] at this; exact this
    have hx2 : ‖x‖ ≤ 2 * R := (mem_ball_zero_iff.1 hx.1).le
    obtain ⟨hLa, hLb⟩ := hL x (hR.trans_le hxR)
    rw [hFdef, morawetz_identity ha hb contDiff_const hαc contDiff_const k x]
    have z : ∀ c : ℝ, fderiv ℝ (fun _ : E => c) x = 0 := fun c => fderiv_const_apply c
    rw [z, z]
    simp only [ContinuousLinearMap.zero_apply, hd, hfα]
    have e1 : Δ a x + k ^ 2 * 1 * a x = 0 := by rw [mul_one]; exact hLa
    have e2 : Δ b x + k ^ 2 * 1 * b x = 0 := by rw [mul_one]; exact hLb
    rw [e1, e2, ← norm_gradv_sq a x, ← norm_gradv_sq b x]
    have hb' := gps_bulk_nonneg (k := k) (A := a x) (B := b x) hc0 (chiR_ge (R := R) hc1 x)
      (chiR_le (R := R) hc1 x) (abs_fderiv_chiR_le hc0.le hc1 hR0' hD hx2 (gradv a x))
      (abs_fderiv_chiR_le hc0.le hc1 hR0' hD hx2 (gradv b x)) (norm_nonneg _) (norm_nonneg _)
      (by positivity) hkR
    push_cast
    simp only [hα']
    nlinarith [hb']
  -- the outer sphere
  have hout2 : ∫ θ : sphere (0 : E) 1, ⟪F ((2 * R) • (θ : E)), θ⟫_ℝ ∂μ.toSphere ≤ 0 := by
    have h := ml_base μ hd hR0 (by linarith : R0 < 2 * R) ha hb hL hout
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun θ => ?_))) h
    simp only [hFdef]
    rw [mQ_congr_alpha (α' := fun _ => (1:ℝ))]
    simp only [hα']
    rw [chiR_outer hR0' (by rw [hnorm (by linarith) θ])]
    norm_num
  -- the inner sphere
  have hin : ∫ θ : sphere (0 : E) 1, ⟪F (R • (θ : E)), θ⟫_ℝ ∂μ.toSphere =
      ∫ θ : sphere (0 : E) 1, ⟪mQ k (fun _ => 2 * R) (fun _ => 1) (fun _ => (1 + c0) / 2) a b
        (R • (θ : E)), θ⟫_ℝ ∂μ.toSphere := by
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [hFdef]
    rw [mQ_congr_alpha (α' := fun _ => (1 + c0) / 2)]
    simp only [hα']
    rw [chiR_inner hR0' (by rw [hnorm hR0' θ])]
    ring
  rw [← hin]
  have hR2 : 0 < R ^ 2 := by positivity
  have : R ^ 2 * ∫ θ : sphere (0 : E) 1, ⟪F (R • (θ : E)), θ⟫_ℝ ∂μ.toSphere ≤ 0 := by
    have h4 : 0 ≤ (2 * R) ^ 2 := by positivity
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h4 hout2]
  by_contra hcon
  push_neg at hcon
  nlinarith

end measure2

end InverseProblemsLean.PDE
