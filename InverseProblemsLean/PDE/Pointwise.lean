import InverseProblemsLean.PDE.NonStatApp

/-!
# WKB error estimates: from `L²` to pointwise bounds

If `Δu + k²u = −H` on `B(ξ, 2δ)`, the representation of `θu` (`θ` a bump equal to `1` near `ξ`)
gives `|u(ξ)|² ≤ C (‖H‖² + ‖u‖²_{H¹})` and `|∇u(ξ)|² ≤ C (‖H‖²_{H¹} + k² ‖u‖²_{H¹})`, all norms on
`B(ξ, 2δ)` (`pointwise_bounds`).  Cauchy–Schwarz is used in the form `norm_integral_sq_le`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Complex
open InverseProblemsLean.LinAlg
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.PDE

/-- `X ≤ (tA + B/t)/2` for all `t > 0` gives `X² ≤ AB` -/
lemma sq_le_of_amgm {X A B : ℝ} (hX : 0 ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → X ≤ (t * A + B / t) / 2) : X ^ 2 ≤ A * B := by
  rcases hX.lt_or_eq with hX | hX
  · rcases hA.lt_or_eq with hA' | hA'
    · have := h (X / A) (div_pos hX hA')
      have e : (X / A * A + B / (X / A)) / 2 = (X + A * B / X) / 2 := by
        field_simp
      rw [e] at this
      have h2 : X ≤ A * B / X := by linarith
      rw [le_div_iff₀ hX] at h2
      nlinarith
    · exfalso
      have := h (B / X + 1) (by positivity)
      rw [← hA', mul_zero, zero_add] at this
      have h3 : B / (B / X + 1) / 2 < X := by
        rw [div_div, div_lt_iff₀ (by positivity)]
        have : B * X < X * ((B / X + 1) * 2) * X := by
          have e : X * ((B / X + 1) * 2) * X = 2 * B * X + 2 * X ^ 2 := by field_simp
          rw [e]; nlinarith
        nlinarith [this]
      linarith
  · rw [← hX]; simp; positivity

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Cauchy–Schwarz** for `‖F‖ ≤ f g` -/
lemma norm_integral_sq_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : α → G} {f g : α → ℝ} (hF : ∀ y, ‖F y‖ ≤ f y * g y)
    (hf : Integrable (fun y => f y ^ 2) μ) (hg : Integrable (fun y => g y ^ 2) μ) :
    ‖∫ y, F y ∂μ‖ ^ 2 ≤ (∫ y, f y ^ 2 ∂μ) * (∫ y, g y ^ 2 ∂μ) := by
  refine sq_le_of_amgm (norm_nonneg _) (integral_nonneg fun y => sq_nonneg _)
    (integral_nonneg fun y => sq_nonneg _) fun t ht => ?_
  have hi : Integrable (fun y => (t * f y ^ 2 + g y ^ 2 / t) / 2) μ :=
    ((hf.const_mul t).add (hg.div_const t)).div_const 2
  have h1 := norm_integral_le_of_norm_le hi (Eventually.of_forall fun y => (hF y).trans (by
    have : 0 ≤ (t * f y - g y) ^ 2 / t := by positivity
    have e : (t * f y ^ 2 + g y ^ 2 / t) / 2 - f y * g y = (t * f y - g y) ^ 2 / t / 2 := by
      field_simp; ring
    linarith))
  refine h1.trans (le_of_eq ?_)
  rw [integral_div, integral_add (hf.const_mul t) (hg.div_const t), integral_const_mul, integral_div]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- a fixed bump: `1` on `B̄(0,δ)`, supported in `B̄(0,3δ/2)`, with bounded derivatives -/
lemma bump_exists {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧ (∀ y ∈ closedBall (0 : E) δ, θ y = 1) ∧
      tsupport θ ⊆ closedBall (0 : E) (3 * δ / 2) ∧ ∃ Cθ : ℝ, 0 ≤ Cθ ∧
        ∀ y, |θ y| ≤ 1 ∧ ‖fderiv ℝ θ y‖ ≤ Cθ ∧ |Δ θ y| ≤ Cθ := by
  let f : ContDiffBump (0 : E) := ⟨δ, 3 * δ / 2, hδ, by linarith⟩
  have hc : ContDiff ℝ ∞ f := f.contDiff
  have hs : HasCompactSupport f := f.hasCompactSupport
  obtain ⟨C1, hC1⟩ := (hc.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hs.fderiv (𝕜 := ℝ))
  have hLs : HasCompactSupport (Δ (f : E → ℝ)) := hs.mono' fun y hy => by
    by_contra h
    exact hy (laplacian_eq_zero_of_notMem_tsupport h)
  obtain ⟨C2, hC2⟩ := (laplacian_continuous (hc.of_le (by norm_num))).bounded_above_of_compact_support hLs
  refine ⟨f, hc, fun y hy => f.one_of_mem_closedBall hy, by rw [f.tsupport_eq], max C1 C2,
    (norm_nonneg _).trans ((hC1 0).trans (le_max_left _ _)), fun y => ⟨?_, ?_, ?_⟩⟩
  · rw [abs_le]; exact ⟨by linarith [f.nonneg (x := y)], f.le_one⟩
  · exact (hC1 y).trans (le_max_left _ _)
  · have := hC2 y
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_right _ _)

/-- the complex cut-off centred at `ξ`, with data-independent bounds -/
lemma cut_exists {δ : ℝ} (hδ : 0 < δ) :
    ∃ Cθ : ℝ, 0 ≤ Cθ ∧ ∀ ξ : E, ∃ θc : E → ℂ, ContDiff ℝ ∞ θc ∧
      (∀ y ∈ closedBall ξ δ, θc y = 1) ∧
      (∀ y, 3 * δ / 2 < ‖y - ξ‖ → θc =ᶠ[𝓝 y] fun _ => 0) ∧
      ∀ y, ‖θc y‖ ≤ 1 ∧ ‖fderiv ℝ θc y‖ ≤ Cθ ∧ ‖Δ θc y‖ ≤ Cθ := by
  obtain ⟨θ0, hθc, hθ1, hθs, Cθ, hCθ, hθb⟩ := bump_exists (E := E) hδ
  refine ⟨Cθ, hCθ, fun ξ => ?_⟩
  set θ : E → ℝ := fun y => θ0 (y - ξ) with hθdef
  have hθ : ContDiff ℝ ∞ θ := hθc.comp (contDiff_id.sub contDiff_const)
  refine ⟨fun y => ((θ y : ℝ) : ℂ), Complex.ofRealCLM.contDiff.comp hθ, fun y hy => ?_,
    fun y hy => ?_, fun y => ⟨?_, ?_, ?_⟩⟩
  · have : y - ξ ∈ closedBall (0 : E) δ := by
      rw [mem_closedBall_zero_iff]; rw [mem_closedBall, dist_eq_norm] at hy; exact hy
    simp [hθdef, hθ1 _ this]
  · have hn : y - ξ ∉ tsupport θ0 := fun h => by
      have := hθs h
      rw [mem_closedBall_zero_iff] at this
      linarith
    have h0 : θ0 =ᶠ[𝓝 (y - ξ)] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hn
    have h1 := h0.comp_tendsto ((continuous_sub_right ξ).tendsto y)
    exact h1.mono fun z hz => by simp [hθdef, Function.comp_apply] at hz ⊢; exact hz
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact (hθb _).1
  · have hd : HasFDerivAt (fun y => ((θ y : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ θ y)) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y ((hθ.differentiable (by simp)) y).hasFDerivAt
    rw [hd.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have e : fderiv ℝ θ y = fderiv ℝ θ0 (y - ξ) := fderiv_comp_sub ξ
    rw [e]
    calc ‖Complex.ofRealCLM‖ * ‖fderiv ℝ θ0 (y - ξ)‖ ≤ 1 * Cθ := by
          gcongr
          · exact norm_ofRealCLM_le
          · exact (hθb _).2.1
      _ = Cθ := one_mul _
  · rw [show (fun y => ((θ y : ℝ) : ℂ)) = fun y => Complex.ofRealCLM (θ y) from rfl,
      laplacian_clm_comp _ (hθ.of_le (by norm_num)), Complex.ofRealCLM_apply, Complex.norm_real,
      Real.norm_eq_abs, hθdef, laplacian_comp_sub]
    exact (hθb _).2.2

/-- the commutator term `[Δ, θ] u = 2∇θ·∇u + Δθ u` -/
noncomputable def Rterm (θc u : E → ℂ) (y : E) : ℂ :=
  2 * ∑ i, fderiv ℝ θc y (bas E i) * fderiv ℝ u y (bas E i) + Δ θc y * u y

lemma L_eq {θc u : E → ℂ} (hθ : ContDiff ℝ 2 θc) (hu : ContDiff ℝ 2 u) (k : ℝ) (y : E) :
    Δ (fun y => θc y * u y) y + (k : ℂ) ^ 2 * (θc y * u y) =
      θc y * (Δ u y + (k : ℂ) ^ 2 * u y) + Rterm θc u y := by
  rw [laplacian_mul (Eventually.of_forall fun z => hθ.contDiffAt)
    (Eventually.of_forall fun z => hu.contDiffAt), Rterm]
  ring

lemma Rterm_zero_of_const {θc u : E → ℂ} {y : E} {c : ℂ} (h : θc =ᶠ[𝓝 y] fun _ => c) :
    Rterm θc u y = 0 := by
  have h1 : fderiv ℝ θc y = 0 := by rw [h.fderiv_eq]; exact fderiv_const_apply c
  have h2 : Δ θc y = 0 := by rw [(laplacian_congr_nhds h).eq_of_nhds, laplacian_const]; rfl
  simp [Rterm, h1, h2]

lemma Rterm_bound {θc u : E → ℂ} {y : E} {Cθ : ℝ} (h1 : ‖fderiv ℝ θc y‖ ≤ Cθ)
    (h2 : ‖Δ θc y‖ ≤ Cθ) :
    ‖Rterm θc u y‖ ≤ 2 * finrank ℝ E * Cθ * ‖fderiv ℝ u y‖ + Cθ * ‖u y‖ := by
  have hb : ∀ i, ‖bas E i‖ = 1 := fun i => (bas E).orthonormal.norm_eq_one i
  have hs : ‖∑ i, fderiv ℝ θc y (bas E i) * fderiv ℝ u y (bas E i)‖ ≤
      finrank ℝ E * (Cθ * ‖fderiv ℝ u y‖) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i, ‖fderiv ℝ θc y (bas E i) * fderiv ℝ u y (bas E i)‖ ≤ Cθ * ‖fderiv ℝ u y‖ := fun i => by
      rw [norm_mul]
      have a1 := (fderiv ℝ θc y).le_opNorm (bas E i)
      have a2 := (fderiv ℝ u y).le_opNorm (bas E i)
      rw [hb, mul_one] at a1 a2
      exact mul_le_mul (a1.trans h1) a2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    simp [Finset.card_univ]
  calc ‖Rterm θc u y‖ ≤ ‖2 * ∑ i, fderiv ℝ θc y (bas E i) * fderiv ℝ u y (bas E i)‖ +
        ‖Δ θc y * u y‖ := norm_add_le _ _
    _ ≤ 2 * (finrank ℝ E * (Cθ * ‖fderiv ℝ u y‖)) + Cθ * ‖u y‖ := by
        rw [norm_mul, norm_mul]
        gcongr
        · simp
    _ = _ := by ring

lemma Rterm_sq_bound {θc u : E → ℂ} {y : E} {Cθ : ℝ} (hCθ : 0 ≤ Cθ) (h1 : ‖fderiv ℝ θc y‖ ≤ Cθ)
    (h2 : ‖Δ θc y‖ ≤ Cθ) :
    ‖Rterm θc u y‖ ^ 2 ≤ (2 * (2 * (finrank ℝ E : ℝ) * Cθ) ^ 2 + 2 * Cθ ^ 2) *
      (‖fderiv ℝ u y‖ ^ 2 + ‖u y‖ ^ 2) := by
  have hR := Rterm_bound (u := u) h1 h2
  have h0 := norm_nonneg (Rterm θc u y)
  have : ‖Rterm θc u y‖ ^ 2 ≤ (2 * finrank ℝ E * Cθ * ‖fderiv ℝ u y‖ + Cθ * ‖u y‖) ^ 2 :=
    pow_le_pow_left₀ h0 hR 2
  refine this.trans ?_
  nlinarith [sq_nonneg (2 * finrank ℝ E * Cθ * ‖fderiv ℝ u y‖ - Cθ * ‖u y‖)]

lemma laplacian_continuous_c {g : E → ℂ} (hg : ContDiff ℝ 2 g) : Continuous (Δ g) := by
  have e : Δ g = fun x => ∑ i, fderiv ℝ (fderiv ℝ g) x (bas E i) (bas E i) :=
    funext (laplacian_eq_sum g)
  rw [e]
  have h2 : Continuous (fderiv ℝ (fderiv ℝ g)) :=
    (hg.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  exact continuous_finsetSum _ fun i _ =>
    (h2.clm_apply continuous_const).clm_apply continuous_const

lemma Rterm_continuous {θc u : E → ℂ} (hθ : ContDiff ℝ 2 θc) (hu : ContDiff ℝ 2 u) :
    Continuous (Rterm θc u) := by
  unfold Rterm
  refine (continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)).add
    ((laplacian_continuous_c hθ).mul hu.continuous)
  exact ((hθ.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
    ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const)

/-- support of the cut-off -/
lemma cut_tsupport {θc : E → ℂ} {ξ : E} {δ : ℝ}
    (hθ0 : ∀ y, 3 * δ / 2 < ‖y - ξ‖ → θc =ᶠ[𝓝 y] fun _ => 0) :
    tsupport θc ⊆ closedBall ξ (3 * δ / 2) := by
  refine closure_minimal (fun y hy => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_eq_norm]
  by_contra hc
  push_neg at hc
  exact hy (hθ0 y hc).self_of_nhds

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- `|Φ_k|²` is integrable near `0` (dimension 3) -/
lemma integrableOn_Phi_sq (hd : finrank ℝ E = 3) (ρ : ℝ) :
    IntegrableOn (fun w : E => ((4 * Real.pi * ‖w‖)⁻¹) ^ 2) (ball (0 : E) ρ) := by
  rw [integrableOn_fun_norm_addHaar (volume : Measure E) (f := fun r : ℝ => ((4 * Real.pi * r)⁻¹) ^ 2), hd]
  have : IntegrableOn (fun _ : ℝ => ((4 * Real.pi)⁻¹) ^ 2) (Ioo 0 ρ) :=
    integrableOn_const (by simp)
  refine this.congr_fun (fun y hy => ?_) measurableSet_Ioo
  have : (y : ℝ) ≠ 0 := hy.1.ne'
  simp only [smul_eq_mul]; field_simp

/-- the translated, cut-off kernel -/
lemma Phi_sq_translate (k : ℝ) (ρ : ℝ) (ξ : E) :
    ∫ y, ((ball ξ ρ).indicator (fun y => ‖Phi k (y - ξ)‖) y) ^ 2 =
      ∫ w in ball (0 : E) ρ, ((4 * Real.pi * ‖w‖)⁻¹) ^ 2 := by
  rw [← integral_indicator measurableSet_ball]
  have e : (fun y => ((ball ξ ρ).indicator (fun y => ‖Phi k (y - ξ)‖) y) ^ 2) =
      fun y => (ball (0 : E) ρ).indicator (fun w => ((4 * Real.pi * ‖w‖)⁻¹) ^ 2) (y - ξ) := by
    funext y
    have hm : y ∈ ball ξ ρ ↔ y - ξ ∈ ball (0 : E) ρ := by
      rw [mem_ball, mem_ball_zero_iff, dist_eq_norm]
    by_cases hy : y ∈ ball ξ ρ
    · rw [indicator_of_mem hy, indicator_of_mem (hm.1 hy), norm_Phi]
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (hm.2 h))]; simp
  rw [e, integral_sub_right_eq_self (μ := (volume : Measure E))
    (fun y => (ball (0 : E) ρ).indicator (fun w => ((4 * Real.pi * ‖w‖)⁻¹) ^ 2) y) ξ]

lemma integrable_Phi_sq_translate (hd : finrank ℝ E = 3) (k : ℝ) (ρ : ℝ) (ξ : E) :
    Integrable fun y => ((ball ξ ρ).indicator (fun y => ‖Phi k (y - ξ)‖) y) ^ 2 := by
  have h := ((integrableOn_Phi_sq hd ρ).integrable_indicator measurableSet_ball).comp_sub_right ξ
  refine h.congr (Eventually.of_forall fun y => ?_)
  have hm : y ∈ ball ξ ρ ↔ y - ξ ∈ ball (0 : E) ρ := by
    rw [mem_ball, mem_ball_zero_iff, dist_eq_norm]
  by_cases hy : y ∈ ball ξ ρ
  · simp only [indicator_of_mem hy, indicator_of_mem (hm.1 hy), norm_Phi]
  · simp only [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (hm.2 h))]; simp

/-- the derivative of the potential at a point away from the support of the source -/
lemma hasFDerivAt_conv_sep (hd : finrank ℝ E = 3) (k : ℝ) {h : E → ℂ} (hh : Continuous h)
    (hhs : HasCompactSupport h) {x : E} {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ y ∈ ball x δ, h y = 0) :
    HasFDerivAt (conv k h) (∫ y, h y • (-(fderiv ℝ (Phi k) (y - x)))) x := by
  obtain ⟨M0, hM0⟩ := hh.bounded_above_of_compact_support hhs
  have hM0' : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0)
  set B := M0 * ((|k| + 2 / δ) * (2 * Real.pi * δ)⁻¹)
  have hB : 0 ≤ B := by positivity
  have hfar : ∀ y x', h y ≠ 0 → x' ∈ ball x (δ / 2) → δ / 2 ≤ ‖y - x'‖ := by
    intro y x' hy hx'
    have hyx : δ ≤ ‖y - x‖ := by
      by_contra hc
      exact hy (h0 y (by rw [mem_ball, dist_eq_norm]; linarith))
    rw [mem_ball, dist_eq_norm] at hx'
    have e : y - x = (y - x') + (x' - x) := by abel
    have := norm_add_le (y - x') (x' - x)
    rw [← e] at this
    linarith
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x' y => Phi k (y - x') * h y)
    (F' := fun x' y => h y • (-(fderiv ℝ (Phi k) (y - x'))))
    (bound := (tsupport h).indicator fun _ => B)
    (ball_mem_nhds x (half_pos hδ)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x' => (((measurable_Phi k).comp
      (measurable_id.sub_const x')).mul hh.measurable).aestronglyMeasurable
  · exact integrable_conv_integrand' hd k hh hhs x
  · exact (hh.measurable.smul ((measurable_fderiv ℝ (Phi (E := E) k)).comp
      (measurable_id.sub_const x)).neg).aestronglyMeasurable
  · refine Eventually.of_forall fun y x' hx' => ?_
    by_cases hy : h y = 0
    · rw [hy, show ((0:ℂ) • (-(fderiv ℝ (Phi k) (y - x')))) = 0 by ext v; simp, norm_zero]
      exact indicator_nonneg (fun _ _ => hB) y
    · rw [indicator_of_mem (subset_tsupport h hy), norm_smul, norm_neg]
      have hd2 := hfar y x' hy hx'
      have hne : y - x' ≠ 0 := by
        intro h0'; rw [h0', norm_zero] at hd2; linarith
      have hr : 0 < ‖y - x'‖ := norm_pos_iff.2 hne
      have hk := norm_fderiv_Phi_le k hne
      have h1 : ‖y - x'‖⁻¹ ≤ 2 / δ := by
        rw [inv_le_comm₀ hr (by positivity)]; field_simp; linarith
      have h2 : (4 * Real.pi * ‖y - x'‖)⁻¹ ≤ (2 * Real.pi * δ)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
      calc ‖h y‖ * ‖fderiv ℝ (Phi k) (y - x')‖ ≤ M0 * ((|k| + 2 / δ) * (2 * Real.pi * δ)⁻¹) := by
            gcongr
            · exact hM0 y
            · exact hk.trans (by gcongr)
        _ = B := rfl
  · exact (integrableOn_const (C := B) hhs.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport h).measurableSet
  · refine Eventually.of_forall fun y x' hx' => ?_
    by_cases hy : h y = 0
    · simp only [hy, mul_zero]
      have e : ((0:ℂ) • (-(fderiv ℝ (Phi k) (y - x')))) = 0 := by ext v; simp
      rw [e]
      exact hasFDerivAt_const (0 : ℂ) x'
    · have hd2 := hfar y x' hy hx'
      have hne : y - x' ≠ 0 := by
        intro h0'; rw [h0', norm_zero] at hd2; linarith
      have := ((differentiableAt_Phi k hne).hasFDerivAt.comp x'
        ((hasFDerivAt_const y x').sub (hasFDerivAt_id x'))).mul_const (h y)
      refine this.congr_fderiv ?_
      ext v
      simp [mul_comm]

lemma integrableOn_ball_of_cont {g : E → ℝ} (hg : Continuous g) (ξ : E) (r : ℝ) :
    IntegrableOn g (ball ξ r) :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall ξ r)).mono_set ball_subset_closedBall

/-- **the value at `ξ`** -/
theorem pointwise_value (hd : finrank ℝ E = 3) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ) (u H : E → ℂ) (ξ : E), ContDiff ℝ 2 u → Continuous H →
      (∀ y ∈ ball ξ (2 * δ), Δ u y + (k : ℂ) ^ 2 * u y = -H y) →
      ‖u ξ‖ ^ 2 ≤ C * ((∫ y in ball ξ (2 * δ), ‖H y‖ ^ 2) +
        ∫ y in ball ξ (2 * δ), (‖fderiv ℝ u y‖ ^ 2 + ‖u y‖ ^ 2)) := by
  obtain ⟨Cθ, hCθ, hcut⟩ := cut_exists (E := E) hδ
  set Aδ := ∫ w in ball (0 : E) (2 * δ), ((4 * Real.pi * ‖w‖)⁻¹) ^ 2 with hAδ
  have hA0 : 0 ≤ Aδ := setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  set CR := 2 * (2 * (finrank ℝ E : ℝ) * Cθ) ^ 2 + 2 * Cθ ^ 2 with hCR
  have hCR0 : 0 ≤ CR := by positivity
  refine ⟨Aδ * (2 * max 1 CR), by positivity, ?_⟩
  intro k u H ξ hu hH heq
  obtain ⟨θc, hθ, hθ1, hθ0, hθb⟩ := hcut ξ
  have hθ2 : ContDiff ℝ 2 θc := hθ.of_le (by norm_num)
  set h : E → ℂ := fun y => θc y * u y with hhdef
  have hh2 : ContDiff ℝ 2 h := hθ2.mul hu
  have hhs : HasCompactSupport h :=
    (isCompact_closedBall ξ (3 * δ / 2)).of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_mul_subset_left).trans (cut_tsupport hθ0))
  have hrep := helm_rep hd k hh2 hhs ξ
  have hξ : h ξ = u ξ := by simp [hhdef, hθ1 ξ (mem_closedBall_self hδ.le)]
  set B := ball ξ (2 * δ) with hBdef
  set G2 : E → ℝ := B.indicator fun y =>
    2 * ‖H y‖ ^ 2 + 2 * CR * (‖fderiv ℝ u y‖ ^ 2 + ‖u y‖ ^ 2) with hG2
  have hG2n : ∀ y, 0 ≤ G2 y := fun y => indicator_nonneg (fun _ _ => by positivity) y
  have hLb : ∀ y, ‖Δ h y + (k : ℂ) ^ 2 * h y‖ ^ 2 ≤ G2 y := by
    intro y
    rw [show Δ h y + (k : ℂ) ^ 2 * h y = θc y * (Δ u y + (k : ℂ) ^ 2 * u y) + Rterm θc u y from
      L_eq hθ2 hu k y]
    by_cases hy : y ∈ B
    · rw [heq y hy, hG2, indicator_of_mem hy]
      have hR := Rterm_bound (u := u) (hθb y).2.1 (hθb y).2.2
      have hR2 : ‖Rterm θc u y‖ ^ 2 ≤ CR * (‖fderiv ℝ u y‖ ^ 2 + ‖u y‖ ^ 2) := by
        have h0 := norm_nonneg (Rterm θc u y)
        have : ‖Rterm θc u y‖ ^ 2 ≤ (2 * finrank ℝ E * Cθ * ‖fderiv ℝ u y‖ + Cθ * ‖u y‖) ^ 2 :=
          pow_le_pow_left₀ h0 hR 2
        refine this.trans ?_
        rw [hCR]
        nlinarith [sq_nonneg (2 * finrank ℝ E * Cθ * ‖fderiv ℝ u y‖ - Cθ * ‖u y‖)]
      have h1 : ‖θc y * -H y + Rterm θc u y‖ ≤ ‖H y‖ + ‖Rterm θc u y‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_neg]
        gcongr
        exact mul_le_of_le_one_left (norm_nonneg _) (hθb y).1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖H y‖ - ‖Rterm θc u y‖)]
    · rw [hG2, indicator_of_notMem hy]
      have hfar : 3 * δ / 2 < ‖y - ξ‖ := by
        rw [hBdef, mem_ball, dist_eq_norm, not_lt] at hy; linarith
      have h0 := hθ0 y hfar
      rw [h0.self_of_nhds, Rterm_zero_of_const h0]; simp
  -- Cauchy–Schwarz
  set f : E → ℝ := B.indicator fun y => ‖Phi k (y - ξ)‖ with hfdef
  have hF : ∀ y, ‖Phi k (y - ξ) * (Δ h y + (k : ℂ) ^ 2 * h y)‖ ≤ f y * Real.sqrt (G2 y) := by
    intro y
    have hl : ‖Δ h y + (k : ℂ) ^ 2 * h y‖ ≤ Real.sqrt (G2 y) := Real.le_sqrt_of_sq_le (hLb y)
    by_cases hy : y ∈ B
    · rw [norm_mul, hfdef, indicator_of_mem hy]
      exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)
    · have hG : G2 y = 0 := indicator_of_notMem hy _
      rw [hG, Real.sqrt_zero] at hl
      have : ‖Δ h y + (k : ℂ) ^ 2 * h y‖ = 0 := le_antisymm hl (norm_nonneg _)
      rw [norm_mul, this, mul_zero, hfdef, indicator_of_notMem hy, zero_mul]
  have hHc : Continuous fun y => ‖H y‖ ^ 2 := hH.norm.pow 2
  have hUc : Continuous fun y => ‖fderiv ℝ u y‖ ^ 2 + ‖u y‖ ^ 2 :=
    ((hu.continuous_fderiv (by norm_num)).norm.pow 2).add (hu.continuous.norm.pow 2)
  have hG2i : Integrable G2 :=
    (integrableOn_ball_of_cont ((continuous_const.mul hHc).add (continuous_const.mul hUc)) ξ
      (2 * δ)).integrable_indicator measurableSet_ball
  have hsq : (fun y => Real.sqrt (G2 y) ^ 2) = G2 := funext fun y => Real.sq_sqrt (hG2n y)
  have hCS := norm_integral_sq_le (μ := (volume : Measure E)) hF
    (integrable_Phi_sq_translate hd k (2 * δ) ξ) (by rw [hsq]; exact hG2i)
  have eI : ∫ y in B, (2 * ‖H y‖ ^ 2 + 2 * CR * (‖fderiv ℝ u y‖ ^ 2 + ‖u y‖ ^ 2)) =
      2 * (∫ y in B, ‖H y‖ ^ 2) + 2 * CR * ∫ y in B, (‖fderiv ℝ u y‖ ^ 2 + ‖u y‖ ^ 2) := by
    rw [integral_add (integrableOn_ball_of_cont (g := fun y => 2 * ‖H y‖ ^ 2) (by fun_prop) ξ _)
      (integrableOn_ball_of_cont (g := fun y => 2 * CR * (‖fderiv ℝ u y‖ ^ 2 + ‖u y‖ ^ 2))
        (by fun_prop) ξ _), integral_const_mul, integral_const_mul]
  rw [hrep, norm_neg, hξ, hsq, Phi_sq_translate, ← hAδ, hG2, integral_indicator measurableSet_ball,
    eI] at hCS
  refine hCS.trans ?_
  have hI1 : 0 ≤ ∫ y in B, ‖H y‖ ^ 2 := setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
  have hI2 : 0 ≤ ∫ y in B, (‖fderiv ℝ u y‖ ^ 2 + ‖u y‖ ^ 2) :=
    setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
  have hm1 : 1 ≤ max 1 CR := le_max_left _ _
  have hm2 : CR ≤ max 1 CR := le_max_right _ _
  calc Aδ * (2 * (∫ y in B, ‖H y‖ ^ 2) + 2 * CR * ∫ y in B, (‖fderiv ℝ u y‖ ^ 2 + ‖u y‖ ^ 2))
      ≤ Aδ * (2 * max 1 CR * (∫ y in B, ‖H y‖ ^ 2) +
          2 * max 1 CR * ∫ y in B, (‖fderiv ℝ u y‖ ^ 2 + ‖u y‖ ^ 2)) := by
        gcongr
        nlinarith
    _ = _ := by ring

/-- **the gradient at `ξ`** -/
theorem pointwise_grad (hd : finrank ℝ E = 3) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ), 1 ≤ k → ∀ (u H : E → ℂ) (ξ : E), ContDiff ℝ 2 u → ContDiff ℝ 1 H →
      (∀ y ∈ ball ξ (2 * δ), Δ u y + (k : ℂ) ^ 2 * u y = -H y) → ∀ v : E,
      ‖fderiv ℝ u ξ v‖ ^ 2 ≤ C * ‖v‖ ^ 2 * ((∫ y in ball ξ (2 * δ), (‖H y‖ ^ 2 + ‖fderiv ℝ H y‖ ^ 2)) +
        k ^ 2 * ∫ y in ball ξ (2 * δ), (‖fderiv ℝ u y‖ ^ 2 + ‖u y‖ ^ 2)) := by
  obtain ⟨Cθ, hCθ, hcut⟩ := cut_exists (E := E) hδ
  set Aδ := ∫ w in ball (0 : E) (2 * δ), ((4 * Real.pi * ‖w‖)⁻¹) ^ 2 with hAδ
  have hA0 : 0 ≤ Aδ := setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  set CR := 2 * (2 * (finrank ℝ E : ℝ) * Cθ) ^ 2 + 2 * Cθ ^ 2 with hCR
  have hCR0 : 0 ≤ CR := by positivity
  set κ := (1 + 1 / δ) * (4 * Real.pi * δ)⁻¹ with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set Vδ := (volume : Measure E).real (ball (0 : E) (2 * δ)) with hVδ
  have hV0 : 0 ≤ Vδ := measureReal_nonneg
  refine ⟨max (4 * Aδ * max 1 (Cθ ^ 2)) (2 * κ ^ 2 * Vδ * CR), by positivity, ?_⟩
  intro k hk u H ξ hu hH heq v
  have hk0 : 0 < k := by linarith
  obtain ⟨θc, hθ, hθ1, hθ0, hθb⟩ := hcut ξ
  have hθ2 : ContDiff ℝ 2 θc := hθ.of_le (by norm_num)
  set B := ball ξ (2 * δ) with hBdef
  have hout : ∀ y, y ∉ B → θc =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    refine hθ0 y ?_
    rw [hBdef, mem_ball, dist_eq_norm, not_lt] at hy; linarith
  have hcpt : IsCompact (closedBall ξ (3 * δ / 2)) := isCompact_closedBall _ _
  set h : E → ℂ := fun y => θc y * u y with hhdef
  have hh2 : ContDiff ℝ 2 h := hθ2.mul hu
  have hhs : HasCompactSupport h := hcpt.of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_mul_subset_left).trans (cut_tsupport hθ0))
  set A : E → ℂ := fun y => -(θc y * H y) with hAdef
  set R : E → ℂ := Rterm θc u with hRdef
  have hA1 : ContDiff ℝ 1 A := ((hθ.of_le (by norm_num)).mul hH).neg
  have hAs : HasCompactSupport A := hcpt.of_isClosed_subset (isClosed_tsupport _)
    ((closure_minimal (fun y hy => subset_tsupport θc
      (fun h0 => Function.mem_support.mp hy (by simp [hAdef, h0]))) (isClosed_tsupport θc)).trans
      (cut_tsupport hθ0))
  have hRc : Continuous R := Rterm_continuous hθ2 hu
  have hRout : ∀ y, 3 * δ / 2 < ‖y - ξ‖ → R y = 0 := fun y hy => Rterm_zero_of_const (hθ0 y hy)
  have hRs : HasCompactSupport R := hcpt.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun y hy => by
      rw [mem_closedBall, dist_eq_norm]; by_contra hc; push_neg at hc; exact hy (hRout y hc))
      isClosed_closedBall)
  have hRin : ∀ y ∈ ball ξ δ, R y = 0 := fun y hy => by
    refine Rterm_zero_of_const (c := 1) ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact hθ1 z (ball_subset_closedBall hz)
  have hLAR : ∀ y, Δ h y + (k : ℂ) ^ 2 * h y = A y + R y := by
    intro y
    rw [show Δ h y + (k : ℂ) ^ 2 * h y = θc y * (Δ u y + (k : ℂ) ^ 2 * u y) + Rterm θc u y from
      L_eq hθ2 hu k y]
    by_cases hy : y ∈ B
    · rw [heq y hy]; simp [hAdef, hRdef]
    · have h0 : θc y = 0 := (hout y hy).self_of_nhds
      simp [hAdef, hRdef, h0]
  -- representation near `ξ`
  have hloc : ∀ x ∈ ball ξ δ, u x = -(conv k A x + conv k R x) := by
    intro x hx
    have hr := helm_rep hd k hh2 hhs x
    have hx1 : h x = u x := by simp [hhdef, hθ1 x (ball_subset_closedBall hx)]
    have e : ∫ y, Phi k (y - x) * (Δ h y + (k : ℂ) ^ 2 * h y) = conv k A x + conv k R x := by
      unfold conv
      rw [← integral_add (integrable_conv_integrand' hd k hA1.continuous hAs x)
        (integrable_conv_integrand' hd k hRc hRs x)]
      congr 1; funext y; rw [hLAR y]; ring
    rw [← hx1, ← neg_neg (h x), ← hr, e]
  have hU : u =ᶠ[𝓝 ξ] fun x => -(conv k A x + conv k R x) :=
    Filter.eventually_of_mem (ball_mem_nhds ξ hδ) hloc
  have hDA := hasFDerivAt_conv hd k hA1 hAs ξ
  have hDR := hasFDerivAt_conv_sep hd k hRc hRs hδ hRin
  set LR := ∫ y, R y • (-(fderiv ℝ (Phi k) (y - ξ))) with hLR
  have e1 : fderiv ℝ u ξ v = -(conv k (fun y => fderiv ℝ A y v) ξ + LR v) := by
    have hD : HasFDerivAt (fun x => -(conv k A x + conv k R x))
        (-((∫ w, Phi k w • fderiv ℝ A (ξ + w)) + LR)) ξ := (hDA.add hDR).neg
    rw [hU.fderiv_eq, hD.fderiv, ← fderiv_conv_apply hd k hA1 hAs ξ v, hDA.fderiv]
    simp
  -- the part with the source
  have hHd : Continuous (fderiv ℝ H) := hH.continuous_fderiv one_ne_zero
  have hDform : ∀ y, fderiv ℝ A y v = -(fderiv ℝ θc y v * H y + θc y * fderiv ℝ H y v) := by
    intro y
    have hd1 : HasFDerivAt (fun y => -(θc y * H y))
        (-(θc y • fderiv ℝ H y + H y • fderiv ℝ θc y)) y :=
      ((hθ.differentiable (by simp) y).hasFDerivAt.mul
        (hH.differentiable one_ne_zero y).hasFDerivAt).neg
    rw [show A = fun y => -(θc y * H y) from rfl, hd1.fderiv]
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  set G3 : E → ℝ := B.indicator fun y =>
    2 * max 1 (Cθ ^ 2) * ‖v‖ ^ 2 * (‖H y‖ ^ 2 + ‖fderiv ℝ H y‖ ^ 2) with hG3
  have hG3n : ∀ y, 0 ≤ G3 y := fun y => indicator_nonneg (fun _ _ => by positivity) y
  have hDsq : ∀ y, ‖fderiv ℝ A y v‖ ^ 2 ≤ G3 y := by
    intro y
    by_cases hy : y ∈ B
    · rw [hG3, indicator_of_mem hy, hDform y, norm_neg]
      have a1 : ‖fderiv ℝ θc y v * H y‖ ≤ Cθ * ‖v‖ * ‖H y‖ := by
        rw [norm_mul]; gcongr
        exact ((fderiv ℝ θc y).le_opNorm v).trans (by gcongr; exact (hθb y).2.1)
      have a2 : ‖θc y * fderiv ℝ H y v‖ ≤ ‖fderiv ℝ H y‖ * ‖v‖ := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hθb y).1).trans ((fderiv ℝ H y).le_opNorm v)
      have a3 := (norm_add_le _ _).trans (add_le_add a1 a2)
      have a4 := pow_le_pow_left₀ (norm_nonneg _) a3 2
      refine a4.trans ?_
      have hm : Cθ ^ 2 ≤ max 1 (Cθ ^ 2) := le_max_right _ _
      have hm1 : 1 ≤ max 1 (Cθ ^ 2) := le_max_left _ _
      have hv := sq_nonneg ‖v‖
      have hH2 := sq_nonneg ‖H y‖
      have hD2 := sq_nonneg ‖fderiv ℝ H y‖
      nlinarith [sq_nonneg (Cθ * ‖v‖ * ‖H y‖ - ‖fderiv ℝ H y‖ * ‖v‖), mul_le_mul_of_nonneg_right hm
        (mul_nonneg hv hH2), mul_le_mul_of_nonneg_right hm1 (mul_nonneg hv hD2)]
    · rw [hG3, indicator_of_notMem hy]
      have h0 : A =ᶠ[𝓝 y] fun _ => 0 := (hout y hy).mono fun z hz => by simp [hAdef, hz]
      rw [h0.fderiv_eq]; simp
  set f : E → ℝ := B.indicator fun y => ‖Phi k (y - ξ)‖ with hfdef
  have hF1 : ∀ y, ‖Phi k (y - ξ) * fderiv ℝ A y v‖ ≤ f y * Real.sqrt (G3 y) := by
    intro y
    have hl : ‖fderiv ℝ A y v‖ ≤ Real.sqrt (G3 y) := Real.le_sqrt_of_sq_le (hDsq y)
    by_cases hy : y ∈ B
    · rw [norm_mul, hfdef, indicator_of_mem hy]
      exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)
    · have hG : G3 y = 0 := indicator_of_notMem hy _
      rw [hG, Real.sqrt_zero] at hl
      have : ‖fderiv ℝ A y v‖ = 0 := le_antisymm hl (norm_nonneg _)
      rw [norm_mul, this, mul_zero, hfdef, indicator_of_notMem hy, zero_mul]
  have hG3i : Integrable G3 :=
    (integrableOn_ball_of_cont (g := fun y => 2 * max 1 (Cθ ^ 2) * ‖v‖ ^ 2 *
      (‖H y‖ ^ 2 + ‖fderiv ℝ H y‖ ^ 2)) (by fun_prop) ξ (2 * δ)).integrable_indicator
      measurableSet_ball
  have hsq3 : (fun y => Real.sqrt (G3 y) ^ 2) = G3 := funext fun y => Real.sq_sqrt (hG3n y)
  have hX := norm_integral_sq_le (μ := (volume : Measure E)) hF1
    (integrable_Phi_sq_translate hd k (2 * δ) ξ) (by rw [hsq3]; exact hG3i)
  rw [hsq3, Phi_sq_translate, ← hAδ, hG3, integral_indicator measurableSet_ball,
    integral_const_mul] at hX
  -- the commutator part
  set G4 : E → ℝ := B.indicator fun y => CR * (‖fderiv ℝ u y‖ ^ 2 + ‖u y‖ ^ 2) with hG4
  have hG4n : ∀ y, 0 ≤ G4 y := fun y => indicator_nonneg (fun _ _ => by positivity) y
  set f2 : E → ℝ := B.indicator fun _ => κ * k with hf2
  have hF2 : ∀ y, ‖R y • (-(fderiv ℝ (Phi k) (y - ξ)))‖ ≤ f2 y * Real.sqrt (G4 y) := by
    intro y
    by_cases hR : R y = 0
    · rw [hR, show ((0:ℂ) • (-(fderiv ℝ (Phi k) (y - ξ)))) = 0 by ext; simp, norm_zero]
      exact mul_nonneg (indicator_nonneg (fun _ _ => by positivity) y) (Real.sqrt_nonneg _)
    · have hyin : δ ≤ ‖y - ξ‖ := by
        by_contra hc; push_neg at hc
        exact hR (hRin y (by rw [mem_ball, dist_eq_norm]; exact hc))
      have hyB : y ∈ B := by
        by_contra hc
        have : 3 * δ / 2 < ‖y - ξ‖ := by
          rw [hBdef, mem_ball, dist_eq_norm, not_lt] at hc; linarith
        exact hR (hRout y this)
      rw [hf2, indicator_of_mem hyB, norm_smul, norm_neg, mul_comm (κ * k)]
      have hne : y - ξ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hyin; linarith
      have hr : 0 < ‖y - ξ‖ := norm_pos_iff.2 hne
      have hk1 := norm_fderiv_Phi_le k hne
      have hK : ‖fderiv ℝ (Phi k) (y - ξ)‖ ≤ κ * k := by
        refine hk1.trans ?_
        have b1 : ‖y - ξ‖⁻¹ ≤ 1 / δ := by
          rw [one_div]; exact inv_anti₀ hδ hyin
        have b2 : (4 * Real.pi * ‖y - ξ‖)⁻¹ ≤ (4 * Real.pi * δ)⁻¹ :=
          inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
        rw [abs_of_pos hk0, hκ]
        have b3 : k + ‖y - ξ‖⁻¹ ≤ (1 + 1 / δ) * k := by
          have : 1 / δ ≤ 1 / δ * k := le_mul_of_one_le_right (by positivity) hk
          nlinarith
        calc (k + ‖y - ξ‖⁻¹) * (4 * Real.pi * ‖y - ξ‖)⁻¹ ≤ (1 + 1 / δ) * k * (4 * Real.pi * δ)⁻¹ := by
              gcongr
          _ = _ := by ring
      have hRl : ‖R y‖ ≤ Real.sqrt (G4 y) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [hG4, indicator_of_mem hyB]
        exact Rterm_sq_bound hCθ (hθb y).2.1 (hθb y).2.2
      exact mul_le_mul hRl hK (norm_nonneg _) (Real.sqrt_nonneg _)
  have hf2sq : (fun y => f2 y ^ 2) = B.indicator fun _ => (κ * k) ^ 2 := by
    funext y
    by_cases hy : y ∈ B
    · simp [hf2, indicator_of_mem hy]
    · simp [hf2, indicator_of_notMem hy]
  have hG4i : Integrable G4 :=
    (integrableOn_ball_of_cont (g := fun y => CR * (‖fderiv ℝ u y‖ ^ 2 + ‖u y‖ ^ 2))
      (by have := hu.continuous_fderiv (by norm_num); fun_prop) ξ
      (2 * δ)).integrable_indicator measurableSet_ball
  have hsq4 : (fun y => Real.sqrt (G4 y) ^ 2) = G4 := funext fun y => Real.sq_sqrt (hG4n y)
  have hf2i : Integrable (B.indicator fun _ => (κ * k) ^ 2) :=
    (integrableOn_const (C := (κ * k) ^ 2) measure_ball_lt_top.ne).integrable_indicator
      measurableSet_ball
  have hY := norm_integral_sq_le (μ := (volume : Measure E)) hF2
    (by rw [hf2sq]; exact hf2i) (by rw [hsq4]; exact hG4i)
  have hvolB : (volume : Measure E).real B = Vδ := by
    rw [hBdef, hVδ, measureReal_def, measureReal_def, Measure.addHaar_ball_center]
  rw [hsq4, hf2sq, integral_indicator_const _ measurableSet_ball, hvolB, smul_eq_mul, hG4,
    integral_indicator measurableSet_ball, integral_const_mul, ← hLR] at hY
  -- combination
  set IH := ∫ y in B, (‖H y‖ ^ 2 + ‖fderiv ℝ H y‖ ^ 2) with hIH
  set IU := ∫ y in B, (‖fderiv ℝ u y‖ ^ 2 + ‖u y‖ ^ 2) with hIU
  have hIH0 : 0 ≤ IH := setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
  have hIU0 : 0 ≤ IU := setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
  have hsum : ‖fderiv ℝ u ξ v‖ ≤ ‖conv k (fun y => fderiv ℝ A y v) ξ‖ + ‖LR‖ * ‖v‖ := by
    rw [e1, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (LR.le_opNorm v))
  have hX' : ‖conv k (fun y => fderiv ℝ A y v) ξ‖ ^ 2 ≤ Aδ * (2 * max 1 (Cθ ^ 2) * ‖v‖ ^ 2 * IH) := hX
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hsum 2
  have hab : (‖conv k (fun y => fderiv ℝ A y v) ξ‖ + ‖LR‖ * ‖v‖) ^ 2 ≤
      2 * ‖conv k (fun y => fderiv ℝ A y v) ξ‖ ^ 2 + 2 * ‖LR‖ ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖conv k (fun y => fderiv ℝ A y v) ξ‖ - ‖LR‖ * ‖v‖)]
  have hv2 := sq_nonneg ‖v‖
  have hC1 : 4 * Aδ * max 1 (Cθ ^ 2) ≤ max (4 * Aδ * max 1 (Cθ ^ 2)) (2 * κ ^ 2 * Vδ * CR) :=
    le_max_left _ _
  have hC2 : 2 * κ ^ 2 * Vδ * CR ≤ max (4 * Aδ * max 1 (Cθ ^ 2)) (2 * κ ^ 2 * Vδ * CR) :=
    le_max_right _ _
  have hY' : ‖LR‖ ^ 2 ≤ (κ * k) ^ 2 * Vδ * (CR * IU) := by
    refine hY.trans (le_of_eq ?_); ring
  have t1 : 2 * ‖conv k (fun y => fderiv ℝ A y v) ξ‖ ^ 2 ≤
      max (4 * Aδ * max 1 (Cθ ^ 2)) (2 * κ ^ 2 * Vδ * CR) * ‖v‖ ^ 2 * IH := by
    have := mul_le_mul_of_nonneg_right hC1 (mul_nonneg hv2 hIH0)
    linarith
  have t2 : 2 * ‖LR‖ ^ 2 * ‖v‖ ^ 2 ≤
      max (4 * Aδ * max 1 (Cθ ^ 2)) (2 * κ ^ 2 * Vδ * CR) * ‖v‖ ^ 2 * (k ^ 2 * IU) := by
    have h1 : 2 * ‖LR‖ ^ 2 * ‖v‖ ^ 2 ≤ 2 * ((κ * k) ^ 2 * Vδ * (CR * IU)) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY' (by norm_num)) hv2
    have := mul_le_mul_of_nonneg_right hC2 (mul_nonneg hv2 (mul_nonneg (sq_nonneg k) hIU0))
    linarith
  linarith

end InverseProblemsLean.PDE
