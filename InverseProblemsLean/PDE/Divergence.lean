import InverseProblemsLean.PDE.Helmholtz
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The divergence theorem on the unit ball and Green's identities

`E` is a finite-dimensional real inner product space with an additive Haar measure `μ`;
the surface measure on the unit sphere is Mathlib's `μ.toSphere` (the cone measure,
`σ(S) = d·μ(B)`).  For a `C¹` vector field `F`,
`∫_B div F dμ = ∫_S ⟪F ω, ω⟫ dσ(ω)` (`divergence_ball`).  Proof: integrate by parts against
the smooth radial cutoffs `χ_ε(x) = η((1-|x|)/ε)`, pass to polar coordinates, and let `ε → 0`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- the divergence `div F = Σ ⟪∂_{e_i} F, e_i⟫` -/
noncomputable def divg (F : E → E) (x : E) : ℝ := ∑ i, ⟪fderiv ℝ F x (bas E i), bas E i⟫_ℝ

lemma fderiv_inner_const {F : E → E} {x : E} (hF : DifferentiableAt ℝ F x) (b v : E) :
    fderiv ℝ (fun y => ⟪b, F y⟫_ℝ) x v = ⟪b, fderiv ℝ F x v⟫_ℝ := by
  have h := ((innerSL ℝ b).hasFDerivAt.comp x hF.hasFDerivAt)
  rw [show fderiv ℝ (fun y => ⟪b, F y⟫_ℝ) x = _ from h.fderiv]
  simp

variable [MeasurableSpace E] [BorelSpace E]

/-- **integration by parts against a compactly supported `C¹` function** -/
theorem ibp_div (μ : Measure E) [μ.IsAddHaarMeasure] {χ : E → ℝ} {F : E → E}
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (hF : ContDiff ℝ 1 F) :
    ∫ x, χ x * divg F x ∂μ = -∫ x, fderiv ℝ χ x (F x) ∂μ := by
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hχd : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have cDF : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  have cDχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by norm_num)
  have hcD : HasCompactSupport (fderiv ℝ χ) := hc.fderiv (𝕜 := ℝ)
  have cg : ∀ i, Continuous fun y => ⟪bas E i, F y⟫_ℝ := fun i =>
    continuous_const.inner hF.continuous
  have dg : ∀ i, (fun x => fderiv ℝ (fun y => ⟪bas E i, F y⟫_ℝ) x (bas E i)) =
      fun x => ⟪bas E i, fderiv ℝ F x (bas E i)⟫_ℝ := fun i => by
    funext x; exact fderiv_inner_const (hFd x) _ _
  have i1 : ∀ i, Integrable (fun x => fderiv ℝ χ x (bas E i) * ⟪bas E i, F x⟫_ℝ) μ := by
    intro i
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((ContinuousLinearMap.apply ℝ ℝ (bas E i)).continuous.comp cDχ).mul (cg i)
    · exact (hcD.comp_left (g := fun L : E →L[ℝ] ℝ => L (bas E i)) (by simp)).mul_right
  have i2 : ∀ i, Integrable (fun x => χ x * fderiv ℝ (fun y => ⟪bas E i, F y⟫_ℝ) x (bas E i)) μ := by
    intro i
    refine Continuous.integrable_of_hasCompactSupport ?_ hc.mul_right
    refine hχ.continuous.mul ?_
    rw [dg i]
    exact continuous_const.inner ((ContinuousLinearMap.apply ℝ E (bas E i)).continuous.comp cDF)
  have key : ∀ i, ∫ x, χ x * fderiv ℝ (fun y => ⟪bas E i, F y⟫_ℝ) x (bas E i) ∂μ =
      -∫ x, fderiv ℝ χ x (bas E i) * ⟪bas E i, F x⟫_ℝ ∂μ := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 i) (i2 i)
      (Continuous.integrable_of_hasCompactSupport (hχ.continuous.mul (cg i)) hc.mul_right)
      (fun x _ => hχd x) (fun x _ => ((innerSL ℝ (bas E i)).differentiable.comp hFd) x)
  have lhs : (fun x => χ x * divg F x) =
      fun x => ∑ i, χ x * fderiv ℝ (fun y => ⟪bas E i, F y⟫_ℝ) x (bas E i) := by
    funext x
    simp only [divg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_inner_const (hFd x), real_inner_comm]
  have rhs : (fun x => fderiv ℝ χ x (F x)) =
      fun x => ∑ i, fderiv ℝ χ x (bas E i) * ⟪bas E i, F x⟫_ℝ := by
    funext x
    conv_lhs => rw [← (bas E).sum_repr' (F x)]
    simp [map_sum, mul_comm]
  rw [lhs, rhs, integral_finsetSum _ fun i _ => i2 i, integral_finsetSum _ fun i _ => i1 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => key i

/-! ## the radial cutoffs -/

local notation "sT" => Real.smoothTransition

/-- `χ_ε(x) = η((1-|x|)/ε)`: `= 1` on `B_{1-ε}`, `= 0` off `B_1` -/
noncomputable def cut (ε : ℝ) (x : E) : ℝ := sT ((1 - ‖x‖) / ε)

/-- the radial kernel `k_ε(r) = η'((1-r)/ε)/ε = -∂_r χ_ε` -/
noncomputable def kern (ε r : ℝ) : ℝ := deriv sT ((1 - r) / ε) / ε

lemma cut_eq_one {ε : ℝ} (hε : 0 < ε) {x : E} (hx : ‖x‖ ≤ 1 - ε) : cut ε x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith)

lemma cut_eq_zero {ε : ℝ} (hε : 0 < ε) {x : E} (hx : 1 ≤ ‖x‖) : cut ε x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

lemma cut_eventually_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    cut ε =ᶠ[𝓝 (0 : E)] fun _ => 1 := by
  filter_upwards [ball_mem_nhds (0 : E) (by linarith : (0 : ℝ) < 1 - ε)] with y hy
  exact cut_eq_one hε (by rw [mem_ball_zero_iff] at hy; exact hy.le)

lemma cut_contDiff {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ContDiff ℝ 1 (cut ε : E → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx; exact contDiffAt_const.congr_of_eventuallyEq (cut_eventually_one hε hε1)
  · exact Real.smoothTransition.contDiffAt.comp x
      ((contDiffAt_const.sub (contDiffAt_norm ℝ hx)).div_const ε)

lemma cut_hasCompactSupport {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (cut ε : E → ℝ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun x hx =>
    cut_eq_zero hε (by simpa using (not_le.1 fun h => hx (by simpa using h)).le)

lemma cut_le_one (ε : ℝ) (x : E) : cut ε x ≤ 1 := Real.smoothTransition.le_one _
lemma cut_nonneg (ε : ℝ) (x : E) : 0 ≤ cut ε x := Real.smoothTransition.nonneg _

lemma neg_fderiv_cut {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (x v : E) :
    -fderiv ℝ (cut ε) x v = kern ε ‖x‖ * (⟪x, v⟫_ℝ / ‖x‖) := by
  by_cases hx : x = 0
  · subst hx
    rw [(cut_eventually_one hε hε1).fderiv_eq]; simp
  · have hd : HasDerivAt (fun t : ℝ => sT ((1 - t) / ε))
        (deriv sT ((1 - ‖x‖) / ε) * ((0 - 1) / ε)) ‖x‖ := by
      have h1 : HasDerivAt (fun t : ℝ => (1 - t) / ε) ((0 - 1) / ε) ‖x‖ :=
        ((hasDerivAt_const _ _).sub (hasDerivAt_id _)).div_const ε
      exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt.comp _ h1
    have := fderiv_radial (ψ := fun t : ℝ => sT ((1 - t) / ε)) hx hd v
    rw [show cut ε = fun y : E => sT ((1 - ‖y‖) / ε) from rfl, this, kern, smul_eq_mul]
    ring

lemma deriv_sT_eq_zero {y : ℝ} (hy : y < 0 ∨ 1 < y) : deriv sT y = 0 := by
  rcases hy with hy | hy
  · have : sT =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hy] with z hz using Real.smoothTransition.zero_of_nonpos hz.le
    rw [this.deriv_eq]; simp
  · have : sT =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using Real.smoothTransition.one_of_one_le hz.le
    rw [this.deriv_eq]; simp

lemma kern_eq_zero {ε r : ℝ} (hε : 0 < ε) (hr : r ∉ Icc (1 - ε) 1) : kern ε r = 0 := by
  rw [kern, deriv_sT_eq_zero, zero_div]
  rcases not_and_or.1 hr with h | h
  · right; rw [lt_div_iff₀ hε]; linarith [not_le.1 h]
  · left; exact div_neg_of_neg_of_pos (by linarith [not_le.1 h]) hε

lemma kern_nonneg {ε : ℝ} (hε : 0 < ε) (r : ℝ) : 0 ≤ kern ε r :=
  div_nonneg Real.smoothTransition.monotone.deriv_nonneg hε.le

lemma kern_continuous (ε : ℝ) : Continuous (kern ε) :=
  ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)).comp
    ((continuous_const.sub continuous_id).div_const ε) |>.div_const ε

lemma kern_hasDerivAt {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (fun t => -sT ((1 - t) / ε)) (kern ε r) r := by
  have h1 : HasDerivAt (fun t : ℝ => (1 - t) / ε) ((0 - 1) / ε) r :=
    ((hasDerivAt_const _ _).sub (hasDerivAt_id _)).div_const ε
  have := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt.comp _ h1
  convert this.neg using 1
  all_goals first | rfl | (unfold kern; ring)

lemma kern_integral {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∫ r in Ioi 0, kern ε r = 1 := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (s := Icc (1 - ε) 1) (fun r hr => mem_Ioi.2 (by linarith [hr.1]))
      (fun r hr => kern_eq_zero hε hr.2),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => kern_hasDerivAt hε r)
      ((kern_continuous ε).intervalIntegrable _ _)]
  simp [Real.smoothTransition.zero, hε.ne']

/-! ## polar coordinates for general integrands -/

section polar
variable [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- the radial integral along the ray through `ω` -/
noncomputable def radInt (f : E → ℝ) (ω : E) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ (finrank ℝ E - 1) * f (r • ω)

lemma radInt_eq (f : E → ℝ) (ω : E) :
    ∫ r : Ioi (0 : ℝ), f ((r : ℝ) • ω) ∂(Measure.volumeIoiPow (finrank ℝ E - 1)) = radInt f ω := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul, integral_subtype_comap measurableSet_Ioi
    (fun a : ℝ => Real.toNNReal (a ^ (finrank ℝ E - 1)) • f (a • ω)), radInt]
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- **polar coordinates**: `∫ f dμ = ∫_S ∫_0^∞ r^{d-1} f(rω) dr dσ(ω)`, with integrability -/
theorem polar_integral {f : E → ℝ} (hf : Integrable f μ) :
    Integrable (fun ω : sphere (0 : E) 1 => radInt f ω) μ.toSphere ∧
      ∫ x, f x ∂μ = ∫ ω : sphere (0 : E) 1, radInt f ω ∂μ.toSphere := by
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  have emb := (homeomorphUnitSphereProd E).measurableEmbedding
  set g : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ := fun p => f ((p.2 : ℝ) • (p.1 : E)) with hg
  have hgh : ∀ x : ({0}ᶜ : Set E), g (homeomorphUnitSphereProd E x) = f x := by
    rintro ⟨x, hx⟩
    have : ‖x‖ ≠ 0 := by simpa using hx
    simp [g, smul_smul, this]
  have hsub : Integrable (f ∘ (↑) : ({0}ᶜ : Set E) → ℝ) (μ.comap (↑)) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).1 hf.integrableOn
  have hgi : Integrable g ((μ.toSphere).prod (Measure.volumeIoiPow (finrank ℝ E - 1))) := by
    rw [← hmp.integrable_comp_emb emb]
    refine hsub.congr (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, hgh]
  have e1 : ∫ x, f x ∂μ = ∫ x : ({0}ᶜ : Set E), f x ∂(μ.comap (↑)) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have e2 : ∫ x : ({0}ᶜ : Set E), f x ∂(μ.comap (↑)) =
      ∫ p, g p ∂((μ.toSphere).prod (Measure.volumeIoiPow (finrank ℝ E - 1))) := by
    rw [← hmp.integral_comp emb]; simp only [hgh]
  have e3 : ∀ ω : sphere (0 : E) 1,
      ∫ r, g (ω, r) ∂(Measure.volumeIoiPow (finrank ℝ E - 1)) = radInt f ω := fun ω =>
    radInt_eq f ω
  refine ⟨?_, ?_⟩
  · exact (hgi.integral_prod_left).congr (Eventually.of_forall fun ω => e3 ω)
  · rw [e1, e2, integral_prod g hgi]
    exact integral_congr_ae (Eventually.of_forall fun ω => e3 ω)

end polar

lemma divg_continuous {F : E → E} (hF : ContDiff ℝ 1 F) : Continuous (divg F) := by
  unfold divg
  exact continuous_finsetSum _ fun i _ =>
    ((ContinuousLinearMap.apply ℝ E (bas E i)).continuous.comp
      (hF.continuous_fderiv (by norm_num))).inner continuous_const

/-- **the divergence theorem on the unit ball**:
`∫_B div F dμ = ∫_S ⟪F ω, ω⟫ dσ(ω)` for `F ∈ C¹`, `σ = μ.toSphere`. -/
theorem divergence_ball [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] {F : E → E}
    (hF : ContDiff ℝ 1 F) :
    ∫ x in ball (0 : E) 1, divg F x ∂μ = ∫ ω : sphere (0 : E) 1, ⟪F ω, ω⟫_ℝ ∂μ.toSphere := by
  haveI : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  set d := finrank ℝ E
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) / 2 with hεdef
  have hε0 : ∀ n, 0 < ε n := fun n => by positivity
  have hε2 : ∀ n, ε n ≤ 1 / 2 := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    show 1 / ((n : ℝ) + 1) / 2 ≤ 1 / 2; linarith
  have hε1 : ∀ n, ε n < 1 := fun n => by linarith [hε2 n]
  have hlim : Tendsto ε atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).div_const (2 : ℝ)
    rwa [zero_div] at this
  have hevt : ∀ η > 0, ∀ᶠ n in atTop, ε n < η := fun η hη => (tendsto_order.1 hlim).2 η hη
  have cdiv := divg_continuous hF
  -- the left side converges to the ball integral
  have hL : Tendsto (fun n => ∫ x, cut (ε n) x * divg F x ∂μ) atTop
      (𝓝 (∫ x in ball (0 : E) 1, divg F x ∂μ)) := by
    rw [← integral_indicator measurableSet_ball]
    refine tendsto_integral_of_dominated_convergence
      (fun x => (closedBall (0 : E) 1).indicator (fun x => ‖divg F x‖) x) (fun n => ?_) ?_
      (fun n => ?_) ?_
    · exact ((cut_contDiff (hε0 n) (hε1 n)).continuous.mul cdiv).aestronglyMeasurable
    · exact (cdiv.norm.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).integrable_indicator
        measurableSet_closedBall
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : ‖x‖ ≤ 1
      · rw [indicator_of_mem (by simpa using hx), norm_mul,
          Real.norm_of_nonneg (cut_nonneg _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (cut_le_one _ _)
      · rw [cut_eq_zero (hε0 n) (not_le.1 hx).le, zero_mul, norm_zero]
        exact indicator_nonneg (fun _ _ => norm_nonneg _) _
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : ‖x‖ < 1
      · rw [indicator_of_mem (by simpa using hx)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hevt (1 - ‖x‖) (by linarith)] with n hn
        rw [cut_eq_one (hε0 n) (by linarith)]; ring
      · rw [indicator_of_notMem (by simpa using hx)]
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
        dsimp only
        rw [cut_eq_zero (hε0 n) (not_lt.1 hx)]; ring
  -- integration by parts
  set f : ℕ → E → ℝ := fun n x => kern (ε n) ‖x‖ * (⟪x, F x⟫_ℝ / ‖x‖) with hfdef
  have hfeq : ∀ n x, -fderiv ℝ (cut (ε n)) x (F x) = f n x := fun n x =>
    neg_fderiv_cut (hε0 n) (hε1 n) x (F x)
  have hA : ∀ n, ∫ x, cut (ε n) x * divg F x ∂μ = ∫ x, f n x ∂μ := by
    intro n
    rw [ibp_div μ (cut_contDiff (hε0 n) (hε1 n)) (cut_hasCompactSupport (hε0 n)) hF,
      ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => hfeq n x)
  have hfi : ∀ n, Integrable (f n) μ := by
    intro n
    have e : f n = fun x => -fderiv ℝ (cut (ε n)) x (F x) := funext fun x => (hfeq n x).symm
    rw [e]
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (((cut_contDiff (hε0 n) (hε1 n)).continuous_fderiv (by norm_num)).clm_apply
        hF.continuous).neg
    · refine HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun x hx => ?_
      rw [hfeq n x]
      simp only [f]
      rw [kern_eq_zero (hε0 n) (fun h => hx (by simpa using h.2)), zero_mul]
  -- polar coordinates
  set σ := μ.toSphere
  set H : ℝ × E → ℝ := fun p => p.1 ^ (d - 1) * ⟪p.2, F (p.1 • p.2)⟫_ℝ with hHdef
  have hH : Continuous H := (continuous_fst.pow _).mul
    (continuous_snd.inner (hF.continuous.comp (continuous_fst.smul continuous_snd)))
  have hrad : ∀ n (ω : sphere (0 : E) 1),
      radInt (f n) ω = ∫ r in Ioi 0, kern (ε n) r * H (r, ω) := by
    intro n ω
    unfold radInt
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hω : ‖(ω : E)‖ = 1 := by simp
    have hr0 : 0 < r := hr
    simp only [f, H, norm_smul, hω, Real.norm_of_nonneg hr0.le, mul_one, real_inner_smul_left]
    field_simp
    rw [show d = finrank ℝ E from rfl]; ring
  have hG1 : ∀ ω : sphere (0 : E) 1, ⟪F ω, ω⟫_ℝ = H (1, ω) := by
    intro ω; simp [H, real_inner_comm]
  have hK : IsCompact (Icc (1 / 2 : ℝ) 1 ×ˢ sphere (0 : E) 1) :=
    isCompact_Icc.prod (isCompact_sphere 0 1)
  have huc := hK.uniformContinuousOn_of_continuous hH.continuousOn
  have hbound : ∀ δ > 0, ∀ᶠ n in atTop, ∀ ω : sphere (0 : E) 1,
      |radInt (f n) ω - ⟪F ω, ω⟫_ℝ| ≤ δ := by
    intro δ hδ
    obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff.1 huc δ hδ
    filter_upwards [hevt η hη] with n hn ω
    have hk1 := kern_integral (hε0 n) (hε1 n)
    have hks : HasCompactSupport (kern (ε n)) :=
      HasCompactSupport.intro (isCompact_Icc (a := 1 - ε n) (b := 1))
        fun r hr => kern_eq_zero (hε0 n) hr
    have hki : Integrable (kern (ε n)) := (kern_continuous _).integrable_of_hasCompactSupport hks
    have hkHi : ∀ c : ℝ → ℝ, Continuous c →
        IntegrableOn (fun r => kern (ε n) r * c r) (Ioi 0) := fun c hc =>
      (((kern_continuous _).mul hc).integrable_of_hasCompactSupport hks.mul_right).integrableOn
    have e1 : H (1, ω) = ∫ r in Ioi 0, kern (ε n) r * H (1, ω) := by
      rw [integral_mul_const, hk1, one_mul]
    have i1 := hkHi (fun r => H (r, (ω : E))) (hH.comp (continuous_id.prodMk continuous_const))
    have i2 := hkHi (fun _ => H (1, (ω : E))) continuous_const
    rw [hrad, hG1, e1, ← integral_sub i1 i2]
    calc |∫ r in Ioi 0, (kern (ε n) r * H (r, ω) - kern (ε n) r * H (1, ω))|
        ≤ ∫ r in Ioi 0, kern (ε n) r * δ := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (hki.integrableOn.mul_const δ)
            (Eventually.of_forall fun r => ?_)
          by_cases hr : r ∈ Icc (1 - ε n) 1
          · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (kern_nonneg (hε0 n) r)]
            refine mul_le_mul_of_nonneg_left ?_ (kern_nonneg (hε0 n) r)
            have hmem1 : (r, (ω : E)) ∈ Icc (1 / 2 : ℝ) 1 ×ˢ sphere (0 : E) 1 :=
              ⟨⟨by linarith [hr.1, hε2 n], hr.2⟩, ω.2⟩
            have hmem2 : ((1 : ℝ), (ω : E)) ∈ Icc (1 / 2 : ℝ) 1 ×ˢ sphere (0 : E) 1 :=
              ⟨⟨by norm_num, le_rfl⟩, ω.2⟩
            have hd : dist (r, (ω : E)) (1, (ω : E)) < η := by
              rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_sub_comm,
                abs_of_nonneg (by linarith [hr.2])]
              simp only [max_eq_left (show (0 : ℝ) ≤ 1 - r by linarith [hr.2])]
              linarith [hr.1]
            exact (hη' _ hmem1 _ hmem2 hd).le
          · rw [kern_eq_zero (hε0 n) hr]; simp
      _ = δ := by rw [integral_mul_const, hk1, one_mul]
  have hG1c : Continuous fun ω : sphere (0 : E) 1 => ⟪F ω, ω⟫_ℝ :=
    (hF.continuous.comp continuous_subtype_val).inner continuous_subtype_val
  have hG1i : Integrable (fun ω : sphere (0 : E) 1 => ⟪F ω, ω⟫_ℝ) σ :=
    hG1c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hR : Tendsto (fun n => ∫ ω, radInt (f n) ω ∂σ) atTop
      (𝓝 (∫ ω : sphere (0 : E) 1, ⟪F ω, ω⟫_ℝ ∂σ)) := by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    have hC : 0 ≤ σ.real univ := measureReal_nonneg
    filter_upwards [hbound (δ / (σ.real univ + 1)) (by positivity)] with n hn
    rw [Real.dist_eq, ← integral_sub (polar_integral μ (hfi n)).1 hG1i, ← Real.norm_eq_abs]
    calc ‖∫ ω, (radInt (f n) ω - ⟪F ω, ω⟫_ℝ) ∂σ‖ ≤ δ / (σ.real univ + 1) * σ.real univ :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs]; exact hn ω)
      _ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  exact tendsto_nhds_unique hL (hR.congr fun n => ((hA n).trans (polar_integral μ (hfi n)).2).symm)

end InverseProblemsLean.PDE
