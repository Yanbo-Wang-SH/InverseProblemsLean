import InverseProblemsLean.PDE.Green
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Green's representation formula in three dimensions

For `u ∈ C²` and `x₀` in the unit ball of a 3-dimensional real inner product space with
additive Haar measure `μ`, `σ = μ.toSphere`, `c = σ(S)` and `G(x) = ‖x - x₀‖⁻¹`,
`c·u(x₀) = ∫_S (G ∂_ν u - u ∂_ν G) dσ - ∫_B G Δu dμ` (`green_representation`).
For Lebesgue measure `c = 4π`.  Consequence: the mean value property of harmonic functions.

Proof: Green's second identity with the regularised kernel `G_ε = η(r/ε - 1)/r`, `r = ‖x-x₀‖`,
whose Laplacian is `Q'(r/ε)/(ε r²)` with `Q(s) = s η'(s-1) - η(s-1)`, supported in `ε ≤ r ≤ 2ε`
and of total mass `-c`; let `ε → 0`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian

namespace InverseProblemsLean.PDE

local notation "sT" => Real.smoothTransition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- the Laplacian commutes with translations -/
lemma laplacian_comp_sub (f : E → ℝ) (a x : E) :
    Δ (fun y => f (y - a)) x = Δ f (x - a) := by
  rw [laplacian_eq_sum, laplacian_eq_sum]
  have e : fderiv ℝ (fun y => f (y - a)) = fun y => fderiv ℝ f (y - a) :=
    funext fun y => fderiv_comp_sub a
  rw [e, fderiv_comp_sub (f := fderiv ℝ f) a]

/-! ## the regularised radial profile -/

lemma sT_hasDerivAt (t : ℝ) : HasDerivAt sT (deriv sT t) t :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) t).hasDerivAt

lemma dsT_hasDerivAt (t : ℝ) : HasDerivAt (deriv sT) (deriv (deriv sT) t) t :=
  ((Real.smoothTransition.contDiff (n := 2)).differentiable_deriv_two t).hasDerivAt

lemma d2sT_eq_zero {y : ℝ} (hy : y < 0 ∨ 1 < y) : deriv (deriv sT) y = 0 := by
  rcases hy with hy | hy
  · have : deriv sT =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hy] with z hz using deriv_sT_eq_zero (Or.inl hz)
    rw [this.deriv_eq]; simp
  · have : deriv sT =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using deriv_sT_eq_zero (Or.inr hz)
    rw [this.deriv_eq]; simp

/-- `Q(s) = s η'(s-1) - η(s-1)` (so that `r²ψ_ε'(r) = Q(r/ε)`) -/
noncomputable def Qf (s : ℝ) : ℝ := s * deriv sT (s - 1) - sT (s - 1)
/-- `Q'(s) = s η''(s-1)` -/
noncomputable def Qd (s : ℝ) : ℝ := s * deriv (deriv sT) (s - 1)

lemma Qf_hasDerivAt (s : ℝ) : HasDerivAt Qf (Qd s) s := by
  have a : HasDerivAt (fun s : ℝ => deriv sT (s - 1)) (deriv (deriv sT) (s - 1)) s :=
    HasDerivAt.comp_sub_const s 1 (dsT_hasDerivAt (s - 1))
  have b : HasDerivAt (fun s : ℝ => sT (s - 1)) (deriv sT (s - 1)) s :=
    HasDerivAt.comp_sub_const s 1 (sT_hasDerivAt (s - 1))
  have := ((hasDerivAt_id' s).mul a).sub b
  unfold Qf
  convert this using 1
  simp only [Qd]; ring

lemma d2sT_continuous : Continuous (deriv (deriv sT)) :=
  (ContDiff.iterate_deriv 2 (Real.smoothTransition.contDiff (n := ⊤))).continuous

lemma Qd_continuous : Continuous Qd :=
  continuous_id.mul (d2sT_continuous.comp (continuous_id.sub continuous_const))

/-- `ψ_ε(r) = η(r/ε - 1)/r` -/
noncomputable def psi (ε r : ℝ) : ℝ := sT (r / ε - 1) * r⁻¹

lemma psi_hasDerivAt {ε r : ℝ} (hε : 0 < ε) (hr : r ≠ 0) :
    HasDerivAt (psi ε) (Qf (r / ε) / r ^ 2) r := by
  have h1 : HasDerivAt (fun r : ℝ => r / ε - 1) (1 / ε) r :=
    ((hasDerivAt_id r).div_const ε).sub_const 1
  have := ((sT_hasDerivAt (r / ε - 1)).comp r h1).mul (hasDerivAt_inv hr)
  convert this using 1
  all_goals first | rfl | (unfold Qf; simp only [Function.comp_apply]; generalize deriv sT (r / ε - 1) = A; generalize sT (r / ε - 1) = B; field_simp; ring)

lemma psi'_hasDerivAt {ε r : ℝ} (hε : 0 < ε) (hr : r ≠ 0) :
    HasDerivAt (fun r => Qf (r / ε) / r ^ 2)
      ((Qd (r / ε) * (1 / ε) * r ^ 2 - Qf (r / ε) * (2 * r)) / (r ^ 2) ^ 2) r := by
  have h1 : HasDerivAt (fun r : ℝ => r / ε) (1 / ε) r := (hasDerivAt_id r).div_const ε
  have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  exact ((Qf_hasDerivAt (r / ε)).comp r h1).div hp (pow_ne_zero 2 hr)

lemma psi_eq_zero {ε r : ℝ} (hε : 0 < ε) (hr : r ≤ ε) : psi ε r = 0 := by
  rw [psi, Real.smoothTransition.zero_of_nonpos, zero_mul]
  rw [sub_nonpos, div_le_one hε]; exact hr

lemma psi_eq_inv {ε r : ℝ} (hε : 0 < ε) (hr : 2 * ε ≤ r) : psi ε r = r⁻¹ := by
  rw [psi, Real.smoothTransition.one_of_one_le, one_mul]
  rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith

lemma psi_contDiffAt {ε r : ℝ} (hr : r ≠ 0) : ContDiffAt ℝ 2 (psi ε) r :=
  ((Real.smoothTransition.contDiff.comp ((contDiff_id.div_const ε).sub contDiff_const)).contDiffAt).mul
    (contDiffAt_inv ℝ hr)

/-- the regularised kernel centred at `0`: `P_ε(y) = ψ_ε(‖y‖)` -/
noncomputable def Pk (ε : ℝ) (y : E) : ℝ := psi ε ‖y‖

/-- its Laplacian `Q'(‖y‖/ε)/(ε‖y‖²)` -/
noncomputable def Lk (ε : ℝ) (y : E) : ℝ := Qd (‖y‖ / ε) / (ε * ‖y‖ ^ 2)

lemma Pk_eventually_zero {ε : ℝ} (hε : 0 < ε) : Pk ε =ᶠ[𝓝 (0 : E)] fun _ => 0 := by
  filter_upwards [ball_mem_nhds (0 : E) hε] with y hy
  exact psi_eq_zero hε (by rw [mem_ball_zero_iff] at hy; exact hy.le)

lemma Pk_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (Pk ε : E → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst hy; exact contDiffAt_const.congr_of_eventuallyEq (Pk_eventually_zero hε)
  · exact (psi_contDiffAt (norm_ne_zero_iff.2 hy)).comp y (contDiffAt_norm ℝ hy)

lemma laplacian_Pk (hd : finrank ℝ E = 3) {ε : ℝ} (hε : 0 < ε) (y : E) :
    Δ (Pk ε : E → ℝ) y = Lk ε y := by
  by_cases hy : y = 0
  · subst hy
    rw [(laplacian_congr_nhds (Pk_eventually_zero hε)).eq_of_nhds, laplacian_const, Lk]; simp
  · have hr : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    have hr' : ∀ᶠ t in 𝓝 ‖y‖, t ≠ 0 := isOpen_ne.mem_nhds hr
    have h := laplacian_radial (ψ := psi ε) (ψ' := fun r => Qf (r / ε) / r ^ 2)
      (ψ'' := fun r => (Qd (r / ε) * (1 / ε) * r ^ 2 - Qf (r / ε) * (2 * r)) / (r ^ 2) ^ 2) hy
      (by filter_upwards [hr'] with t ht using psi_contDiffAt ht)
      (by filter_upwards [hr'] with t ht using psi_hasDerivAt hε ht)
      (psi'_hasDerivAt hε hr)
    rw [show Pk ε = fun y : E => psi ε ‖y‖ from rfl, h, hd, Lk, smul_eq_mul]
    field_simp
    ring

lemma Qd_eq_zero {s : ℝ} (hs : s < 1 ∨ 2 < s) : Qd s = 0 := by
  rw [Qd, d2sT_eq_zero, mul_zero]
  rcases hs with h | h
  · left; linarith
  · right; linarith

lemma Lk_eq_zero {ε : ℝ} (hε : 0 < ε) {y : E} (hy : ‖y‖ < ε ∨ 2 * ε < ‖y‖) : Lk ε y = 0 := by
  rw [Lk, Qd_eq_zero, zero_div]
  rcases hy with h | h
  · left; rwa [div_lt_one hε]
  · right; rw [lt_div_iff₀ hε]; linarith

lemma Lk_continuous (hd : finrank ℝ E = 3) {ε : ℝ} (hε : 0 < ε) : Continuous (Lk ε : E → ℝ) := by
  have e : (Lk ε : E → ℝ) = Δ (Pk ε : E → ℝ) := funext fun y => (laplacian_Pk hd hε y).symm
  rw [e]; exact laplacian_continuous (Pk_contDiff hε)

lemma Qd_bound : ∃ K, 0 ≤ K ∧ ∀ s, |Qd s| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    Qd_continuous.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ Icc (1 : ℝ) 2
  · exact (Real.norm_eq_abs _ ▸ hK s hs).trans (le_max_left _ _)
  · rw [Qd_eq_zero (by rcases not_and_or.1 hs with h | h <;> [left; right] <;> linarith [not_le.1 h])]
    simp

lemma Qd_mass {ε : ℝ} (hε : 0 < ε) : ∫ r in Icc ε (2 * ε), Qd (r / ε) / ε = -1 := by
  have hsub : ∫ r in Icc ε (2 * ε), Qd (r / ε) / ε = ∫ r in Icc (ε / 2) (3 * ε), Qd (r / ε) / ε := by
    symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Icc_subset_Icc (by linarith) (by linarith)) fun r hr => ?_
    rw [Qd_eq_zero, zero_div]
    rcases not_and_or.1 hr.2 with h | h
    · left; rw [div_lt_one hε]; linarith [not_le.1 h]
    · right; rw [lt_div_iff₀ hε]; linarith [not_le.1 h]
  have hd : ∀ r, HasDerivAt (fun r => Qf (r / ε)) (Qd (r / ε) / ε) r := fun r => by
    have h1 : HasDerivAt (fun r : ℝ => r / ε) (1 / ε) r := (hasDerivAt_id r).div_const ε
    have := (Qf_hasDerivAt (r / ε)).comp r h1
    convert this using 1
    all_goals first | rfl | ring
  rw [hsub, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      ((Qd_continuous.comp (continuous_id.div_const ε)).div_const ε |>.intervalIntegrable _ _)]
  have e1 : 3 * ε / ε = 3 := by field_simp
  have e2 : ε / 2 / ε = 1 / 2 := by field_simp
  simp only [e1, e2, Qf]
  rw [deriv_sT_eq_zero (Or.inr (by norm_num)), Real.smoothTransition.one_of_one_le (by norm_num),
    deriv_sT_eq_zero (Or.inl (by norm_num)), Real.smoothTransition.zero_of_nonpos (by norm_num)]
  norm_num

variable [MeasurableSpace E] [BorelSpace E]

/-- **the shell limit**: `∫ u(y) ΔP_ε(y - x₀) dμ → -σ(S) u(x₀)` -/
theorem shell_limit (hd : finrank ℝ E = 3) (μ : Measure E) [μ.IsAddHaarMeasure] {u : E → ℝ}
    (hu : Continuous u) (x0 : E) :
    Tendsto (fun ε => ∫ y, u y * Lk ε (y - x0) ∂μ) (𝓝[>] 0)
      (𝓝 (-(μ.toSphere.real univ) * u x0)) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set σ := μ.toSphere
  obtain ⟨K, hK0, hK⟩ := Qd_bound
  -- the radial integral for fixed `ε`
  have hrad : ∀ ε > 0, ∀ ω : sphere (0 : E) 1,
      radInt (fun y => u (x0 + y) * Lk ε y) ω =
        ∫ r in Icc ε (2 * ε), u (x0 + r • (ω : E)) * (Qd (r / ε) / ε) := by
    intro ε hε ω
    have hω : ‖(ω : E)‖ = 1 := by simp
    calc radInt (fun y => u (x0 + y) * Lk ε y) ω
        = ∫ r in Ioi 0, u (x0 + r • (ω : E)) * (Qd (r / ε) / ε) := by
          unfold radInt
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          have hr0 : 0 < r := hr
          simp only [Lk, norm_smul, hω, Real.norm_of_nonneg hr0.le, mul_one, hd]
          field_simp
          rw [show (3 : ℕ) - 1 = 2 from rfl]; ring
      _ = _ := by
          refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
            (fun r hr => show r ∈ Ioi 0 from lt_of_lt_of_le hε hr.1) fun r hr => ?_
          rw [Qd_eq_zero, zero_div, mul_zero]
          rcases not_and_or.1 hr.2 with h | h
          · left; rw [div_lt_one hε]; linarith [not_le.1 h]
          · right; rw [lt_div_iff₀ hε]; linarith [not_le.1 h]
  -- integrability
  have hgi : ∀ ε > 0, Integrable (fun y => u (x0 + y) * Lk ε y) μ := by
    intro ε hε
    refine ((hu.comp (continuous_const.add continuous_id)).mul
      (Lk_continuous hd hε)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (2 * ε)) fun y hy => ?_
    show u (x0 + y) * Lk ε y = 0
    rw [Lk_eq_zero hε (Or.inr (by simpa using hy)), mul_zero]
  have htrans : ∀ ε, ∫ y, u y * Lk ε (y - x0) ∂μ = ∫ y, u (x0 + y) * Lk ε y ∂μ := by
    intro ε
    rw [← integral_add_left_eq_self (fun y => u y * Lk ε (y - x0)) x0]
    simp
  -- the uniform estimate
  have hbound : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω : sphere (0 : E) 1,
      |radInt (fun y => u (x0 + y) * Lk ε y) ω - (-u x0)| ≤ K * δ := by
    intro δ hδ
    obtain ⟨η, hη, hη'⟩ := Metric.continuous_iff.1 hu x0 δ hδ
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < η / 2 by positivity)] with ε hε ω
    have hε0 : 0 < ε := hε.1
    have hω : ‖(ω : E)‖ = 1 := by simp
    have hc1 : Continuous fun r : ℝ => u (x0 + r • (ω : E)) :=
      hu.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hc2 : Continuous fun r : ℝ => Qd (r / ε) / ε :=
      (Qd_continuous.comp (continuous_id.div_const ε)).div_const ε
    have e : -u x0 = ∫ r in Icc ε (2 * ε), u x0 * (Qd (r / ε) / ε) := by
      rw [integral_const_mul, Qd_mass hε0]; ring
    have i1 : IntegrableOn (fun r => u (x0 + r • (ω : E)) * (Qd (r / ε) / ε)) (Icc ε (2 * ε)) :=
      (hc1.mul hc2).integrableOn_Icc
    have i2 : IntegrableOn (fun r => u x0 * (Qd (r / ε) / ε)) (Icc ε (2 * ε)) :=
      (continuous_const.mul hc2).integrableOn_Icc
    rw [hrad ε hε0, e, ← integral_sub i1 i2]
    have hvol : volume.real (Icc ε (2 * ε)) = ε := by
      rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    calc |∫ r in Icc ε (2 * ε), (u (x0 + r • (ω : E)) * (Qd (r / ε) / ε) - u x0 * (Qd (r / ε) / ε))|
        ≤ δ * (K / ε) * volume.real (Icc ε (2 * ε)) := by
          rw [← Real.norm_eq_abs]
          refine norm_setIntegral_le_of_norm_le_const (by simp) fun r hr => ?_
          have hr0 : 0 < r := lt_of_lt_of_le hε0 hr.1
          rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hε0]
          refine mul_le_mul ?_ (div_le_div_of_nonneg_right (hK _) hε0.le) (by positivity)
            hδ.le
          have : dist (x0 + r • (ω : E)) x0 < η := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hω, Real.norm_of_nonneg hr0.le,
              mul_one]
            linarith [hr.2, hε.2]
          exact (hη' _ this).le
      _ = K * δ := by rw [hvol]; field_simp
  -- assemble
  refine Metric.tendsto_nhds.2 fun δ' hδ' => ?_
  have hC : 0 ≤ σ.real univ := measureReal_nonneg
  set δ := δ' / ((K + 1) * (σ.real univ + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  filter_upwards [hbound δ hδ, self_mem_nhdsWithin] with ε hε hε0
  have hε0' : 0 < ε := hε0
  obtain ⟨hint, heq⟩ := polar_integral μ (hgi ε hε0')
  rw [htrans, heq, Real.dist_eq]
  have hci : Integrable (fun _ : sphere (0 : E) 1 => -u x0) σ := integrable_const _
  have e2 : -σ.real univ * u x0 = ∫ _ : sphere (0 : E) 1, -u x0 ∂σ := by
    rw [integral_const, smul_eq_mul]; ring
  rw [e2, ← integral_sub hint hci, ← Real.norm_eq_abs]
  calc ‖∫ ω, (radInt (fun y => u (x0 + y) * Lk ε y) ω - -u x0) ∂σ‖ ≤ K * δ * σ.real univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact hε ω)
    _ < δ' := by
        rw [hδdef]
        have h1 : K * (δ' / ((K + 1) * (σ.real univ + 1))) * σ.real univ
            = δ' * (K / (K + 1)) * (σ.real univ / (σ.real univ + 1)) := by
          field_simp
        rw [h1]
        have a1 : K / (K + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
        have a2 : σ.real univ / (σ.real univ + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
        have a3 : 0 ≤ K / (K + 1) := by positivity
        have a4 : 0 ≤ σ.real univ / (σ.real univ + 1) := by positivity
        have a5 : K / (K + 1) * (σ.real univ / (σ.real univ + 1)) < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_right a3 a2.le) a1
        calc δ' * (K / (K + 1)) * (σ.real univ / (σ.real univ + 1))
            = δ' * (K / (K + 1) * (σ.real univ / (σ.real univ + 1))) := by ring
          _ < δ' * 1 := mul_lt_mul_of_pos_left a5 hδ'
          _ = δ' := mul_one _

lemma integrableOn_inv_norm_sub [Nontrivial E] (hd : finrank ℝ E = 3) (μ : Measure E)
    [μ.IsAddHaarMeasure] {x0 : E} (hx0 : x0 ∈ ball (0 : E) 1) :
    IntegrableOn (fun y => ‖y - x0‖⁻¹) (closedBall (0 : E) 1) μ := by
  have h2 : IntegrableOn (fun x : E => ‖x‖⁻¹) (ball (0 : E) 2) μ := by
    rw [integrableOn_fun_norm_addHaar μ (f := fun r : ℝ => r⁻¹), hd]
    have : IntegrableOn (fun y : ℝ => y) (Ioo 0 2) :=
      (continuous_id.integrableOn_Icc (a := 0) (b := 2)).mono_set Ioo_subset_Icc_self
    refine this.congr_fun (fun y hy => ?_) measurableSet_Ioo
    have : (y : ℝ) ≠ 0 := hy.1.ne'
    simp only [smul_eq_mul]; field_simp
  have hi := (h2.integrable_indicator measurableSet_ball).comp_sub_right x0
  refine (hi.integrableOn (s := closedBall (0 : E) 1)).congr_fun (fun y hy => ?_)
    measurableSet_closedBall
  have : y - x0 ∈ ball (0 : E) 2 := by
    rw [mem_ball_zero_iff]
    rw [mem_closedBall_zero_iff] at hy
    rw [mem_ball_zero_iff] at hx0
    calc ‖y - x0‖ ≤ ‖y‖ + ‖x0‖ := norm_sub_le _ _
      _ < 2 := by linarith
  simp [indicator_of_mem this]

/-- **Green's representation formula** (dimension 3): with `G(x) = ‖x - x₀‖⁻¹` and
`c = σ(S)`, `c·u(x₀) = ∫_S (G ∂_ν u - u ∂_ν G) dσ - ∫_B G Δu dμ`. -/
theorem green_representation (hd : finrank ℝ E = 3) (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : E → ℝ} (hu : ContDiff ℝ 2 u) {x0 : E} (hx0 : x0 ∈ ball (0 : E) 1) :
    μ.toSphere.real univ * u x0 =
      ∫ ω : sphere (0 : E) 1, (‖(ω : E) - x0‖⁻¹ * fderiv ℝ u ω ω -
          u ω * fderiv ℝ (fun x => ‖x - x0‖⁻¹) ω ω) ∂μ.toSphere -
        ∫ x in ball (0 : E) 1, ‖x - x0‖⁻¹ * Δ u x ∂μ := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set σ := μ.toSphere
  set ρ := 1 - ‖x0‖ with hρ
  have hρ0 : 0 < ρ := by rw [mem_ball_zero_iff] at hx0; linarith
  set Gε : ℝ → E → ℝ := fun ε x => Pk ε (x - x0) with hGε
  have hGc : ∀ ε > 0, ContDiff ℝ 2 (Gε ε) := fun ε hε =>
    (Pk_contDiff hε).comp (contDiff_id.sub contDiff_const)
  have hΔG : ∀ ε > 0, ∀ x, Δ (Gε ε) x = Lk ε (x - x0) := fun ε hε x => by
    rw [hGε]; simp only []
    rw [laplacian_comp_sub (Pk ε) x0 x, laplacian_Pk hd hε]
  -- on and near the sphere the regularised kernel is the true one
  have hfar : ∀ ε > 0, 2 * ε < ρ → ∀ ω : sphere (0 : E) 1,
      Gε ε =ᶠ[𝓝 (ω : E)] fun x => ‖x - x0‖⁻¹ := by
    intro ε hε hερ ω
    have hω : 2 * ε < ‖(ω : E) - x0‖ := by
      have : ‖(ω : E)‖ = 1 := by simp
      have := norm_sub_norm_le (ω : E) x0
      linarith
    have : IsOpen {x : E | 2 * ε < ‖x - x0‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    filter_upwards [this.mem_nhds hω] with x hx
    exact psi_eq_inv hε hx.le
  have hsph : ∀ ε > 0, 2 * ε < ρ →
      ∫ ω : sphere (0 : E) 1, (Gε ε ω * fderiv ℝ u ω ω - u ω * fderiv ℝ (Gε ε) ω ω) ∂σ =
      ∫ ω : sphere (0 : E) 1, (‖(ω : E) - x0‖⁻¹ * fderiv ℝ u ω ω -
          u ω * fderiv ℝ (fun x => ‖x - x0‖⁻¹) ω ω) ∂σ := by
    intro ε hε hερ
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [(hfar ε hε hερ ω).eq_of_nhds, (hfar ε hε hερ ω).fderiv_eq]
  -- the shell term lives in the ball
  have hshell : ∀ ε > 0, 2 * ε < ρ →
      ∫ x in ball (0 : E) 1, u x * Δ (Gε ε) x ∂μ = ∫ x, u x * Lk ε (x - x0) ∂μ := by
    intro ε hε hερ
    rw [setIntegral_congr_fun measurableSet_ball fun x _ => by rw [hΔG ε hε x]]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [Lk_eq_zero hε (Or.inr ?_), mul_zero]
    rw [mem_ball_zero_iff, not_lt] at hx
    have := norm_sub_norm_le x x0
    linarith
  -- Green's second identity for each `ε`
  have hgreen : ∀ ε > 0, 2 * ε < ρ →
      (∫ x in ball (0 : E) 1, Gε ε x * Δ u x ∂μ) - ∫ x, u x * Lk ε (x - x0) ∂μ =
        ∫ ω : sphere (0 : E) 1, (‖(ω : E) - x0‖⁻¹ * fderiv ℝ u ω ω -
          u ω * fderiv ℝ (fun x => ‖x - x0‖⁻¹) ω ω) ∂σ := by
    intro ε hε hερ
    have h := green_second μ hu (hGc ε hε)
    have i1 : IntegrableOn (fun x => Gε ε x * Δ u x) (ball (0 : E) 1) μ :=
      intB μ ((hGc ε hε).continuous.mul (laplacian_continuous hu))
    have i2 : IntegrableOn (fun x => u x * Δ (Gε ε) x) (ball (0 : E) 1) μ :=
      intB μ (hu.continuous.mul (laplacian_continuous (hGc ε hε)))
    rw [integral_sub i1 i2, hshell ε hε hερ, hsph ε hε hερ] at h
    exact h
  -- the limit `ε → 0`
  have hlimB : Tendsto (fun ε => ∫ x in ball (0 : E) 1, Gε ε x * Δ u x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x in ball (0 : E) 1, ‖x - x0‖⁻¹ * Δ u x ∂μ)) := by
    have hbd : IntegrableOn (fun x => ‖x - x0‖⁻¹ * ‖Δ u x‖) (ball (0 : E) 1) μ :=
      ((integrableOn_inv_norm_sub hd μ hx0).mul_continuousOn
        (laplacian_continuous hu).norm.continuousOn (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbd ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ((hGc ε hε).continuous.mul (laplacian_continuous hu)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      show ‖psi ε ‖x - x0‖‖ ≤ ‖x - x0‖⁻¹
      rw [psi, norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _),
        Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
      exact mul_le_of_le_one_left (inv_nonneg.2 (norm_nonneg _)) (Real.smoothTransition.le_one _)
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x = x0
      · subst hx
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun ε => ?_)
        simp [hGε, Pk, psi]
      · have hpos : 0 < ‖x - x0‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ‖x - x0‖ / 2 by positivity)] with ε hε
        simp only [hGε, Pk]
        rw [psi_eq_inv hε.1 (by linarith [hε.2])]
  have hlim := hlimB.sub (shell_limit hd μ hu.continuous x0)
  have hconst : Tendsto (fun ε => (∫ x in ball (0 : E) 1, Gε ε x * Δ u x ∂μ) -
      ∫ x, u x * Lk ε (x - x0) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ ω : sphere (0 : E) 1, (‖(ω : E) - x0‖⁻¹ * fderiv ℝ u ω ω -
          u ω * fderiv ℝ (fun x => ‖x - x0‖⁻¹) ω ω) ∂σ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ρ / 2 by positivity)] with ε hε
    exact (hgreen ε hε.1 (by linarith [hε.2])).symm
  have := tendsto_nhds_unique hlim hconst
  rw [← this]; ring

/-- for Lebesgue measure in dimension 3 the sphere has area `4π` -/
lemma toSphere_volume_three (hd : finrank ℝ E = 3) :
    (volume : Measure E).toSphere.real univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, hd, measureReal_def,
    InnerProductSpace.volume_ball_of_dim_odd (k := 1) (by rw [hd])]
  rw [hd]
  simp [Nat.doubleFactorial]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **Green's representation formula for Lebesgue measure** (`c = 4π`) -/
theorem green_representation_volume (hd : finrank ℝ E = 3) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {x0 : E} (hx0 : x0 ∈ ball (0 : E) 1) :
    u x0 = (4 * Real.pi)⁻¹ * ((∫ ω : sphere (0 : E) 1, (‖(ω : E) - x0‖⁻¹ * fderiv ℝ u ω ω -
          u ω * fderiv ℝ (fun x => ‖x - x0‖⁻¹) ω ω) ∂(volume : Measure E).toSphere) -
        ∫ x in ball (0 : E) 1, ‖x - x0‖⁻¹ * Δ u x) := by
  rw [← green_representation hd volume hu hx0, toSphere_volume_three hd]
  field_simp

lemma fderiv_inv_norm_sphere (ω : sphere (0 : E) 1) :
    fderiv ℝ (fun x : E => ‖x‖⁻¹) ω ω = -1 := by
  have hω : ‖(ω : E)‖ = 1 := by simp
  have hne : (ω : E) ≠ 0 := by intro h; rw [h, norm_zero] at hω; exact zero_ne_one hω
  rw [fderiv_radial (ψ := fun t : ℝ => t⁻¹) hne (hasDerivAt_inv (by rw [hω]; norm_num))]
  rw [real_inner_self_eq_norm_sq, hω]; norm_num

/-- **mean value property** of harmonic functions: `σ(S)·u(0) = ∫_S u dσ` -/
theorem harmonic_mean_value (hd : finrank ℝ E = 3) (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hΔ : ∀ x ∈ ball (0 : E) 1, Δ u x = 0) :
    μ.toSphere.real univ * u 0 = ∫ ω : sphere (0 : E) 1, u ω ∂μ.toSphere := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [green_representation hd μ hu (mem_ball_self one_pos)]
  simp only [sub_zero]
  have hB : ∫ x in ball (0 : E) 1, ‖x‖⁻¹ * Δ u x ∂μ = 0 := by
    rw [setIntegral_congr_fun measurableSet_ball fun x hx => by rw [hΔ x hx, mul_zero]]
    simp
  have hS : ∀ ω : sphere (0 : E) 1, ‖(ω : E)‖⁻¹ * fderiv ℝ u ω ω -
      u ω * fderiv ℝ (fun x : E => ‖x‖⁻¹) ω ω = fderiv ℝ u ω ω + u ω := by
    intro ω
    rw [fderiv_inv_norm_sphere ω]
    simp
  simp only [hS, hB, sub_zero]
  rw [integral_add (intS μ (normal_continuous (hu.of_le (by norm_num)))) (intS μ hu.continuous),
    harmonic_flux μ hu hΔ, zero_add]

end InverseProblemsLean.PDE
