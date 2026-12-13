import InverseProblemsLean.PDE.Divergence

/-!
# Green's identities on the unit ball

With `∂_ν u (ω) = Du(ω) ω` on the unit sphere and `σ = μ.toSphere`:
* first identity: `∫_B (vΔu + ∇v·∇u) = ∫_S v ∂_ν u` (`green_first`);
* second identity: `∫_B (vΔu − uΔv) = ∫_S (v ∂_ν u − u ∂_ν v)` (`green_second`);
* harmonic functions: `∫_S ∂_ν u = 0` and `∫_B |∇u|² = ∫_S u ∂_ν u` (`harmonic_flux`, `harmonic_energy`).
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- the gradient as a vector, `∇u = Σ ∂_i u e_i` -/
noncomputable def gradv (u : E → ℝ) (x : E) : E := ∑ i, fderiv ℝ u x (bas E i) • bas E i

lemma inner_gradv (u : E → ℝ) (x : E) (j) : ⟪bas E j, gradv u x⟫_ℝ = fderiv ℝ u x (bas E j) :=
  (bas E).orthonormal.inner_right_fintype _ j

lemma gradv_inner (u : E → ℝ) (x w : E) : ⟪gradv u x, w⟫_ℝ = fderiv ℝ u x w := by
  conv_rhs => rw [← (bas E).sum_repr' w]
  simp only [gradv, sum_inner, real_inner_smul_left, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

lemma gradv_contDiff {u : E → ℝ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (gradv u) := by
  unfold gradv
  exact ContDiff.sum fun i _ =>
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).smul contDiff_const

lemma divg_smul_gradv {u v : E → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) (x : E) :
    divg (fun y => v y • gradv u y) x =
      v x * Δ u x + ∑ i, fderiv ℝ v x (bas E i) * fderiv ℝ u x (bas E i) := by
  have hF : ContDiff ℝ 1 fun y => v y • gradv u y := hv.smul (gradv_contDiff hu)
  have hFd := hF.differentiable (by norm_num)
  have hud : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hvd := hv.differentiable (by norm_num)
  have hj : ∀ j, ⟪fderiv ℝ (fun y => v y • gradv u y) x (bas E j), bas E j⟫_ℝ =
      v x * fderiv ℝ (fderiv ℝ u) x (bas E j) (bas E j) +
        fderiv ℝ v x (bas E j) * fderiv ℝ u x (bas E j) := by
    intro j
    rw [real_inner_comm, ← fderiv_inner_const (hFd x)]
    have e : (fun y => ⟪bas E j, v y • gradv u y⟫_ℝ) = fun y => v y * fderiv ℝ u y (bas E j) := by
      funext y; rw [real_inner_smul_right, inner_gradv]
    rw [e]
    have h := (hvd x).hasFDerivAt.mul ((hud x).hasFDerivAt.clm_apply (hasFDerivAt_const (bas E j) x))
    rw [show fderiv ℝ (fun y => v y * fderiv ℝ u y (bas E j)) x = _ from h.fderiv]
    simp; ring
  simp only [divg, hj, Finset.sum_add_distrib, ← Finset.mul_sum, laplacian_eq_sum]

lemma laplacian_continuous {u : E → ℝ} (hu : ContDiff ℝ 2 u) : Continuous (Δ u) := by
  have e : Δ u = fun x => ∑ i, fderiv ℝ (fderiv ℝ u) x (bas E i) (bas E i) :=
    funext (laplacian_eq_sum u)
  rw [e]
  have h2 : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  exact continuous_finsetSum _ fun i _ => (h2.clm_apply continuous_const).clm_apply continuous_const

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Green's first identity** on the unit ball -/
theorem green_first {u v : E → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) :
    ∫ x in ball (0 : E) 1, (v x * Δ u x + ∑ i, fderiv ℝ v x (bas E i) * fderiv ℝ u x (bas E i)) ∂μ =
      ∫ ω : sphere (0 : E) 1, v ω * fderiv ℝ u ω ω ∂μ.toSphere := by
  calc _ = ∫ x in ball (0 : E) 1, divg (fun y => v y • gradv u y) x ∂μ :=
        setIntegral_congr_fun measurableSet_ball fun x _ => (divg_smul_gradv hu hv x).symm
    _ = ∫ ω : sphere (0 : E) 1, ⟪v ω • gradv u ω, ω⟫_ℝ ∂μ.toSphere :=
        divergence_ball μ (hv.smul (gradv_contDiff hu))
    _ = _ := integral_congr_ae (Eventually.of_forall fun ω => by
        simp only [real_inner_smul_left, gradv_inner])

lemma intB {g : E → ℝ} (hg : Continuous g) : IntegrableOn g (ball (0 : E) 1) μ :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

lemma intS {g : E → ℝ} (hg : Continuous g) :
    Integrable (fun ω : sphere (0 : E) 1 => g ω) μ.toSphere := by
  haveI : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  exact (hg.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma normal_continuous {u : E → ℝ} (hu : ContDiff ℝ 1 u) : Continuous fun x => fderiv ℝ u x x :=
  (hu.continuous_fderiv (by norm_num)).clm_apply continuous_id

/-- **Green's second identity** on the unit ball -/
theorem green_second {u v : E → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ∫ x in ball (0 : E) 1, (v x * Δ u x - u x * Δ v x) ∂μ =
      ∫ ω : sphere (0 : E) 1, (v ω * fderiv ℝ u ω ω - u ω * fderiv ℝ v ω ω) ∂μ.toSphere := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have h1 := green_first μ hu hv1
  have h2 := green_first μ hv hu1
  have cD : ∀ {w : E → ℝ}, ContDiff ℝ 1 w → ∀ i, Continuous fun x => fderiv ℝ w x (bas E i) :=
    fun hw i => (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have cS : Continuous fun x => ∑ i, fderiv ℝ v x (bas E i) * fderiv ℝ u x (bas E i) :=
    continuous_finsetSum _ fun i _ => (cD hv1 i).mul (cD hu1 i)
  have cS' : Continuous fun x => ∑ i, fderiv ℝ u x (bas E i) * fderiv ℝ v x (bas E i) :=
    continuous_finsetSum _ fun i _ => (cD hu1 i).mul (cD hv1 i)
  have iA : IntegrableOn (fun x => v x * Δ u x +
      ∑ i, fderiv ℝ v x (bas E i) * fderiv ℝ u x (bas E i)) (ball (0 : E) 1) μ :=
    intB μ ((hv.continuous.mul (laplacian_continuous hu)).add cS)
  have iB : IntegrableOn (fun x => u x * Δ v x +
      ∑ i, fderiv ℝ u x (bas E i) * fderiv ℝ v x (bas E i)) (ball (0 : E) 1) μ :=
    intB μ ((hu.continuous.mul (laplacian_continuous hv)).add cS')
  have sA : Integrable (fun ω : sphere (0 : E) 1 => v ω * fderiv ℝ u ω ω) μ.toSphere :=
    intS μ (hv.continuous.mul (normal_continuous hu1))
  have sB : Integrable (fun ω : sphere (0 : E) 1 => u ω * fderiv ℝ v ω ω) μ.toSphere :=
    intS μ (hu.continuous.mul (normal_continuous hv1))
  calc _ = (∫ x in ball (0 : E) 1, (v x * Δ u x +
            ∑ i, fderiv ℝ v x (bas E i) * fderiv ℝ u x (bas E i)) ∂μ) -
          ∫ x in ball (0 : E) 1, (u x * Δ v x +
            ∑ i, fderiv ℝ u x (bas E i) * fderiv ℝ v x (bas E i)) ∂μ := by
        rw [← integral_sub iA iB]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have : ∑ i, fderiv ℝ v x (bas E i) * fderiv ℝ u x (bas E i) =
            ∑ i, fderiv ℝ u x (bas E i) * fderiv ℝ v x (bas E i) :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        simp only [this]; ring
    _ = _ := by rw [h1, h2, ← integral_sub sA sB]

/-- the flux of a harmonic function through the sphere vanishes -/
theorem harmonic_flux {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hΔ : ∀ x ∈ ball (0 : E) 1, Δ u x = 0) :
    ∫ ω : sphere (0 : E) 1, fderiv ℝ u ω ω ∂μ.toSphere = 0 := by
  have h := green_first μ hu (contDiff_const (c := (1 : ℝ)))
  have h0 : ∀ x, fderiv ℝ (fun _ : E => (1 : ℝ)) x = 0 := fun x => fderiv_const_apply _
  simp only [one_mul, h0, Pi.zero_apply, ContinuousLinearMap.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero] at h
  rw [← h, setIntegral_congr_fun measurableSet_ball hΔ]
  simp

/-- **energy identity** for harmonic functions: `∫_B |∇u|² = ∫_S u ∂_ν u` -/
theorem harmonic_energy {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hΔ : ∀ x ∈ ball (0 : E) 1, Δ u x = 0) :
    ∫ x in ball (0 : E) 1, ∑ i, fderiv ℝ u x (bas E i) ^ 2 ∂μ =
      ∫ ω : sphere (0 : E) 1, u ω * fderiv ℝ u ω ω ∂μ.toSphere := by
  rw [← green_first μ hu (hu.of_le (by norm_num))]
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  simp only [hΔ x hx, mul_zero, zero_add, sq]

end InverseProblemsLean.PDE
