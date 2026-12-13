import InverseProblemsLean.PDE.NonStatGen

/-!
# Non-stationary sources: the difference of two media

`|Φ_k * (e^{ikΓ₁}b₁ − e^{ikΓ₂}b₂)| ≤ C (k ‖Γ₁ − Γ₂‖_{C^M} ‖b‖_{C^M} + ‖b₁ − b₂‖_{C^M}) k^{−M}` on `B̄₁`:
write the difference as `∫₀¹ e^{ikΓ_s} a_s ds` with `Γ_s = Γ₂ + s(Γ₁ − Γ₂)`, swap the integrals and
apply the non-stationary phase bound to each phase `Γ_s` (`|∇Γ_s| ≤ 1`).
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Complex
open InverseProblemsLean.LinAlg
open scoped ContDiff

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **the potential of a difference is an average of potentials** -/
lemma conv_sub_eq_integral (hd : finrank ℝ E = 3) (k : ℝ) {h1 h0 : E → ℂ} (hc1 : Continuous h1)
    (hc0 : Continuous h0) (hs1 : HasCompactSupport h1) (hs0 : HasCompactSupport h0)
    {g : ℝ → E → ℂ} {K : Set E} (hK : IsCompact K) (x : E)
    (hgc : ContinuousOn (fun p : E × ℝ => Phi k (p.1 - x) * g p.2 p.1) (K ×ˢ Icc 0 1))
    (hg0 : ∀ s y, y ∉ K → g s y = 0)
    (hgi : ∀ s ∈ Icc (0:ℝ) 1, Integrable (fun y => Phi k (y - x) * g s y))
    (hftc : ∀ y, h1 y - h0 y = ∫ s in (0:ℝ)..1, g s y) :
    conv k h1 x - conv k h0 x = ∫ s in (0:ℝ)..1, conv k (g s) x := by
  unfold conv
  rw [← integral_sub (integrable_conv_integrand' hd k hc1 hs1 x)
    (integrable_conv_integrand' hd k hc0 hs0 x)]
  have h1 : (fun y => Phi k (y - x) * h1 y - Phi k (y - x) * h0 y) =
      fun y => ∫ s in Ioc (0:ℝ) 1, Phi k (y - x) * g s y := by
    funext y
    rw [← mul_sub, hftc y, intervalIntegral.integral_of_le zero_le_one, integral_const_mul]
  rw [h1, intervalIntegral.integral_of_le zero_le_one]
  -- Fubini
  have hint : Integrable (Function.uncurry fun y s => Phi k (y - x) * g s y)
      ((volume : Measure E).prod ((volume : Measure ℝ).restrict (Ioc 0 1))) := by
    have hμ : (volume : Measure E).prod ((volume : Measure ℝ).restrict (Ioc 0 1)) =
        ((volume : Measure E).prod volume).restrict (univ ×ˢ Ioc 0 1) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hμ]
    have hKI : IsCompact (K ×ˢ Icc (0:ℝ) 1) := hK.prod isCompact_Icc
    have hon : IntegrableOn (Function.uncurry fun y s => Phi k (y - x) * g s y)
        (K ×ˢ Icc (0:ℝ) 1) ((volume : Measure E).prod volume) :=
      (hgc.mono fun p hp => hp).integrableOn_compact hKI
    refine hon.of_forall_diff_eq_zero (MeasurableSet.univ.prod measurableSet_Ioc) fun p hp => ?_
    simp only [Function.uncurry_apply_pair, mem_diff, mem_prod, not_and_or] at hp ⊢
    rcases hp.2 with h | h
    · show Phi k (p.1 - x) * g p.2 p.1 = 0
      rw [hg0 p.2 p.1 h, mul_zero]
    · exfalso; exact h (Ioc_subset_Icc_self hp.1.2)
  rw [integral_integral_swap hint]

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
lemma cont_phase_amp {A : Set E} (hA : IsOpen A) {Γ : E → ℝ} (hΓ : ContinuousOn Γ A) {k : ℝ}
    {b : E → ℂ} (hb : Continuous b) (hbs : tsupport b ⊆ A) :
    Continuous fun y => cexp (I * k * Γ y) * b y := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ A
  · have h1 : ContinuousAt Γ y := hΓ.continuousAt (hA.mem_nhds hy)
    exact ((continuous_const.mul Complex.continuous_ofReal).cexp.continuousAt.comp h1).mul
      hb.continuousAt |>.congr (Eventually.of_forall fun z => rfl)
  · have h0 : b =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hbs h)
    have : (fun y => cexp (I * k * Γ y) * b y) =ᶠ[𝓝 y] fun _ => 0 :=
      h0.mono fun z hz => by simp [hz]
    exact (continuousAt_const.congr this.symm)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
lemma BdOn_ofReal {s : Set E} {K : ℕ} {C : ℝ} {f : E → ℝ} (hf : BdOn s K C f) (hC : 0 ≤ C)
    (hs : UniqueDiffOn ℝ s) : BdOn s K C (fun z => ((f z : ℝ) : ℂ)) := by
  have h := hf.clm_comp Complex.ofRealCLM hs
  refine h.mono ?_
  calc ‖Complex.ofRealCLM‖ * C ≤ 1 * C := by gcongr; exact norm_ofRealCLM_le
    _ = C := one_mul C

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
lemma BdOn_smul_real {s : Set E} {K : ℕ} {C : ℝ} {f : E → E} (hf : BdOn s K C f) (hC : 0 ≤ C)
    (hs : UniqueDiffOn ℝ s) (t : ℝ) : BdOn s K (|t| * C) (fun z => t • f z) := by
  have h := hf.clm_comp ((t • ContinuousLinearMap.id ℝ E : E →L[ℝ] E)) hs
  refine h.mono ?_
  have : ‖(t • ContinuousLinearMap.id ℝ E : E →L[ℝ] E)‖ ≤ |t| := by
    refine (norm_smul_le t (ContinuousLinearMap.id ℝ E)).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_id_le)
  gcongr

/-- **Difference of two non-stationary sources** -/
theorem conv_diff_bound (hd : finrank ℝ E = 3) {r1 r2 c : ℝ} (hr1 : 1 < r1) (hc : 0 < c) (M : ℕ)
    {Ce : ℝ} (hCe : 0 ≤ Ce) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ), 0 < k → ∀ (Γ1 Γ2 : E → ℝ) (e1 e2 : E → E) (b1 b2 : E → ℂ)
      (Cb DΓ Db : ℝ), 0 ≤ Cb → 0 ≤ DΓ → 0 ≤ Db →
      ContDiffOn ℝ 1 Γ1 (annulus r1 r2) → ContDiffOn ℝ 1 Γ2 (annulus r1 r2) →
      (∀ z ∈ annulus r1 r2, HasFDerivAt Γ1 (innerSL ℝ (e1 z)) z) →
      (∀ z ∈ annulus r1 r2, HasFDerivAt Γ2 (innerSL ℝ (e2 z)) z) →
      BdOn (annulus r1 r2) M Ce e1 → BdOn (annulus r1 r2) M Ce e2 →
      (∀ z ∈ annulus r1 r2, ‖e1 z‖ ≤ 1) → (∀ z ∈ annulus r1 r2, ‖e2 z‖ ≤ 1) →
      (∀ x ∈ closedBall (0 : E) 1, ∀ z ∈ annulus r1 r2, ⟪e1 z, x - z⟫_ℝ ≤ (1 - c) * ‖x - z‖) →
      (∀ x ∈ closedBall (0 : E) 1, ∀ z ∈ annulus r1 r2, ⟪e2 z, x - z⟫_ℝ ≤ (1 - c) * ‖x - z‖) →
      BdOn (annulus r1 r2) M DΓ (fun z => Γ1 z - Γ2 z) →
      ContDiff ℝ M b1 → ContDiff ℝ M b2 → HasCompactSupport b1 → HasCompactSupport b2 →
      tsupport b1 ⊆ annulus r1 r2 → tsupport b2 ⊆ annulus r1 r2 →
      BdOn (annulus r1 r2) M Cb b2 → BdOn (annulus r1 r2) M Db (fun z => b1 z - b2 z) →
      ∀ x ∈ closedBall (0 : E) 1,
        ‖conv k (fun z => cexp (I * k * Γ1 z) * b1 z) x -
          conv k (fun z => cexp (I * k * Γ2 z) * b2 z) x‖ ≤
          C * (k * DΓ * (Cb + Db) + Db) * k⁻¹ ^ M := by
  obtain ⟨C0, hC0, hW⟩ := w20_bound_le (E := E) (r2 := r2) hr1 hc M hCe
  refine ⟨C0 * 2 ^ M, by positivity, ?_⟩
  intro k hk Γ1 Γ2 e1 e2 b1 b2 Cb DΓ Db hCb hDΓ hDb hΓ1 hΓ2 he1 he2 hE1 hE2 hn1 hn2 hns1 hns2
    hDiff hb1 hb2 hbs1 hbs2 hbS1 hbS2 hB2 hBd x hx
  set A : Set E := annulus r1 r2 with hAd
  have hS : IsOpen A := isOpen_annulus _ _
  have hu : UniqueDiffOn ℝ A := hS.uniqueDiffOn
  set K : Set E := tsupport b1 ∪ tsupport b2 with hKd
  have hK : IsCompact K := hbs1.isCompact.union hbs2.isCompact
  have hKA : K ⊆ A := union_subset hbS1 hbS2
  -- the interpolating family
  set Γs : ℝ → E → ℝ := fun s z => Γ2 z + s * (Γ1 z - Γ2 z) with hΓsd
  set es : ℝ → E → E := fun s z => e2 z + s • (e1 z - e2 z) with hesd
  set bs : ℝ → E → ℂ := fun s z => b2 z + (s : ℂ) * (b1 z - b2 z) with hbsd
  set as : ℝ → E → ℂ := fun s z => (I * k * ((Γ1 z - Γ2 z : ℝ) : ℂ)) * bs s z + (b1 z - b2 z)
    with hasd
  set g : ℝ → E → ℂ := fun s z => cexp (I * k * Γs s z) * as s z with hgd
  -- support of `a_s`
  have has0 : ∀ s y, y ∉ K → as s y = 0 := by
    intro s y hy
    simp only [hKd, mem_union, not_or] at hy
    have h1 : b1 y = 0 := image_eq_zero_of_notMem_tsupport hy.1
    have h2 : b2 y = 0 := image_eq_zero_of_notMem_tsupport hy.2
    simp [hasd, hbsd, h1, h2]
  have hasS : ∀ s, tsupport (as s) ⊆ K := fun s =>
    closure_minimal (fun y hy => by by_contra h; exact hy (has0 s y h)) hK.isClosed
  -- regularity of `a_s`
  have hDiffC : BdOn A M DΓ (fun z => ((Γ1 z - Γ2 z : ℝ) : ℂ)) := BdOn_ofReal hDiff hDΓ hu
  have hIk : BdOn A M (k * DΓ) (fun z => (I * k) * ((Γ1 z - Γ2 z : ℝ) : ℂ)) := by
    have h := hDiffC.const_cmul (I * k) hu hDΓ
    refine h.mono (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  have hbsB : ∀ s ∈ Icc (0:ℝ) 1, BdOn A M (Cb + Db) (bs s) := by
    intro s hs
    have h := hB2.add (hBd.const_cmul (s : ℂ) hu hDb) hu
    refine h.mono ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    nlinarith [hs.2]
  have hasB : ∀ s ∈ Icc (0:ℝ) 1, BdOn A M (2 ^ M * (k * DΓ * (Cb + Db)) + Db) (as s) := by
    intro s hs
    have h := (hIk.cmul (hbsB s hs) (by positivity) (by positivity) hu).add hBd hu
    refine h.congr hu fun z _ => ?_
    simp only [hasd]
  have hasC : ∀ s ∈ Icc (0:ℝ) 1, ContDiff ℝ M (as s) := fun s hs =>
    contDiff_of_contDiffOn_tsupport hS (hasB s hs).1 ((hasS s).trans hKA)
  have hasCS : ∀ s, HasCompactSupport (as s) := fun s =>
    hK.of_isClosed_subset (isClosed_tsupport _) (hasS s)
  -- the bound for each `s`
  have hbound : ∀ s ∈ Icc (0:ℝ) 1, ‖conv k (g s) x‖ ≤
      C0 * (2 ^ M * (k * DΓ * (Cb + Db)) + Db) * k⁻¹ ^ M := by
    intro s hs
    have hΓs : ContDiffOn ℝ 1 (Γs s) A := hΓ2.add (contDiffOn_const.mul (hΓ1.sub hΓ2))
    have hΓse : ∀ z ∈ A, HasFDerivAt (Γs s) (innerSL ℝ (es s z)) z := by
      intro z hz
      have h := (he2 z hz).add (((he1 z hz).sub (he2 z hz)).const_mul s)
      refine h.congr_fderiv ?_
      ext v
      simp [hesd, inner_add_left, inner_smul_left, inner_sub_left]
    have hesB : BdOn A M Ce (es s) := by
      have h := (BdOn_smul_real hE2 hCe hu (1 - s)).add (BdOn_smul_real hE1 hCe hu s) hu
      refine (h.congr hu fun z _ => ?_).mono ?_
      · simp only [hesd, sub_smul, one_smul, smul_sub]; abel
      · rw [abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]; nlinarith
    have hesn : ∀ z ∈ A, ‖es s z‖ ≤ 1 := by
      intro z hz
      have : es s z = (1 - s) • e2 z + s • e1 z := by
        simp only [hesd, sub_smul, one_smul, smul_sub]; abel
      rw [this]
      calc ‖(1 - s) • e2 z + s • e1 z‖ ≤ ‖(1 - s) • e2 z‖ + ‖s • e1 z‖ := norm_add_le _ _
        _ = (1 - s) * ‖e2 z‖ + s * ‖e1 z‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
        _ ≤ (1 - s) * 1 + s * 1 := by
          gcongr
          · linarith [hs.2]
          · exact hn2 z hz
          · exact hs.1
          · exact hn1 z hz
        _ = 1 := by ring
    have hesns : ∀ x ∈ closedBall (0 : E) 1, ∀ z ∈ A, ⟪es s z, x - z⟫_ℝ ≤ (1 - c) * ‖x - z‖ := by
      intro x hx z hz
      have h1 := hns1 x hx z hz
      have h2 := hns2 x hx z hz
      have : ⟪es s z, x - z⟫_ℝ = (1 - s) * ⟪e2 z, x - z⟫_ℝ + s * ⟪e1 z, x - z⟫_ℝ := by
        simp only [hesd, inner_add_left, inner_smul_left, inner_sub_left]
        simp; ring
      rw [this]
      nlinarith [hs.1, hs.2]
    exact hW k hk (Γs s) (es s) (as s) _ (by positivity) hΓs hΓse hesB hesn hesns (hasC s hs)
      (hasCS s) ((hasS s).trans hKA) (hasB s hs) x hx
  -- the difference as an average
  have hxA : ∀ z ∈ A, z - x ≠ 0 := by
    intro z hz h0
    have : z = x := sub_eq_zero.1 h0
    have h1 := hz.1
    rw [this] at h1
    linarith [mem_closedBall_zero_iff.1 hx]
  have hc1 : Continuous fun z => cexp (I * k * Γ1 z) * b1 z :=
    cont_phase_amp hS hΓ1.continuousOn hb1.continuous hbS1
  have hc0 : Continuous fun z => cexp (I * k * Γ2 z) * b2 z :=
    cont_phase_amp hS hΓ2.continuousOn hb2.continuous hbS2
  have hgcont : ∀ s ∈ Icc (0:ℝ) 1, Continuous (g s) := fun s hs =>
    cont_phase_amp hS (hΓ2.continuousOn.add (continuousOn_const.mul
      (hΓ1.continuousOn.sub hΓ2.continuousOn))) (hasC s hs).continuous ((hasS s).trans hKA)
  have heq := conv_sub_eq_integral hd k hc1 hc0
    (hbs1.mul_left (f := fun z => cexp (I * k * Γ1 z)))
    (hbs2.mul_left (f := fun z => cexp (I * k * Γ2 z))) (g := g) hK x
    (by
      refine ContinuousOn.mul ?_ ?_
      · intro p hp
        exact ((PDE.differentiableAt_Phi k (hxA p.1 (hKA hp.1))).continuousAt.comp
          (f := fun q : E × ℝ => q.1 - x)
          ((continuous_fst.sub continuous_const).continuousAt)).continuousWithinAt
      · intro p hp
        have hpA : p.1 ∈ A := hKA hp.1
        have hcΓ1 : ContinuousAt Γ1 p.1 := hΓ1.continuousOn.continuousAt (hS.mem_nhds hpA)
        have hcΓ2 : ContinuousAt Γ2 p.1 := hΓ2.continuousOn.continuousAt (hS.mem_nhds hpA)
        have h1 : ContinuousAt (fun q : E × ℝ => Γ1 q.1) p := hcΓ1.comp continuous_fst.continuousAt
        have h2 : ContinuousAt (fun q : E × ℝ => Γ2 q.1) p := hcΓ2.comp continuous_fst.continuousAt
        have hb1c : ContinuousAt (fun q : E × ℝ => b1 q.1) p := (hb1.continuous.comp continuous_fst).continuousAt
        have hb2c : ContinuousAt (fun q : E × ℝ => b2 q.1) p := (hb2.continuous.comp continuous_fst).continuousAt
        have hs : ContinuousAt (fun q : E × ℝ => q.2) p := continuous_snd.continuousAt
        have hsC : ContinuousAt (fun q : E × ℝ => ((q.2 : ℝ) : ℂ)) p :=
          Complex.continuous_ofReal.continuousAt.comp hs
        have hdC : ContinuousAt (fun q : E × ℝ => ((Γ1 q.1 - Γ2 q.1 : ℝ) : ℂ)) p :=
          Complex.continuous_ofReal.continuousAt.comp (h1.sub h2)
        have hΓC : ContinuousAt (fun q : E × ℝ => ((Γ2 q.1 + q.2 * (Γ1 q.1 - Γ2 q.1) : ℝ) : ℂ)) p :=
          Complex.continuous_ofReal.continuousAt.comp (h2.add (hs.mul (h1.sub h2)))
        refine ContinuousAt.continuousWithinAt ?_
        simp only [hgd, hasd, hbsd, hΓsd]
        exact (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hΓC)).mul
          (((continuousAt_const.mul hdC).mul (hb2c.add (hsC.mul (hb1c.sub hb2c)))).add
            (hb1c.sub hb2c)))
    (fun s y hy => by simp [hgd, has0 s y hy])
    (fun s hs => integrable_conv_integrand' hd k (hgcont s hs) (hasCS s |>.mul_left) x)
    (fun y => by
      have hder : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (fun s : ℝ => cexp (I * k * Γs s y) * bs s y)
          (g s y) s := by
        intro s _
        have h1 : HasDerivAt (fun s : ℝ => (I * k * ((Γs s y : ℝ) : ℂ)))
            (I * k * ((Γ1 y - Γ2 y : ℝ) : ℂ)) s := by
          have : HasDerivAt (fun s : ℝ => ((Γs s y : ℝ) : ℂ)) ((Γ1 y - Γ2 y : ℝ) : ℂ) s := by
            have h0 : HasDerivAt (fun s : ℝ => Γs s y) (Γ1 y - Γ2 y) s := by
              simpa [hΓsd] using ((hasDerivAt_id s).mul_const (Γ1 y - Γ2 y)).const_add (Γ2 y)
            exact h0.ofReal_comp
          exact this.const_mul _
        have h2 : HasDerivAt (fun s : ℝ => bs s y) (b1 y - b2 y) s := by
          have h0 := ((hasDerivAt_id s).ofReal_comp.mul_const (b1 y - b2 y)).const_add (b2 y)
          simpa [hbsd] using h0
        have := (h1.cexp).mul h2
        convert this using 1
        simp only [hgd, hasd]; ring
      have hcont : Continuous fun s => g s y := by
        have hΓC : Continuous fun s : ℝ => ((Γ2 y + s * (Γ1 y - Γ2 y) : ℝ) : ℂ) :=
          Complex.continuous_ofReal.comp (by fun_prop)
        have hsC : Continuous fun s : ℝ => ((s : ℝ) : ℂ) := Complex.continuous_ofReal
        simp only [hgd, hasd, hbsd, hΓsd]; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 1)]
      simp [hΓsd, hbsd])
  rw [heq]
  calc ‖∫ s in (0:ℝ)..1, conv k (g s) x‖
      ≤ C0 * (2 ^ M * (k * DΓ * (Cb + Db)) + Db) * k⁻¹ ^ M * |1 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs =>
          hbound s ⟨le_of_lt (by simpa using hs.1), by simpa using hs.2⟩
    _ ≤ C0 * 2 ^ M * (k * DΓ * (Cb + Db) + Db) * k⁻¹ ^ M := by
        rw [sub_zero, abs_one, mul_one]
        have h1 : 2 ^ M * (k * DΓ * (Cb + Db)) + Db ≤ 2 ^ M * (k * DΓ * (Cb + Db) + Db) := by
          have : (1:ℝ) ≤ 2 ^ M := one_le_pow₀ (by norm_num)
          nlinarith [mul_nonneg (mul_nonneg hk.le hDΓ) (add_nonneg hCb hDb)]
        have : 0 ≤ C0 * k⁻¹ ^ M := by positivity
        nlinarith

end InverseProblemsLean.PDE
