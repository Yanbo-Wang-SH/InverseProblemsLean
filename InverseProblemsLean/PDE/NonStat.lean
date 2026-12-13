import InverseProblemsLean.PDE.HelmOut
import InverseProblemsLean.LinAlg.BdOn

/-!
# Non-stationary phase

For a real phase `ψ` with `∇ψ ≠ 0` on an open set `S` and a compactly supported amplitude `b`
with `tsupport b ⊆ S`: `∫ e^{ikψ} b = −(ik)⁻¹ ∫ e^{ikψ} T b`, `T b = ∇b·V + b div V`,
`V = ∇ψ/|∇ψ|²` (`phase_ibp`); iterating, `|∫ e^{ikψ} b| ≤ k^{−M} ∫ |T^M b|`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Complex

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- a function smooth on an open set containing its support is smooth -/
lemma contDiff_of_contDiffOn_tsupport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : IsOpen S) {n : WithTop ℕ∞} {g : E → F} (hg : ContDiffOn ℝ n g S)
    (hsupp : tsupport g ⊆ S) : ContDiff ℝ n g := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ S
  · exact hg.contDiffAt (hS.mem_nhds hz)
  · have hz' : z ∉ tsupport g := fun h => hz (hsupp h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hz')

lemma divg_smul_field {u : E → ℝ} {V : E → E} {z : E} (hu : DifferentiableAt ℝ u z)
    (hV : DifferentiableAt ℝ V z) :
    divg (fun y => u y • V y) z = u z * divg V z + fderiv ℝ u z (V z) := by
  have h : HasFDerivAt (fun y => u y • V y) (u z • fderiv ℝ V z + (fderiv ℝ u z).smulRight (V z)) z :=
    hu.hasFDerivAt.smul hV.hasFDerivAt
  unfold divg
  rw [h.fderiv]
  simp only [ContinuousLinearMap.coe_add', Pi.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_left, real_inner_smul_left,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have e := congrArg (fderiv ℝ u z) (sum_inner_bas (V z))
  rw [← e]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- `∫ div F = 0` for a compactly supported `C¹` field -/
lemma integral_divg_eq_zero {F : E → E} (hF : ContDiff ℝ 1 F) (hFs : HasCompactSupport F) :
    ∫ z, divg F z = 0 := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ tsupport F ⊆ ball (0 : E) R := by
    obtain ⟨R, hR⟩ := hFs.isCompact.isBounded.subset_ball (0 : E)
    exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  have hdiv := divergence_ballR (volume : Measure E) hF hR0
  have hzero : ∀ θ : sphere (0 : E) 1, ⟪F (R • (θ : E)), θ⟫_ℝ = 0 := by
    intro θ
    have hθ : R • (θ : E) ∉ tsupport F := fun h => by
      have := hR h
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hR0,
        norm_eq_of_mem_sphere θ, mul_one] at this
      exact lt_irrefl _ this
    simp [image_eq_zero_of_notMem_tsupport hθ]
  simp only [hzero, integral_zero, mul_zero] at hdiv
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : E) R)]
  · exact hdiv
  · intro z hz
    have hz' : z ∉ tsupport F := fun h => hz (hR h)
    have h0 : F =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hz'
    simp [divg, h0.fderiv_eq]


/-- integration by parts against a vector field defined on an open set containing the support -/
lemma integral_fderiv_field (S : Set E) (hS : IsOpen S) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hus : HasCompactSupport u) (husS : tsupport u ⊆ S) {V : E → E} (hV : ContDiffOn ℝ 1 V S) :
    ∫ z, (fderiv ℝ u z (V z) + u z * divg V z) = 0 := by
  have hF : ContDiff ℝ 1 fun z => u z • V z := by
    refine contDiff_of_contDiffOn_tsupport hS (hu.contDiffOn.smul hV) ?_
    exact (tsupport_smul_subset_left u V).trans husS
  have hFs : HasCompactSupport fun z => u z • V z := hus.smul_right
  rw [← integral_divg_eq_zero hF hFs]
  congr 1; funext z
  by_cases hz : z ∈ S
  · rw [divg_smul_field (hu.differentiable (by norm_num) z)
      ((hV.contDiffAt (hS.mem_nhds hz)).differentiableAt (by norm_num))]
    ring
  · have hz' : z ∉ tsupport u := fun h => hz (husS h)
    have h0 : u =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hz'
    have hF0 : (fun z => u z • V z) =ᶠ[𝓝 z] fun _ => 0 := h0.mono fun y hy => by simp [hy]
    simp [divg, hF0.fderiv_eq, h0.fderiv_eq, h0.self_of_nhds]


/-- the transposed derivation `T b = ∇b·V + b div V` -/
noncomputable def Top (V : E → E) (b : E → ℂ) (z : E) : ℂ :=
  fderiv ℝ b z (V z) + b z * (divg V z : ℂ)

lemma integrable_fderiv_field_complex (S : Set E) (hS : IsOpen S) {u : E → ℂ} (hu : ContDiff ℝ 1 u)
    (hus : HasCompactSupport u) (husS : tsupport u ⊆ S) {V : E → E} (hV : ContDiffOn ℝ 1 V S) :
    Integrable fun z => fderiv ℝ u z (V z) + u z * (divg V z : ℂ) := by
  set g : E → ℂ := fun z => fderiv ℝ u z (V z) + u z * (divg V z : ℂ) with hg
  have hsupp : Function.support g ⊆ tsupport u := by
    intro z hz
    by_contra hz'
    have h0 : u =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hz'
    apply hz
    simp [g, h0.fderiv_eq, h0.self_of_nhds]
  have hgs : HasCompactSupport g := hus.mono' hsupp
  have hgS : tsupport g ⊆ S := (closure_minimal hsupp (isClosed_tsupport u)).trans husS
  have hdivc : ContinuousOn (divg V) S := by
    have hc := hV.continuousOn_fderiv_of_isOpen hS le_rfl
    unfold divg
    exact continuousOn_finsetSum _ fun i _ =>
      (hc.clm_apply continuousOn_const).inner continuousOn_const
  have hgc : Continuous g := by
    have : ContDiffOn ℝ 0 g S := by
      refine contDiffOn_zero.2 ?_
      exact ((hu.continuous_fderiv (by norm_num)).continuousOn.clm_apply
        hV.continuousOn).add (hu.continuous.continuousOn.mul
          (Complex.continuous_ofReal.comp_continuousOn hdivc))
    exact (contDiff_of_contDiffOn_tsupport hS this hgS).continuous
  exact hgc.integrable_of_hasCompactSupport hgs

lemma integral_fderiv_field_complex (S : Set E) (hS : IsOpen S) {u : E → ℂ} (hu : ContDiff ℝ 1 u)
    (hus : HasCompactSupport u) (husS : tsupport u ⊆ S) {V : E → E} (hV : ContDiffOn ℝ 1 V S) :
    ∫ z, (fderiv ℝ u z (V z) + u z * (divg V z : ℂ)) = 0 := by
  have hre : ContDiff ℝ 1 fun z => (u z).re := reCLM.contDiff.comp hu
  have him : ContDiff ℝ 1 fun z => (u z).im := imCLM.contDiff.comp hu
  have hsre : tsupport (fun z => (u z).re) ⊆ S :=
    (tsupport_comp_subset (g := Complex.re) (by simp) u).trans husS
  have hsim : tsupport (fun z => (u z).im) ⊆ S :=
    (tsupport_comp_subset (g := Complex.im) (by simp) u).trans husS
  have h1 := integral_fderiv_field S hS hre (hus.comp_left (by simp)) hsre hV
  have h2 := integral_fderiv_field S hS him (hus.comp_left (by simp)) hsim hV
  have hdre : ∀ z v, fderiv ℝ (fun z => (u z).re) z v = (fderiv ℝ u z v).re := fun z v => by
    rw [show (fun z => (u z).re) = reCLM ∘ u from rfl,
      fderiv_comp z reCLM.differentiableAt ((hu.differentiable (by norm_num)) z)]
    simp
  have hdim : ∀ z v, fderiv ℝ (fun z => (u z).im) z v = (fderiv ℝ u z v).im := fun z v => by
    rw [show (fun z => (u z).im) = imCLM ∘ u from rfl,
      fderiv_comp z imCLM.differentiableAt ((hu.differentiable (by norm_num)) z)]
    simp
  simp_rw [hdre] at h1
  simp_rw [hdim] at h2
  -- integrability
  set g : E → ℂ := fun z => fderiv ℝ u z (V z) + u z * (divg V z : ℂ) with hg
  have hsupp : Function.support g ⊆ tsupport u := by
    intro z hz
    by_contra hz'
    have h0 : u =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hz'
    apply hz
    simp [g, h0.fderiv_eq, h0.self_of_nhds]
  have hgs : HasCompactSupport g := hus.mono' hsupp
  have hgS : tsupport g ⊆ S := (closure_minimal hsupp (isClosed_tsupport u)).trans husS
  have hdivc : ContinuousOn (divg V) S := by
    have hc := hV.continuousOn_fderiv_of_isOpen hS le_rfl
    unfold divg
    exact continuousOn_finsetSum _ fun i _ =>
      (hc.clm_apply continuousOn_const).inner continuousOn_const
  have hgc : Continuous g := by
    have : ContDiffOn ℝ 0 g S := by
      refine contDiffOn_zero.2 ?_
      exact ((hu.continuous_fderiv (by norm_num)).continuousOn.clm_apply
        hV.continuousOn).add (hu.continuous.continuousOn.mul
          (Complex.continuous_ofReal.comp_continuousOn hdivc))
    exact (contDiff_of_contDiffOn_tsupport hS this hgS).continuous
  have hint : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  apply Complex.ext
  · change RCLike.re (∫ z, g z) = _
    rw [← integral_re hint]
    simp only [g, RCLike.re_to_complex, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
      zero_re]
    exact h1
  · change RCLike.im (∫ z, g z) = _
    rw [← integral_im hint]
    simp only [g, RCLike.im_to_complex, add_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add,
      zero_im]
    exact h2


lemma exp_phase_contDiffOn {S : Set E} {ψ : E → ℝ} (hψ : ContDiffOn ℝ 1 ψ S) (k : ℝ) :
    ContDiffOn ℝ 1 (fun z => cexp (I * k * ψ z)) S :=
  Complex.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn hψ))

/-- **one integration by parts against the phase** -/
theorem phase_ibp (S : Set E) (hS : IsOpen S) {ψ : E → ℝ} (hψ : ContDiffOn ℝ 1 ψ S) {V : E → E}
    (hV : ContDiffOn ℝ 1 V S) (hψV : ∀ z ∈ S, fderiv ℝ ψ z (V z) = 1) {k : ℝ} (hk : k ≠ 0)
    {b : E → ℂ} (hb : ContDiff ℝ 1 b) (hbs : HasCompactSupport b) (hbS : tsupport b ⊆ S) :
    ∫ z, cexp (I * k * ψ z) * b z = -(I * k)⁻¹ * ∫ z, cexp (I * k * ψ z) * Top V b z := by
  set u : E → ℂ := fun z => cexp (I * k * ψ z) * b z with hudef
  have huS : tsupport u ⊆ S := (tsupport_mul_subset_right).trans hbS
  have hu : ContDiff ℝ 1 u :=
    contDiff_of_contDiffOn_tsupport hS ((exp_phase_contDiffOn hψ k).mul hb.contDiffOn) huS
  have hus : HasCompactSupport u := hbs.mul_left
  have h0 := integral_fderiv_field_complex S hS hu hus huS hV
  have hi0 := integrable_fderiv_field_complex S hS hu hus huS hV
  have hpt : ∀ z, fderiv ℝ u z (V z) + u z * (divg V z : ℂ) =
      I * k * u z + cexp (I * k * ψ z) * Top V b z := by
    intro z
    by_cases hz : z ∈ S
    · have hψd : DifferentiableAt ℝ ψ z := (hψ.contDiffAt (hS.mem_nhds hz)).differentiableAt (by norm_num)
      have hed : HasFDerivAt (fun z => cexp (I * k * ψ z))
          (cexp (I * k * ψ z) • ((I * k) • (ofRealCLM.comp (fderiv ℝ ψ z)))) z := by
        have h1 : HasFDerivAt (fun z => (ψ z : ℂ)) (ofRealCLM.comp (fderiv ℝ ψ z)) z :=
          ofRealCLM.hasFDerivAt.comp z hψd.hasFDerivAt
        exact (h1.const_mul (I * k)).cexp
      have hud := hed.mul ((hb.differentiable (by norm_num)) z).hasFDerivAt
      rw [HasFDerivAt.fderiv (f := u) hud]
      simp only [Top, hudef, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul, ofRealCLM_apply, hψV z hz]
      push_cast
      ring
    · have hz' : z ∉ tsupport b := fun h => hz (hbS h)
      have hb0 : b =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hz'
      have hu0 : u =ᶠ[𝓝 z] fun _ => 0 := hb0.mono fun y hy => by simp [hudef, hy]
      simp [Top, hb0.fderiv_eq, hu0.fderiv_eq, hu0.self_of_nhds, hb0.self_of_nhds]
  have hi1 : Integrable u := hu.continuous.integrable_of_hasCompactSupport hus
  have hi2 : Integrable fun z => cexp (I * k * ψ z) * Top V b z := by
    have := hi0.sub (hi1.const_mul (I * k))
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, hpt z]; ring
  simp_rw [hpt] at h0
  rw [integral_add (hi1.const_mul _) hi2, integral_const_mul] at h0
  have hIk : I * (k : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hk)
  field_simp
  linear_combination h0


omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
open LinAlg in
lemma _root_.InverseProblemsLean.LinAlg.BdOn.cmul {s : Set E} {K : ℕ} {C D : ℝ} {f g : E → ℂ} (hf : BdOn s K C f) (hg : BdOn s K D g)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hs : UniqueDiffOn ℝ s) :
    BdOn s K (2 ^ K * (C * D)) (fun x => f x * g x) := by
  have h := hf.bilinear (ContinuousLinearMap.mul ℝ ℂ) hg hC hD hs
  refine h.mono ?_
  calc ‖ContinuousLinearMap.mul ℝ ℂ‖ * (2 ^ K * (C * D)) ≤ 1 * (2 ^ K * (C * D)) := by
        gcongr; exact ContinuousLinearMap.opNorm_mul_le ℝ ℂ
    _ = _ := one_mul _

lemma Top_eq (V : E → E) (b : E → ℂ) {z : E} (hV : DifferentiableAt ℝ V z) :
    Top V b z = ∑ i, fderiv ℝ b z (bas E i) * ((⟪bas E i, V z⟫_ℝ : ℝ) : ℂ) +
      b z * ((∑ i, fderiv ℝ (fun y => ⟪bas E i, V y⟫_ℝ) z (bas E i) : ℝ) : ℂ) := by
  unfold Top divg
  congr 1
  · conv_lhs => rw [← sum_inner_bas (V z)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, real_inner_comm (bas E i) (V z), Complex.real_smul, mul_comm]
  · congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_inner_apply ℝ (differentiableAt_const _) hV]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, inner_zero_left,
      add_zero]
    exact real_inner_comm _ _

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
lemma norm_ofRealCLM_le : ‖Complex.ofRealCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp

open LinAlg in
lemma Top_bdOn {S : Set E} (hS : IsOpen S) {m : ℕ} {Cb CV : ℝ} {b : E → ℂ} {V : E → E}
    (hb : BdOn S (m + 1) Cb b) (hV : BdOn S (m + 1) CV V) (hCb : 0 ≤ Cb) (hCV : 0 ≤ CV) :
    BdOn S m (2 * finrank ℝ E * 2 ^ m * (Cb * CV)) (Top V b) := by
  have hu : UniqueDiffOn ℝ S := hS.uniqueDiffOn
  have hn1 : ∀ i, ‖bas E i‖ = 1 := fun i => (bas E).orthonormal.norm_eq_one i
  have hvi : ∀ i, BdOn S (m + 1) CV (fun y => ⟪bas E i, V y⟫_ℝ) := fun i => by
    have := hV.clm_comp (innerSL ℝ (bas E i)) hu
    refine this.mono (le_of_eq ?_)
    rw [innerSL_apply_norm ℝ, hn1, one_mul]
  have hT1 : ∀ i ∈ (Finset.univ : Finset (Fin (finrank ℝ E))), BdOn S m (2 ^ m * (Cb * CV))
      (fun z => fderiv ℝ b z (bas E i) * ((⟪bas E i, V z⟫_ℝ : ℝ) : ℂ)) := fun i _ => by
    have h1 := (hb.dir hS (bas E i)).mono (le_of_eq (by rw [hn1, mul_one]))
    have h2 := (((hvi i).mono_K (Nat.le_succ m)).clm_comp Complex.ofRealCLM hu).mono
      (mul_le_of_le_one_left hCV norm_ofRealCLM_le)
    exact h1.cmul h2 hCb hCV hu
  have hS1 := BdOn.sum Finset.univ hT1 hu
  have hD : BdOn S m (finrank ℝ E * CV)
      (fun z => ∑ i, fderiv ℝ (fun y => ⟪bas E i, V y⟫_ℝ) z (bas E i)) := by
    have := BdOn.sum Finset.univ (fun i (_ : i ∈ Finset.univ) =>
      ((hvi i).dir hS (bas E i)).mono (le_of_eq (by rw [hn1, mul_one]))) hu
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hD' := (hD.clm_comp Complex.ofRealCLM hu).mono
    (mul_le_of_le_one_left (by positivity) norm_ofRealCLM_le)
  have hT2 := (hb.mono_K (Nat.le_succ m)).cmul hD' hCb (by positivity) hu
  have hsum := hS1.add hT2 hu
  refine (hsum.congr hu fun z hz => ?_).mono (le_of_eq ?_)
  · have hVd : DifferentiableAt ℝ V z :=
      (hV.1.contDiffAt (hS.mem_nhds hz)).differentiableAt (by norm_cast)
    rw [Top_eq V b hVd]
    rfl
  · simp only [Finset.card_univ, Fintype.card_fin]; ring

lemma Top_support_subset (V : E → E) (b : E → ℂ) : Function.support (Top V b) ⊆ tsupport b := by
  intro z hz
  by_contra hz'
  have h0 : b =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hz'
  apply hz
  simp [Top, h0.fderiv_eq, h0.self_of_nhds]

lemma Top_tsupport (V : E → E) (b : E → ℂ) : tsupport (Top V b) ⊆ tsupport b :=
  closure_minimal (Top_support_subset V b) (isClosed_tsupport b)

lemma Top_hasCompactSupport (V : E → E) {b : E → ℂ} (hb : HasCompactSupport b) :
    HasCompactSupport (Top V b) :=
  hb.mono' (Top_support_subset V b)

lemma Top_contDiffOn {S : Set E} (hS : IsOpen S) {m : ℕ} {b : E → ℂ} {V : E → E}
    (hb : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) b S)
    (hV : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) V S) : ContDiffOn ℝ m (Top V b) S := by
  have h1 : ContDiffOn ℝ m (fun z => fderiv ℝ b z) S :=
    hb.fderiv_of_isOpen hS (by push_cast; exact le_rfl)
  have h2 : ContDiffOn ℝ m (fun z => fderiv ℝ V z) S :=
    hV.fderiv_of_isOpen hS (by push_cast; exact le_rfl)
  have hle : (m : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ m
  unfold Top divg
  refine (h1.clm_apply (hV.of_le hle)).add ((hb.of_le hle).mul ?_)
  have h3 : ContDiffOn ℝ m (fun z => ∑ i, ⟪fderiv ℝ V z (bas E i), bas E i⟫_ℝ) S :=
    ContDiffOn.sum fun i _ => (h2.clm_apply contDiffOn_const).inner ℝ contDiffOn_const
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn h3

/-- **iterated integration by parts** -/
theorem phase_iter (S : Set E) (hS : IsOpen S) {ψ : E → ℝ} (hψ : ContDiffOn ℝ 1 ψ S) {V : E → E}
    (hψV : ∀ z ∈ S, fderiv ℝ ψ z (V z) = 1) {k : ℝ} (hk : k ≠ 0) :
    ∀ M : ℕ, ContDiffOn ℝ M V S → ∀ b : E → ℂ, ContDiff ℝ M b → HasCompactSupport b →
      tsupport b ⊆ S →
      ∫ z, cexp (I * k * ψ z) * b z = (-(I * k)⁻¹) ^ M * ∫ z, cexp (I * k * ψ z) * (Top V)^[M] b z := by
  intro M
  induction M with
  | zero => intro _ b _ _ _; simp
  | succ M ih =>
    intro hV b hb hbs hbS
    have hV1 : ContDiffOn ℝ 1 V S := hV.of_le (by exact_mod_cast Nat.le_add_left 1 M)
    have hb1 : ContDiff ℝ 1 b := hb.of_le (by exact_mod_cast Nat.le_add_left 1 M)
    rw [phase_ibp S hS hψ hV1 hψV hk hb1 hbs hbS]
    have hT : ContDiff ℝ M (Top V b) :=
      contDiff_of_contDiffOn_tsupport hS (Top_contDiffOn hS hb.contDiffOn hV)
        ((Top_tsupport V b).trans hbS)
    rw [ih (hV.of_le (by exact_mod_cast Nat.le_succ M)) (Top V b) hT (Top_hasCompactSupport V hbs)
      ((Top_tsupport V b).trans hbS), Function.iterate_succ_apply, pow_succ]
    ring

open LinAlg in
lemma Top_iter_bdOn {S : Set E} (hS : IsOpen S) {M : ℕ} {Cb CV : ℝ} {b : E → ℂ} {V : E → E}
    (hb : BdOn S M Cb b) (hV : BdOn S M CV V) (hCb : 0 ≤ Cb) (hCV : 0 ≤ CV) :
    ∀ j ≤ M, BdOn S (M - j) ((2 * finrank ℝ E * 2 ^ M * CV) ^ j * Cb) ((Top V)^[j] b) := by
  intro j
  induction j with
  | zero => intro _; simpa using hb
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    have hM : M - j = (M - (j + 1)) + 1 := by omega
    rw [hM] at h
    have hV' : BdOn S (M - (j + 1) + 1) CV V := hV.mono_K (by omega)
    have hC : 0 ≤ (2 * finrank ℝ E * 2 ^ M * CV) ^ j * Cb := by positivity
    have := Top_bdOn hS h hV' hC hCV
    rw [Function.iterate_succ_apply']
    refine this.mono ?_
    have h2 : (2 : ℝ) ^ (M - (j + 1)) ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
    have h0 : 0 ≤ (2 * finrank ℝ E * 2 ^ M * CV) ^ j * Cb * CV := by positivity
    calc 2 * (finrank ℝ E : ℝ) * 2 ^ (M - (j + 1)) * ((2 * finrank ℝ E * 2 ^ M * CV) ^ j * Cb * CV)
        ≤ 2 * finrank ℝ E * 2 ^ M * ((2 * finrank ℝ E * 2 ^ M * CV) ^ j * Cb * CV) := by gcongr
      _ = _ := by ring

lemma Top_iter_tsupport (V : E → E) : ∀ (M : ℕ) (b : E → ℂ), tsupport ((Top V)^[M] b) ⊆ tsupport b
  | 0, b => by simp
  | M + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (Top_tsupport V _).trans (Top_iter_tsupport V M b)

lemma norm_cexp_phase (k t : ℝ) : ‖cexp (I * k * t)‖ = 1 := by
  rw [show I * (k : ℂ) * (t : ℂ) = ((k * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

open LinAlg in
/-- **non-stationary phase**: `|∫ e^{ikψ} b| ≤ k^{−M} (2 d 2^M C_V)^M C_b |K|` -/
theorem nonstat_bound (S : Set E) (hS : IsOpen S) {K : Set E} (hK : IsCompact K) (hKS : K ⊆ S)
    {ψ : E → ℝ} (hψ : ContDiffOn ℝ 1 ψ S) {V : E → E} (hψV : ∀ z ∈ S, fderiv ℝ ψ z (V z) = 1)
    {k : ℝ} (hk : 0 < k) (M : ℕ) {Cb CV : ℝ} (hCb : 0 ≤ Cb) (hCV : 0 ≤ CV)
    (hV : BdOn S M CV V) {b : E → ℂ} (hb : ContDiff ℝ M b) (hbK : tsupport b ⊆ K)
    (hbB : BdOn S M Cb b) :
    ‖∫ z, cexp (I * k * ψ z) * b z‖ ≤
      k⁻¹ ^ M * ((2 * finrank ℝ E * 2 ^ M * CV) ^ M * Cb * (volume : Measure E).real K) := by
  have hbs : HasCompactSupport b := hK.of_isClosed_subset (isClosed_tsupport b) hbK
  rw [phase_iter S hS hψ hψV hk.ne' M hV.1 b hb hbs (hbK.trans hKS), norm_mul, norm_pow, norm_neg,
    norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  gcongr
  have hT := Top_iter_bdOn hS hbB hV hCb hCV M le_rfl
  have hsupp : ∀ z ∉ K, cexp (I * k * ψ z) * (Top V)^[M] b z = 0 := by
    intro z hz
    have : z ∉ tsupport ((Top V)^[M] b) := fun h => hz (hbK (Top_iter_tsupport V M b h))
    rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  refine norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun z hz => ?_
  rw [norm_mul, norm_cexp_phase, one_mul]
  have := hT.2 0 (Nat.zero_le _) z (hKS hz)
  rwa [norm_iteratedFDerivWithin_zero] at this

end InverseProblemsLean.PDE
