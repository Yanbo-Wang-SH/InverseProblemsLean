import InverseProblemsLean.PDE.NonStat

/-!
# Non-stationary sources: the field radiated by the cut-off does not return

For `x ∈ B̄₁` and a source `e^{ikΓ} b` supported in the shell `{r₁ < |z| < r₂}` (`r₁ > 1`), where
`∇Γ = e`, `|e| = 1` and `e(z)·(x−z) ≤ (1−c)|x−z|`, the potential
`Φ_k * (e^{ikΓ} b)` at `x` is `O(k^{−M})`, uniformly in `x` and in the data
(`w20_bound`).  The phase is `ψ(z) = |z−x| + Γ(z)`, the field `V = ∇ψ/|∇ψ|²`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Complex
open InverseProblemsLean.LinAlg
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- translation -/
lemma _root_.InverseProblemsLean.LinAlg.BdOn.comp_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s t : Set E} (hs : IsOpen s) (ht : IsOpen t) {K : ℕ} {C : ℝ} {g : E → F} (hg : BdOn t K C g)
    (a : E) (hst : MapsTo (fun z => z - a) s t) : BdOn s K C (fun z => g (z - a)) := by
  refine ⟨hg.1.comp (contDiffOn_id.sub contDiffOn_const) hst, fun i hi z hz => ?_⟩
  rw [iteratedFDerivWithin_of_isOpen i hs hz, iteratedFDeriv_comp_sub,
    ← iteratedFDerivWithin_of_isOpen i ht (hst hz)]
  exact hg.2 i hi _ (hst hz)

/-- the open annulus -/
def annulus (a b : ℝ) : Set E := {w | a < ‖w‖ ∧ ‖w‖ < b}

lemma isOpen_annulus (a b : ℝ) : IsOpen (annulus a b : Set E) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma closure_annulus_subset (a b : ℝ) :
    closure (annulus a b : Set E) ⊆ {w | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} :=
  closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))

lemma isCompact_closure_annulus (a b : ℝ) : IsCompact (closure (annulus a b : Set E)) :=
  (isCompact_closedBall (0 : E) b).of_isClosed_subset isClosed_closure
    ((closure_annulus_subset a b).trans fun w hw => by
      rw [mem_closedBall_zero_iff]; exact hw.2)

/-- data-independent bounds for the kernels `w/|w|` and `(4π|w|)⁻¹` on an annulus -/
lemma kern_bounds {δ R : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∃ Cu Cq : ℝ, 0 ≤ Cu ∧ 0 ≤ Cq ∧ BdOn (annulus δ R : Set E) M Cu (fun w : E => ‖w‖⁻¹ • w) ∧
      BdOn (annulus δ R : Set E) M Cq (fun w : E => (((4 * Real.pi * ‖w‖)⁻¹ : ℝ) : ℂ)) := by
  have hU : IsOpen {w : E | δ / 2 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hsub : closure (annulus δ R : Set E) ⊆ {w : E | δ / 2 < ‖w‖} := fun w hw => by
    have := (closure_annulus_subset δ R hw).1
    show δ / 2 < ‖w‖; linarith
  have hne : ∀ w ∈ {w : E | δ / 2 < ‖w‖}, w ≠ 0 := fun w hw h => by
    rw [h, mem_ofPred_eq, norm_zero] at hw; linarith
  have hu : ContDiffOn ℝ ∞ (fun w : E => ‖w‖⁻¹ • w) {w : E | δ / 2 < ‖w‖} := fun w hw =>
    (((contDiffAt_norm ℝ (hne w hw)).inv (norm_ne_zero_iff.2 (hne w hw))).smul
      contDiffAt_id).contDiffWithinAt
  have hq : ContDiffOn ℝ ∞ (fun w : E => (((4 * Real.pi * ‖w‖)⁻¹ : ℝ) : ℂ)) {w : E | δ / 2 < ‖w‖} :=
    fun w hw => (Complex.ofRealCLM.contDiff.contDiffAt.comp w
      ((contDiffAt_const.mul (contDiffAt_norm ℝ (hne w hw))).inv
        (mul_ne_zero (by positivity : (4 * Real.pi : ℝ) ≠ 0) (norm_ne_zero_iff.2 (hne w hw))))).contDiffWithinAt
  obtain ⟨Cu, hCu⟩ := BdOn.of_compact hU (isOpen_annulus δ R) (isCompact_closure_annulus δ R) hsub hu M
  obtain ⟨Cq, hCq⟩ := BdOn.of_compact hU (isOpen_annulus δ R) (isCompact_closure_annulus δ R) hsub hq M
  exact ⟨max Cu 0, max Cq 0, le_max_right _ _, le_max_right _ _, hCu.mono (le_max_left _ _),
    hCq.mono (le_max_left _ _)⟩

/-- data-independent bounds for `v ↦ v/|v|²` on `{c < |v|² , |v| < 3}` -/
lemma gfun_bounds {c : ℝ} (hc : 0 < c) (M : ℕ) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ BdOn {v : E | c < ‖v‖ ^ 2 ∧ ‖v‖ < 3} M Cg (fun v : E => (‖v‖ ^ 2)⁻¹ • v) := by
  have hT : IsOpen {v : E | c < ‖v‖ ^ 2 ∧ ‖v‖ < 3} :=
    (isOpen_lt continuous_const (continuous_norm.pow 2)).inter (isOpen_lt continuous_norm continuous_const)
  have hU : IsOpen {v : E | c / 2 < ‖v‖ ^ 2} := isOpen_lt continuous_const (continuous_norm.pow 2)
  have hcl : closure {v : E | c < ‖v‖ ^ 2 ∧ ‖v‖ < 3} ⊆ {v : E | c ≤ ‖v‖ ^ 2 ∧ ‖v‖ ≤ 3} :=
    closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
      ((isClosed_le continuous_const (continuous_norm.pow 2)).inter
        (isClosed_le continuous_norm continuous_const))
  have hcpt : IsCompact (closure {v : E | c < ‖v‖ ^ 2 ∧ ‖v‖ < 3}) :=
    (isCompact_closedBall (0 : E) 3).of_isClosed_subset isClosed_closure
      (hcl.trans fun w hw => by rw [mem_closedBall_zero_iff]; exact hw.2)
  have hsub : closure {v : E | c < ‖v‖ ^ 2 ∧ ‖v‖ < 3} ⊆ {v : E | c / 2 < ‖v‖ ^ 2} := fun w hw => by
    have := (hcl hw).1
    show c / 2 < ‖w‖ ^ 2; linarith
  have hg : ContDiffOn ℝ ∞ (fun v : E => (‖v‖ ^ 2)⁻¹ • v) {v : E | c / 2 < ‖v‖ ^ 2} := fun w hw => by
    have : ‖w‖ ^ 2 ≠ 0 := by
      have : c / 2 < ‖w‖ ^ 2 := hw
      exact (by linarith : (0:ℝ) < ‖w‖ ^ 2).ne'
    exact (((contDiff_norm_sq ℝ).contDiffAt.inv this).smul contDiffAt_id).contDiffWithinAt
  obtain ⟨Cg, hCg⟩ := BdOn.of_compact hU hT hcpt hsub hg M
  exact ⟨max Cg 0, le_max_right _ _, hCg.mono (le_max_left _ _)⟩

lemma Phi_eq_exp (k : ℝ) (w : E) :
    Phi k w = cexp (I * k * ‖w‖) * (((4 * Real.pi * ‖w‖)⁻¹ : ℝ) : ℂ) := by
  rw [Phi_eq_psiC, psiC, show I * (k : ℂ) * (‖w‖ : ℂ) = ((k * ‖w‖ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

lemma norm_unit (w : E) (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Non-stationary source, value** (with the derivative bound obtained by applying it to `∂_v` of the
source): the potential of a non-stationary source is `O(k^{−M})` on `B̄₁`, uniformly -/
theorem w20_bound {r1 r2 c : ℝ} (hr1 : 1 < r1) (hc : 0 < c) (M : ℕ) {Ce : ℝ} (hCe : 0 ≤ Ce) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ), 0 < k → ∀ (Γ : E → ℝ) (e : E → E) (b : E → ℂ) (Cb : ℝ), 0 ≤ Cb →
      ContDiffOn ℝ 1 Γ (annulus r1 r2) → (∀ z ∈ annulus r1 r2, HasFDerivAt Γ (innerSL ℝ (e z)) z) →
      BdOn (annulus r1 r2) M Ce e → (∀ z ∈ annulus r1 r2, ‖e z‖ = 1) →
      (∀ x ∈ closedBall (0 : E) 1, ∀ z ∈ annulus r1 r2, ⟪e z, x - z⟫_ℝ ≤ (1 - c) * ‖x - z‖) →
      ContDiff ℝ M b → HasCompactSupport b → tsupport b ⊆ annulus r1 r2 →
      BdOn (annulus r1 r2) M Cb b →
      ∀ x ∈ closedBall (0 : E) 1, ‖conv k (fun z => cexp (I * k * Γ z) * b z) x‖ ≤ C * Cb * k⁻¹ ^ M := by
  obtain ⟨Cu, Cq, hCu0, hCq0, hU, hQ⟩ := kern_bounds (E := E) (δ := r1 - 1) (R := r2 + 1)
    (by linarith) M
  obtain ⟨Cg, hCg0, hG⟩ := gfun_bounds (E := E) hc M
  set CV := (M.factorial : ℝ) * Cg * max 1 (Ce + Cu) ^ M with hCVdef
  have hCV0 : 0 ≤ CV := by positivity
  refine ⟨(2 * finrank ℝ E * 2 ^ M * CV) ^ M * (2 ^ M * Cq) * (volume : Measure E).real (ball 0 r2),
    by positivity, ?_⟩
  intro k hk Γ e b Cb hCb hΓ hΓe hE he1 hnst hb hbs hbS hbB x hx
  have hS : IsOpen (annulus r1 r2 : Set E) := isOpen_annulus _ _
  have hu : UniqueDiffOn ℝ (annulus r1 r2 : Set E) := hS.uniqueDiffOn
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
  have hmap : MapsTo (fun z => z - x) (annulus r1 r2) (annulus (r1 - 1) (r2 + 1) : Set E) := by
    intro z hz
    have h1 := norm_sub_norm_le z x
    have h2 := norm_sub_le z x
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hzx : ∀ z ∈ (annulus r1 r2 : Set E), z - x ≠ 0 := fun z hz h0 => by
    have := (hmap hz).1
    simp only [h0, norm_zero] at this
    linarith
  set f : E → E := fun z => e z + ‖z - x‖⁻¹ • (z - x) with hfdef
  have hF : BdOn (annulus r1 r2) M (Ce + Cu) f :=
    hE.add (hU.comp_sub hS (isOpen_annulus _ _) x hmap) hu
  have hfb : ∀ z ∈ (annulus r1 r2 : Set E), 2 * c ≤ ‖f z‖ ^ 2 ∧ ‖f z‖ ≤ 2 := by
    intro z hz
    have hn := norm_unit (z - x) (hzx z hz)
    have he := he1 z hz
    refine ⟨?_, ?_⟩
    · rw [hfdef, norm_add_sq_real, hn, he, real_inner_smul_right]
      have h1 := hnst x hx z hz
      have hr : 0 < ‖z - x‖ := norm_pos_iff.2 (hzx z hz)
      have h2 : ⟪e z, z - x⟫_ℝ = -⟪e z, x - z⟫_ℝ := by rw [← neg_sub, inner_neg_right]
      rw [norm_sub_rev] at h1
      rw [h2]
      have h3 : ‖z - x‖⁻¹ * ⟪e z, x - z⟫_ℝ ≤ 1 - c := by
        rw [inv_mul_le_iff₀ hr]; linarith
      nlinarith
    · calc ‖f z‖ ≤ ‖e z‖ + ‖‖z - x‖⁻¹ • (z - x)‖ := norm_add_le _ _
        _ = 2 := by rw [hn, he]; norm_num
  have hTo : IsOpen {v : E | c < ‖v‖ ^ 2 ∧ ‖v‖ < 3} :=
    (isOpen_lt continuous_const (continuous_norm.pow 2)).inter (isOpen_lt continuous_norm continuous_const)
  have hfmap : MapsTo f (annulus r1 r2) {v : E | c < ‖v‖ ^ 2 ∧ ‖v‖ < 3} := fun z hz =>
    ⟨by linarith [(hfb z hz).1], by linarith [(hfb z hz).2]⟩
  have hV : BdOn (annulus r1 r2) M CV ((fun v : E => (‖v‖ ^ 2)⁻¹ • v) ∘ f) :=
    hG.comp hCg0 hF.1 (fun i _ hi z hz => hF.2 i hi z hz) hu hTo.uniqueDiffOn hfmap
  set V : E → E := (fun v : E => (‖v‖ ^ 2)⁻¹ • v) ∘ f with hVdef
  set ψ : E → ℝ := fun z => ‖z - x‖ + Γ z with hψdef
  have hnx : ContDiffOn ℝ 1 (fun z => ‖z - x‖) (annulus r1 r2) := fun z hz =>
    ((contDiffAt_norm ℝ (hzx z hz)).comp z (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt
  have hψ : ContDiffOn ℝ 1 ψ (annulus r1 r2) := hnx.add hΓ
  have hψV : ∀ z ∈ (annulus r1 r2 : Set E), fderiv ℝ ψ z (V z) = 1 := by
    intro z hz
    have hN : HasFDerivAt (fun w : E => ‖w‖) (fderiv ℝ (fun w : E => ‖w‖) (z - x)) (z - x) :=
      ((contDiffAt_norm (n := 1) ℝ (hzx z hz)).differentiableAt (by norm_num)).hasFDerivAt
    have h1 := hN.comp z ((hasFDerivAt_id z).sub_const x)
    have h2 : HasFDerivAt ψ ((fderiv ℝ (fun w : E => ‖w‖) (z - x)).comp
        (ContinuousLinearMap.id ℝ E) + innerSL ℝ (e z)) z := h1.add (hΓe z hz)
    rw [h2.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply]
    rw [fderiv_norm_apply (hzx z hz)]
    have hf0 : f z ≠ 0 := fun h0 => by
      have := (hfb z hz).1
      rw [h0, norm_zero] at this
      nlinarith
    have hfn : ‖f z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hf0)
    have e1 : ⟪z - x, V z⟫_ℝ / ‖z - x‖ = ⟪‖z - x‖⁻¹ • (z - x), V z⟫_ℝ := by
      rw [real_inner_smul_left, div_eq_inv_mul]
    rw [e1, ← inner_add_left, add_comm]
    show ⟪f z, (‖f z‖ ^ 2)⁻¹ • f z⟫_ℝ = 1
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_cancel₀ hfn]
  set β : E → ℂ := fun z => (((4 * Real.pi * ‖z - x‖)⁻¹ : ℝ) : ℂ) * b z with hβdef
  have hβB : BdOn (annulus r1 r2) M (2 ^ M * (Cq * Cb)) β :=
    (hQ.comp_sub hS (isOpen_annulus _ _) x hmap).cmul hbB hCq0 hCb hu
  have hβK : tsupport β ⊆ tsupport b := tsupport_mul_subset_right
  have hβ : ContDiff ℝ M β := contDiff_of_contDiffOn_tsupport hS hβB.1 (hβK.trans hbS)
  have key := nonstat_bound (annulus r1 r2) hS hbs hbS hψ hψV hk M (by positivity) hCV0 hV hβ hβK hβB
  have heq : conv k (fun z => cexp (I * k * Γ z) * b z) x = ∫ z, cexp (I * k * ψ z) * β z := by
    unfold conv
    congr 1; funext y
    rw [Phi_eq_exp]
    simp only [hψdef, hβdef]
    push_cast
    rw [mul_add, Complex.exp_add]
    ring
  rw [heq]
  refine key.trans ?_
  have hvol : (volume : Measure E).real (tsupport b) ≤ (volume : Measure E).real (ball 0 r2) :=
    measureReal_mono (hbS.trans fun z hz => mem_ball_zero_iff.2 hz.2) measure_ball_lt_top.ne
  calc k⁻¹ ^ M * ((2 * finrank ℝ E * 2 ^ M * CV) ^ M * (2 ^ M * (Cq * Cb)) *
        (volume : Measure E).real (tsupport b))
      ≤ k⁻¹ ^ M * ((2 * finrank ℝ E * 2 ^ M * CV) ^ M * (2 ^ M * (Cq * Cb)) *
        (volume : Measure E).real (ball 0 r2)) := by gcongr
    _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
lemma _root_.InverseProblemsLean.LinAlg.BdOn.const_cmul {s : Set E} {K : ℕ} {C : ℝ} {b : E → ℂ}
    (hb : BdOn s K C b) (z0 : ℂ) (hs : UniqueDiffOn ℝ s) (hC : 0 ≤ C) :
    BdOn s K (‖z0‖ * C) (fun y => z0 * b y) := by
  have h := hb.clm_comp ((ContinuousLinearMap.mul ℝ ℂ) z0) hs
  refine h.mono (mul_le_mul_of_nonneg_right ?_ hC)
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a => by simp [norm_mul]

/-- the derivative of the source `e^{ikΓ} b` -/
lemma hasFDerivAt_phase_src {k : ℝ} {Γ : E → ℝ} {e : E → E} {b : E → ℂ} {y : E}
    (hΓ : HasFDerivAt Γ (innerSL ℝ (e y)) y) (hb : DifferentiableAt ℝ b y) (v : E) :
    fderiv ℝ (fun z => cexp (I * k * Γ z) * b z) y v =
      cexp (I * k * Γ y) * (((⟪v, e y⟫_ℝ : ℝ) : ℂ) * ((I * k) * b y) + fderiv ℝ b y v) := by
  have h1 : HasFDerivAt (fun z => ((Γ z : ℝ) : ℂ)) (Complex.ofRealCLM.comp (innerSL ℝ (e y))) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y hΓ
  have h2 := ((h1.const_mul (I * k)).cexp).mul hb.hasFDerivAt
  rw [show (fun z => cexp (I * k * Γ z) * b z) = (fun x => cexp (I * ↑k * ↑(Γ x))) * b from rfl,
    h2.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm]
  ring

/-- **Non-stationary source, gradient**: `|∇(Φ_k * e^{ikΓ}b)| = O(k^{1−M})` on `B̄₁` -/
theorem w20_grad_bound (hd : finrank ℝ E = 3) {r1 r2 c : ℝ} (hr1 : 1 < r1) (hc : 0 < c) (M : ℕ)
    {Ce : ℝ} (hCe : 0 ≤ Ce) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ), 1 ≤ k → ∀ (Γ : E → ℝ) (e : E → E) (b : E → ℂ) (Cb : ℝ), 0 ≤ Cb →
      ContDiffOn ℝ 1 Γ (annulus r1 r2) → (∀ z ∈ annulus r1 r2, HasFDerivAt Γ (innerSL ℝ (e z)) z) →
      BdOn (annulus r1 r2) M Ce e → (∀ z ∈ annulus r1 r2, ‖e z‖ = 1) →
      (∀ x ∈ closedBall (0 : E) 1, ∀ z ∈ annulus r1 r2, ⟪e z, x - z⟫_ℝ ≤ (1 - c) * ‖x - z‖) →
      ContDiff ℝ (M + 1 : ℕ) b → HasCompactSupport b → tsupport b ⊆ annulus r1 r2 →
      BdOn (annulus r1 r2) (M + 1) Cb b →
      ∀ x ∈ closedBall (0 : E) 1, ∀ v : E,
        ‖fderiv ℝ (conv k (fun z => cexp (I * k * Γ z) * b z)) x v‖ ≤ C * Cb * k * k⁻¹ ^ M * ‖v‖ := by
  obtain ⟨C0, hC0, hW⟩ := w20_bound (E := E) (r2 := r2) hr1 hc M hCe
  refine ⟨C0 * (2 ^ M * Ce + 1), by positivity, ?_⟩
  intro k hk Γ e b Cb hCb hΓ hΓe hE he1 hnst hb hbs hbS hbB x hx v
  have hk0 : 0 < k := by linarith
  have hS : IsOpen (annulus r1 r2 : Set E) := isOpen_annulus _ _
  have hu : UniqueDiffOn ℝ (annulus r1 r2 : Set E) := hS.uniqueDiffOn
  have hz0 : ∀ y, y ∉ annulus r1 r2 → b =ᶠ[𝓝 y] fun _ => 0 := fun y hy =>
    notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hbS h)
  set F : E → ℂ := fun z => cexp (I * k * Γ z) * b z with hFdef
  have hFsupp : tsupport F ⊆ tsupport b := tsupport_mul_subset_right
  have hΓc : ContDiffOn ℝ 1 (fun z => cexp (I * k * Γ z)) (annulus r1 r2) :=
    (Complex.contDiff_exp.comp_contDiffOn ((contDiffOn_const).mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hΓ)))
  have hF1 : ContDiff ℝ 1 F :=
    contDiff_of_contDiffOn_tsupport hS (hΓc.mul (hb.of_le (by exact_mod_cast Nat.le_add_left 1 M)).contDiffOn)
      (hFsupp.trans hbS)
  have hFs : HasCompactSupport F := hbs.of_isClosed_subset (isClosed_tsupport _) hFsupp
  rw [fderiv_conv_apply hd k hF1 hFs x v]
  -- the new amplitude
  set b' : E → ℂ := fun y => ((⟪v, e y⟫_ℝ : ℝ) : ℂ) * ((I * k) * b y) + fderiv ℝ b y v with hb'def
  have hder : (fun y => fderiv ℝ F y v) = fun y => cexp (I * k * Γ y) * b' y := by
    funext y
    by_cases hy : y ∈ annulus r1 r2
    · exact hasFDerivAt_phase_src (hΓe y hy)
        ((hb.differentiable (by norm_cast)) y) v
    · have h0 := hz0 y hy
      have hF0 : F =ᶠ[𝓝 y] fun _ => 0 := h0.mono fun z hz => by simp [hFdef, hz]
      simp [hF0.fderiv_eq, hb'def, h0.fderiv_eq, h0.self_of_nhds]
  rw [hder]
  -- bounds for `b'`
  have hev : BdOn (annulus r1 r2) M (‖v‖ * Ce) (fun y => ((⟪v, e y⟫_ℝ : ℝ) : ℂ)) := by
    have h := (hE.clm_comp (innerSL ℝ v) hu).clm_comp Complex.ofRealCLM hu
    refine h.mono ?_
    rw [innerSL_apply_norm ℝ]
    calc ‖Complex.ofRealCLM‖ * (‖v‖ * Ce) ≤ 1 * (‖v‖ * Ce) := by
          gcongr; exact norm_ofRealCLM_le
      _ = _ := one_mul _
  have hIkb : BdOn (annulus r1 r2) M (k * Cb) (fun y => (I * k) * b y) := by
    have h := (hbB.mono_K (Nat.le_succ M)).const_cmul (I * k) hu hCb
    refine h.mono (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0]
  have hT1 := hev.cmul hIkb (by positivity) (by positivity) hu
  have hT2 : BdOn (annulus r1 r2) M (Cb * ‖v‖) (fun y => fderiv ℝ b y v) := hbB.dir hS v
  have hB' : BdOn (annulus r1 r2) M (2 ^ M * (‖v‖ * Ce * (k * Cb)) + Cb * ‖v‖) b' := hT1.add hT2 hu
  have hb'supp : tsupport b' ⊆ tsupport b := by
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport b)
    by_contra hy'
    have h0 : b =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hy'
    apply hy
    simp [hb'def, h0.fderiv_eq, h0.self_of_nhds]
  have hb'c : ContDiff ℝ M b' := contDiff_of_contDiffOn_tsupport hS hB'.1 (hb'supp.trans hbS)
  have hb's : HasCompactSupport b' := hbs.of_isClosed_subset (isClosed_tsupport _) hb'supp
  have hfin := hW k hk0 Γ e b' _ (by positivity) hΓ hΓe hE he1 hnst hb'c hb's (hb'supp.trans hbS) hB' x hx
  refine hfin.trans ?_
  have hkM : 0 ≤ k⁻¹ ^ M := by positivity
  have hv := norm_nonneg v
  have hkv : Cb * ‖v‖ ≤ Cb * ‖v‖ * k := le_mul_of_one_le_right (mul_nonneg hCb hv) hk
  calc C0 * (2 ^ M * (‖v‖ * Ce * (k * Cb)) + Cb * ‖v‖) * k⁻¹ ^ M
      ≤ C0 * (2 ^ M * (‖v‖ * Ce * (k * Cb)) + Cb * ‖v‖ * k) * k⁻¹ ^ M := by
        gcongr
    _ = C0 * (2 ^ M * Ce + 1) * Cb * k * k⁻¹ ^ M * ‖v‖ := by ring

end InverseProblemsLean.PDE
