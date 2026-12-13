import InverseProblemsLean.FIO.WKBL

/-!
# Partial derivatives of functions of `(τ, (x, η))`

`dT F w = DF(w)(1, 0, 0)`, `dX F w v = DF(w)(0, v, 0)`: the slices `s ↦ F(s, x, η)`,
`y ↦ F(τ, y, η)` have these derivatives (`slice_t`, `slice_x`); smoothness is inherited
(`dT_contDiffOn`, `dX_contDiffOn`); `∂_τ²`, `Pdiv` and `Pc` of slices in terms of `dT`, `dX`.
-/

open Set Filter Topology Metric Complex
open scoped ContDiff InnerProductSpace

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `∂_τ F` -/
noncomputable def dT (F : ℝ × (E × E) → G) (w : ℝ × (E × E)) : G := fderiv ℝ F w (1, (0, 0))

/-- `∂ₓF · v` -/
noncomputable def dX (F : ℝ × (E × E) → G) (w : ℝ × (E × E)) (v : E) : G := fderiv ℝ F w (0, (v, 0))

lemma slice_t {F : ℝ × (E × E) → G} {τ : ℝ} {x η : E} (h : DifferentiableAt ℝ F (τ, (x, η))) :
    HasDerivAt (fun s => F (s, (x, η))) (dT F (τ, (x, η))) τ := by
  have hi : HasDerivAt (fun s : ℝ => ((s, (x, η)) : ℝ × (E × E))) ((1 : ℝ), ((0 : E), (0 : E))) τ :=
    (hasDerivAt_id τ).prodMk ((hasDerivAt_const τ x).prodMk (hasDerivAt_const τ η))
  exact h.hasFDerivAt.comp_hasDerivAt τ hi

/-- the embedding `v ↦ (0, (v, 0))` -/
noncomputable def embX : E →L[ℝ] ℝ × (E × E) :=
  (0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod 0)

lemma slice_x {F : ℝ × (E × E) → G} {τ : ℝ} {x η : E} (h : DifferentiableAt ℝ F (τ, (x, η))) :
    HasFDerivAt (fun y => F (τ, (y, η))) ((fderiv ℝ F (τ, (x, η))).comp embX) x := by
  have hi : HasFDerivAt (fun y : E => ((τ, (y, η)) : ℝ × (E × E))) embX x :=
    (hasFDerivAt_const τ x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const η x))
  exact h.hasFDerivAt.comp x hi

lemma slice_x_apply {F : ℝ × (E × E) → G} {τ : ℝ} {x η : E} (h : DifferentiableAt ℝ F (τ, (x, η)))
    (v : E) : fderiv ℝ (fun y => F (τ, (y, η))) x v = dX F (τ, (x, η)) v := by
  rw [(slice_x h).fderiv]; rfl

variable {D : Set (ℝ × (E × E))}

lemma dT_contDiffOn (hD : IsOpen D) {F : ℝ × (E × E) → G} (hF : ContDiffOn ℝ ∞ F D) :
    ContDiffOn ℝ ∞ (dT F) D :=
  (hF.fderiv_of_isOpen hD (by simp)).clm_apply contDiffOn_const

lemma dX_contDiffOn (hD : IsOpen D) {F : ℝ × (E × E) → G} (hF : ContDiffOn ℝ ∞ F D)
    {v : ℝ × (E × E) → E} (hv : ContDiffOn ℝ ∞ v D) :
    ContDiffOn ℝ ∞ (fun w => dX F w (v w)) D :=
  (hF.fderiv_of_isOpen hD (by simp)).clm_apply (contDiffOn_const.prodMk (hv.prodMk contDiffOn_const))

lemma diff_of_mem (hD : IsOpen D) {F : ℝ × (E × E) → G} (hF : ContDiffOn ℝ ∞ F D) {w : ℝ × (E × E)}
    (hw : w ∈ D) : DifferentiableAt ℝ F w :=
  (hF.contDiffAt (hD.mem_nhds hw)).differentiableAt (by simp)

/-- `∂_τ²` of a slice -/
lemma slice_tt (hD : IsOpen D) {F : ℝ × (E × E) → G} (hF : ContDiffOn ℝ ∞ F D) {τ : ℝ} {x η : E}
    (hw : (τ, (x, η)) ∈ D) :
    deriv (fun s => deriv (fun s' => F (s', (x, η))) s) τ = dT (dT F) (τ, (x, η)) := by
  have hev : (fun s => deriv (fun s' => F (s', (x, η))) s) =ᶠ[𝓝 τ] fun s => dT F (s, (x, η)) := by
    have hc : ContinuousAt (fun s : ℝ => ((s, (x, η)) : ℝ × (E × E))) τ := by fun_prop
    filter_upwards [hc.preimage_mem_nhds (hD.mem_nhds hw)] with s hs
    exact (slice_t (diff_of_mem hD hF hs)).deriv
  rw [hev.deriv_eq]
  exact (slice_t (diff_of_mem hD (dT_contDiffOn hD hF) hw)).deriv

/-- the second-order `x`-part of a slice: `∂_v (D F(·)(a eᵢ))` -/
lemma slice_xx (hD : IsOpen D) {F : ℝ × (E × E) → G} (hF : ContDiffOn ℝ ∞ F D) {τ : ℝ} {x η : E}
    (hw : (τ, (x, η)) ∈ D) {a : E → E →L[ℝ] E} {Ω : Set E} (ha : ContDiffOn ℝ ∞ a Ω)
    (hDΩ : ∀ w ∈ D, w.2.1 ∈ Ω) (u v : E) :
    fderiv ℝ (fun y => fderiv ℝ (fun y' => F (τ, (y', η))) y (a y u)) x v =
      dX (fun w => dX F w (a w.2.1 u)) (τ, (x, η)) v := by
  have hev : (fun y => fderiv ℝ (fun y' => F (τ, (y', η))) y (a y u)) =ᶠ[𝓝 x]
      fun y => dX F (τ, (y, η)) (a y u) := by
    have hc : ContinuousAt (fun y : E => ((τ, (y, η)) : ℝ × (E × E))) x := by fun_prop
    filter_upwards [hc.preimage_mem_nhds (hD.mem_nhds hw)] with y hy
    exact slice_x_apply (diff_of_mem hD hF hy) _
  rw [hev.fderiv_eq]
  have hG : ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => dX F w (a w.2.1 u)) D :=
    dX_contDiffOn hD hF ((ha.clm_apply contDiffOn_const).comp (contDiff_fst.comp contDiff_snd).contDiffOn
      (fun w hw => hDΩ w hw))
  exact slice_x_apply (diff_of_mem hD hG hw) v

/-- `L` in terms of `dT`, `dX` -/
noncomputable def LW (a : E → E →L[ℝ] E) (c : E → ℝ) (F : ℝ × (E × E) → ℂ) (w : ℝ × (E × E)) : ℂ :=
  dT (dT F) w - ∑ i, dX (fun w => dX F w (a w.2.1 (PDE.bas E i))) w (PDE.bas E i) + (c w.2.1 : ℂ) * F w

/-- `div(a∇φ)` in terms of `dX` -/
noncomputable def PdivW (a : E → E →L[ℝ] E) (F : ℝ × (E × E) → ℝ) (w : ℝ × (E × E)) : ℝ :=
  ∑ i, dX (fun w => dX F w (a w.2.1 (PDE.bas E i))) w (PDE.bas E i)

variable {a : E → E →L[ℝ] E} {Ω : Set E}

lemma Lop_slice (hD : IsOpen D) {F : ℝ × (E × E) → ℂ} (hF : ContDiffOn ℝ ∞ F D) (ha : ContDiffOn ℝ ∞ a Ω)
    (hDΩ : ∀ w ∈ D, w.2.1 ∈ Ω) (c : E → ℝ) {τ : ℝ} {x η : E} (hw : (τ, (x, η)) ∈ D) :
    Lop a c (fun s y => F (s, (y, η))) τ x = LW a c F (τ, (x, η)) := by
  unfold Lop Pc LW
  rw [slice_tt hD hF hw]
  simp only [slice_xx hD hF hw ha hDΩ]
  ring

lemma Pdiv_slice (hD : IsOpen D) {F : ℝ × (E × E) → ℝ} (hF : ContDiffOn ℝ ∞ F D) (ha : ContDiffOn ℝ ∞ a Ω)
    (hDΩ : ∀ w ∈ D, w.2.1 ∈ Ω) {τ : ℝ} {x η : E} (hw : (τ, (x, η)) ∈ D) :
    Pdiv a (fun y => F (τ, (y, η))) x = PdivW a F (τ, (x, η)) := by
  unfold Pdiv PdivW
  simp only [slice_xx hD hF hw ha hDΩ]

lemma LW_contDiffOn (hD : IsOpen D) {F : ℝ × (E × E) → ℂ} (hF : ContDiffOn ℝ ∞ F D)
    (ha : ContDiffOn ℝ ∞ a Ω) (hDΩ : ∀ w ∈ D, w.2.1 ∈ Ω) {c : E → ℝ} (hc : ContDiffOn ℝ ∞ c Ω) :
    ContDiffOn ℝ ∞ (LW a c F) D := by
  have hai : ∀ u : E, ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => a w.2.1 u) D := fun u =>
    (ha.clm_apply contDiffOn_const).comp (contDiff_fst.comp contDiff_snd).contDiffOn (fun w hw => hDΩ w hw)
  refine ((dT_contDiffOn hD (dT_contDiffOn hD hF)).sub (ContDiffOn.sum fun i _ =>
    dX_contDiffOn hD (dX_contDiffOn hD hF (hai _)) contDiffOn_const)).add ?_
  exact (ofRealCLM.contDiff.comp_contDiffOn (hc.comp (contDiff_fst.comp contDiff_snd).contDiffOn
    (fun w hw => hDΩ w hw))).mul hF

lemma PdivW_contDiffOn (hD : IsOpen D) {F : ℝ × (E × E) → ℝ} (hF : ContDiffOn ℝ ∞ F D)
    (ha : ContDiffOn ℝ ∞ a Ω) (hDΩ : ∀ w ∈ D, w.2.1 ∈ Ω) :
    ContDiffOn ℝ ∞ (PdivW a F) D := by
  have hai : ∀ u : E, ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => a w.2.1 u) D := fun u =>
    (ha.clm_apply contDiffOn_const).comp (contDiff_fst.comp contDiff_snd).contDiffOn (fun w hw => hDΩ w hw)
  exact ContDiffOn.sum fun i _ => dX_contDiffOn hD (dX_contDiffOn hD hF (hai _)) contDiffOn_const

end InverseProblemsLean.FIO
