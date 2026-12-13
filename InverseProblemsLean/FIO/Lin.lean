import InverseProblemsLean.FIO.Amp

/-!
# Linearity of `dT`, `dX`, `LW` on finite sums of smooth functions
-/

open Set Filter Topology Metric Complex
open scoped ContDiff InnerProductSpace

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : Set (ℝ × (E × E))}

lemma fderiv_sum_const {ι : Type*} (s : Finset ι) {F : ι → ℝ × (E × E) → ℂ} (cf : ι → ℂ)
    {w : ℝ × (E × E)} (hF : ∀ j ∈ s, DifferentiableAt ℝ (F j) w) :
    fderiv ℝ (fun v => ∑ j ∈ s, cf j * F j v) w = ∑ j ∈ s, cf j • fderiv ℝ (F j) w := by
  have h : HasFDerivAt (fun v => ∑ j ∈ s, cf j * F j v) (∑ j ∈ s, cf j • fderiv ℝ (F j) w) w := by
    apply HasFDerivAt.fun_sum
    intro j hj
    exact (hF j hj).hasFDerivAt.const_mul (cf j)
  exact h.fderiv

lemma dT_sum (hD : IsOpen D) {ι : Type*} (s : Finset ι) {F : ι → ℝ × (E × E) → ℂ} (cf : ι → ℂ)
    (hF : ∀ j ∈ s, ContDiffOn ℝ ∞ (F j) D) {w : ℝ × (E × E)} (hw : w ∈ D) :
    dT (fun v => ∑ j ∈ s, cf j * F j v) w = ∑ j ∈ s, cf j * dT (F j) w := by
  unfold dT
  rw [fderiv_sum_const s cf (fun j hj => diff_of_mem hD (hF j hj) hw)]
  simp [ContinuousLinearMap.sum_apply]

lemma dX_sum (hD : IsOpen D) {ι : Type*} (s : Finset ι) {F : ι → ℝ × (E × E) → ℂ} (cf : ι → ℂ)
    (hF : ∀ j ∈ s, ContDiffOn ℝ ∞ (F j) D) {w : ℝ × (E × E)} (hw : w ∈ D) (v : E) :
    dX (fun v => ∑ j ∈ s, cf j * F j v) w v = ∑ j ∈ s, cf j * dX (F j) w v := by
  unfold dX
  rw [fderiv_sum_const s cf (fun j hj => diff_of_mem hD (hF j hj) hw)]
  simp [ContinuousLinearMap.sum_apply]

lemma sum_contDiffOn {ι : Type*} (s : Finset ι) {F : ι → ℝ × (E × E) → ℂ} (cf : ι → ℂ)
    (hF : ∀ j ∈ s, ContDiffOn ℝ ∞ (F j) D) : ContDiffOn ℝ ∞ (fun v => ∑ j ∈ s, cf j * F j v) D :=
  ContDiffOn.sum fun j hj => contDiffOn_const.mul (hF j hj)

lemma LW_sum (hD : IsOpen D) {a : E → E →L[ℝ] E} {Ω : Set E} (ha : ContDiffOn ℝ ∞ a Ω)
    (hDΩ : ∀ w ∈ D, w.2.1 ∈ Ω) (c : E → ℝ) {ι : Type*} (s : Finset ι) {F : ι → ℝ × (E × E) → ℂ}
    (cf : ι → ℂ) (hF : ∀ j ∈ s, ContDiffOn ℝ ∞ (F j) D) {w : ℝ × (E × E)} (hw : w ∈ D) :
    LW a c (fun v => ∑ j ∈ s, cf j * F j v) w = ∑ j ∈ s, cf j * LW a c (F j) w := by
  have hai : ∀ u : E, ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => a w.2.1 u) D := fun u =>
    (ha.clm_apply contDiffOn_const).comp (contDiff_fst.comp contDiff_snd).contDiffOn (fun w hw => hDΩ w hw)
  -- `dT (Σ) = Σ dT` on `D`
  have h1 : EqOn (dT fun v => ∑ j ∈ s, cf j * F j v) (fun v => ∑ j ∈ s, cf j * dT (F j) v) D :=
    fun v hv => dT_sum hD s cf hF hv
  have h2 : ∀ u : E, EqOn (fun v => dX (fun v => ∑ j ∈ s, cf j * F j v) v (a v.2.1 u))
      (fun v => ∑ j ∈ s, cf j * dX (F j) v (a v.2.1 u)) D :=
    fun u v hv => dX_sum hD s cf hF hv _
  have hTT : dT (dT fun v => ∑ j ∈ s, cf j * F j v) w = ∑ j ∈ s, cf j * dT (dT (F j)) w := by
    have hev : (dT fun v => ∑ j ∈ s, cf j * F j v) =ᶠ[𝓝 w] fun v => ∑ j ∈ s, cf j * dT (F j) v :=
      Filter.eventuallyEq_of_mem (hD.mem_nhds hw) h1
    unfold dT at hev ⊢
    rw [hev.fderiv_eq]
    exact dT_sum hD s cf (fun j hj => dT_contDiffOn hD (hF j hj)) hw
  have hXX : ∀ u : E, dX (fun v => dX (fun v => ∑ j ∈ s, cf j * F j v) v (a v.2.1 u)) w u =
      ∑ j ∈ s, cf j * dX (fun v => dX (F j) v (a v.2.1 u)) w u := by
    intro u
    have hev := Filter.eventuallyEq_of_mem (hD.mem_nhds hw) (h2 u)
    unfold dX at hev ⊢
    rw [hev.fderiv_eq]
    exact dX_sum hD s cf (fun j hj => dX_contDiffOn hD (hF j hj) (hai u)) hw u
  unfold LW
  rw [hTT]
  simp only [hXX]
  rw [Finset.sum_comm (f := fun i j => cf j * dX (fun v => dX (F j) v (a v.2.1 (PDE.bas E i))) w (PDE.bas E i))]
  simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, mul_add, mul_left_comm]

end InverseProblemsLean.FIO
