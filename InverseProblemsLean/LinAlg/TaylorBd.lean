import InverseProblemsLean.LinAlg.Taylor2
import InverseProblemsLean.LinAlg.BdOn

/-!
# Second-order Taylor remainder in the parameter from uniform derivative bounds
-/

open Set Filter Topology

namespace InverseProblemsLean.LinAlg

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxSynthPendingDepth 3 in
/-- **second-order remainder in `t`, with one space derivative, from `BdOn S 3 C F`** -/
theorem taylor2_bdOn {F : ℝ × X → ℝ} {S : Set (ℝ × X)} (hS : IsOpen S) {C : ℝ}
    (hF : BdOn S 3 C F) {δ : ℝ} {q : X} (hq : ∀ s ∈ Icc (-δ) δ, ((s, q) : ℝ × X) ∈ S) :
    ∀ t ∈ Icc (-δ) δ,
      |F (t, q) - F (0, q) - t * fderiv ℝ F (0, q) (1, 0)| ≤ C * t ^ 2 ∧
      ∀ w : X, |fderiv ℝ F (t, q) (0, w) - fderiv ℝ F (0, q) (0, w) -
        t * fderiv ℝ (fderiv ℝ F) (0, q) (1, 0) (0, w)| ≤ C * ‖w‖ * t ^ 2 := by
  intro t ht
  set M2 := C
  set M3 := C
  have hC3 : ∀ s ∈ Icc (-δ) δ, ContDiffAt ℝ 3 F (s, q) := fun s hs =>
    hF.1.contDiffAt (hS.mem_nhds (hq s hs))
  have hb : ∀ i ≤ 3, ∀ s ∈ Icc (-δ) δ, ‖iteratedFDeriv ℝ i F (s, q)‖ ≤ C := fun i hi s hs => by
    have := hF.2 i hi _ (hq s hs)
    rwa [iteratedFDerivWithin_of_isOpen i hS (hq s hs)] at this
  have hM2 : ∀ s ∈ Icc (-δ) δ, ‖fderiv ℝ (fderiv ℝ F) (s, q)‖ ≤ M2 := fun s hs => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hb 2 (by norm_num) s hs
  have hM3 : ∀ s ∈ Icc (-δ) δ, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (s, q)‖ ≤ M3 := fun s hs => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact hb 3 le_rfl s hs
  have hγ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((s, q) : ℝ × X)) ((1:ℝ), (0:X)) s :=
    fun s => (hasDerivAt_id s).prodMk (hasDerivAt_const s q)
  have hD1 : ∀ s ∈ Icc (-δ) δ, DifferentiableAt ℝ F (s, q) := fun s hs =>
    (hC3 s hs).differentiableAt (by norm_num)
  have hD2 : ∀ s ∈ Icc (-δ) δ, DifferentiableAt ℝ (fderiv ℝ F) (s, q) := fun s hs =>
    ((hC3 s hs).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hD3 : ∀ s ∈ Icc (-δ) δ, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) (s, q) :=
    fun s hs => (((hC3 s hs).fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : ‖((1:ℝ), (0:X))‖ = 1 := by simp [Prod.norm_def]
  constructor
  · -- `φ(s) = F(s, q)`
    refine taylor2_le (φ := fun s => F (s, q)) (M := M2)
      (φ' := fun s => fderiv ℝ F (s, q) (1, 0))
      (φ'' := fun s => fderiv ℝ (fderiv ℝ F) (s, q) (1, 0) (1, 0)) (fun s hs => ?_)
      (fun s hs => ?_) (fun s hs => ?_) t ht
    · exact HasFDerivAt.comp_hasDerivAt_of_eq (hl := (hD1 s hs).hasFDerivAt) (hf := hγ s)
        (hy := rfl)
    · have := (hD2 s hs).hasFDerivAt.clm_apply (hasFDerivAt_const ((1:ℝ), (0:X)) (s, q))
      have := HasFDerivAt.comp_hasDerivAt_of_eq (hl := this) (hf := hγ s) (hy := rfl)
      convert this using 1
      · rfl
      · simp
    · refine (le_trans ?_ le_rfl)
      have := (hM2 s hs)
      calc |fderiv ℝ (fderiv ℝ F) (s, q) (1, 0) (1, 0)|
          ≤ ‖fderiv ℝ (fderiv ℝ F) (s, q) (1, 0)‖ * ‖((1:ℝ), (0:X))‖ := by
            rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ F) (s, q)‖ * ‖((1:ℝ), (0:X))‖ * ‖((1:ℝ), (0:X))‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ M2 := by rw [he, mul_one, mul_one]; exact this
  · intro w
    have hb := taylor2_le (φ := fun s => fderiv ℝ F (s, q) (0, w))
      (φ' := fun s => fderiv ℝ (fderiv ℝ F) (s, q) (1, 0) (0, w))
      (φ'' := fun s => fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (s, q) (1, 0) (1, 0) (0, w))
      (M := M2 * ‖w‖) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) t ht
    · calc _ ≤ _ := hb
        _ = M2 * ‖w‖ * t ^ 2 := rfl
    · have := ((hD2 s hs).hasFDerivAt.clm_apply (hasFDerivAt_const ((0:ℝ), w) (s, q)))
      have := HasFDerivAt.comp_hasDerivAt_of_eq (hl := this) (hf := hγ s) (hy := rfl)
      convert this using 1
      · rfl
      · simp
    · have := ((hD3 s hs).hasFDerivAt.clm_apply (hasFDerivAt_const ((1:ℝ), (0:X)) (s, q))).clm_apply
        (hasFDerivAt_const ((0:ℝ), w) (s, q))
      have := HasFDerivAt.comp_hasDerivAt_of_eq (hl := this) (hf := hγ s) (hy := rfl)
      convert this using 1
      · rfl
      · simp
    · have hw : ‖((0:ℝ), w)‖ = ‖w‖ := by simp [Prod.norm_def]
      have := hM3 s hs
      calc |fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (s, q) (1, 0) (1, 0) (0, w)|
          ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (s, q)‖ * ‖((1:ℝ), (0:X))‖ * ‖((1:ℝ), (0:X))‖
              * ‖((0:ℝ), w)‖ := by
            rw [← Real.norm_eq_abs]
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            gcongr
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ M2 * ‖w‖ := by
            rw [he, hw, mul_one, mul_one]
            gcongr

end InverseProblemsLean.LinAlg
