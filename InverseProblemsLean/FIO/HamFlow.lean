import InverseProblemsLean.FIO.FlowVar
import InverseProblemsLean.FIO.Hamilton
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The Hamilton flow near a compact set

For `p ∈ C^∞(U)` and a compact `K₀ ⊂ U`: a smooth compactly supported field `Vc` equal to the
Hamilton field `hamV p` on an open `U₁ ⊃ K₀`, its smooth two-sided flow `G`, and `T > 0` such that
trajectories from `K₀` stay in `U₁` for `|τ| ≤ T` (`ham_flow`).
-/

open Set Filter Topology Metric
open scoped ContDiff InnerProductSpace

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma hamV_contDiffOn {p : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hp : ContDiffOn ℝ ∞ p U) :
    ContDiffOn ℝ ∞ (hamV p) U := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ p) U := hp.fderiv_of_isOpen hU (by simp)
  set T : (E →L[ℝ] ℝ) →L[ℝ] E := (((InnerProductSpace.toDual ℝ E).symm.toLinearEquiv.toContinuousLinearEquiv :
    (E →L[ℝ] ℝ) ≃L[ℝ] E) : (E →L[ℝ] ℝ) →L[ℝ] E)
  have hξ : ContDiffOn ℝ ∞ (dξp p) U := by
    have := ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip
      (ContinuousLinearMap.inr ℝ E E)).contDiff.comp_contDiffOn hd
    convert this using 1
    funext q; ext v; simp [dξp]
  have hx : ContDiffOn ℝ ∞ (dxp p) U := by
    have := ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip
      (ContinuousLinearMap.inl ℝ E E)).contDiff.comp_contDiffOn hd
    convert this using 1
    funext q; ext v; simp [dxp]
  exact (T.contDiff.comp_contDiffOn hξ).prodMk (T.contDiff.comp_contDiffOn hx).neg

/-- **the Hamilton flow near a compact set** -/
theorem ham_flow {p : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hp : ContDiffOn ℝ ∞ p U)
    {K0 : Set (E × E)} (hK0 : IsCompact K0) (hKU : K0 ⊆ U) :
    ∃ (Vc : E × E → E × E) (G : ℝ → E × E → E × E) (U1 : Set (E × E)) (T : ℝ),
      0 < T ∧ T < 1 ∧ IsOpen U1 ∧ K0 ⊆ U1 ∧ U1 ⊆ U ∧ ContDiff ℝ ∞ Vc ∧
      (∀ q ∈ U1, Vc =ᶠ[𝓝 q] hamV p) ∧ (∀ q, G 0 q = q) ∧
      (∀ k : ℕ, ContDiffOn ℝ k (fun x : ℝ × (E × E) => G x.1 x.2) (Ioo (-1) 1 ×ˢ univ)) ∧
      (∀ q, ∀ τ ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun τ => G τ q) (Vc (G τ q)) τ) ∧
      (∀ q ∈ K0, ∀ τ ∈ Icc (-T) T, G τ q ∈ U1) := by
  obtain ⟨δ, hδ, hδU⟩ := hK0.exists_cthickening_subset_open hU hKU
  set s1 := cthickening (δ / 2) K0
  set s0 := (thickening δ K0)ᶜ
  have hdisj : Disjoint s0 s1 := by
    rw [Set.disjoint_left]
    intro q hq0 hq1
    exact hq0 (cthickening_subset_thickening' hδ (by linarith) K0 hq1)
  obtain ⟨χ, hχc, hχr, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (isOpen_thickening.isClosed_compl) isClosed_cthickening hdisj
  set Vc : E × E → E × E := fun q => χ q • hamV p q
  have hH := hamV_contDiffOn hU hp
  have hVc : ContDiff ℝ ∞ Vc := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ U
    · exact (hχc.contDiffAt).smul ((hH.contDiffAt (hU.mem_nhds hq)))
    · have hq' : q ∉ cthickening δ K0 := fun h => hq (hδU h)
      have hev : Vc =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hq'] with z hz
        have : z ∈ s0 := fun h => hz (thickening_subset_cthickening δ K0 h)
        simp [Vc, (hχ0 z).1 this]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hVs : HasCompactSupport Vc := by
    refine HasCompactSupport.intro (hK0.cthickening (r := δ)) fun z hz => ?_
    have : z ∈ s0 := fun h => hz (thickening_subset_cthickening δ K0 h)
    simp [Vc, (hχ0 z).1 this]
  set U1 := thickening (δ / 2) K0
  have hU1 : IsOpen U1 := isOpen_thickening
  have hK1 : K0 ⊆ U1 := self_subset_thickening (by linarith) K0
  have hU1U : U1 ⊆ U := (thickening_subset_cthickening _ _).trans
    ((cthickening_mono (by linarith) K0).trans hδU)
  have hVeq : ∀ q ∈ U1, Vc =ᶠ[𝓝 q] hamV p := fun q hq => by
    filter_upwards [hU1.mem_nhds hq] with z hz
    simp [Vc, (hχ1 z).1 (thickening_subset_cthickening _ _ hz)]
  obtain ⟨G, hG0, hGs, hGd⟩ := cs_flow hVc hVs
  obtain ⟨Mv, hMv⟩ := hVs.exists_bound_of_continuous hVc.continuous
  set M := max Mv 0 + 1
  have hM : 0 < M := by positivity
  set T := min (1 / 2) (δ / (4 * M))
  have hT : 0 < T := lt_min (by norm_num) (by positivity)
  have hT1 : T < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨Vc, G, U1, T, hT, hT1, hU1, hK1, hU1U, hVc, hVeq, hG0, hGs, hGd, fun q hq τ hτ => ?_⟩
  have hsub : Icc (-T) T ⊆ Ioo (-1 : ℝ) 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => G s q)
    (f' := fun s => Vc (G s q)) (C := M) (x := 0) (y := τ)
    (fun s hs => (hGd q s (hsub hs)).hasDerivWithinAt)
    (fun s _ => (hMv _).trans (by simp only [M]; linarith [le_max_left Mv 0]))
    (convex_Icc (-T) T) ⟨by linarith, by linarith⟩ hτ
  rw [hG0, sub_zero] at hmv
  rw [mem_thickening_iff]
  refine ⟨q, hq, ?_⟩
  rw [dist_eq_norm]
  have hτT : ‖τ‖ ≤ T := by rw [Real.norm_eq_abs, abs_le]; exact ⟨hτ.1, hτ.2⟩
  calc ‖G τ q - q‖ ≤ M * ‖τ‖ := hmv
    _ ≤ M * (δ / (4 * M)) := mul_le_mul_of_nonneg_left (hτT.trans (min_le_right _ _)) hM.le
    _ = δ / 4 := by field_simp
    _ < δ / 2 := by linarith
end InverseProblemsLean.FIO
