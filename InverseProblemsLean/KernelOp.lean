import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Operators `G ↦ (k ↦ ⟪Φ k, G⟫)` into `L²(-1,1)`

For a Hilbert space `H` and a continuous family `Φ : ℝ → H`, the map
`T_Φ G = (k ↦ ⟪Φ k, G⟫) ∈ L²((-1,1))` is a bounded operator with
`‖T_Φ‖ ≤ √2 · sup_{|k|<1} ‖Φ k‖`; it is compact when `Φ k` lies in a fixed finite-dimensional
span with continuous coefficients, and hence (by norm limits) whenever `Φ` is a uniform limit of
such families on `(-1,1)`. -/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

namespace InverseProblemsLean.KernelOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The measure on `(-1,1)`. -/
noncomputable abbrev ν : Measure ℝ := volume.restrict (Ioo (-1:ℝ) 1)

/-- The target space `L²(-1,1)`. -/
noncomputable abbrev K := Lp ℂ 2 ν

lemma memK {h : ℝ → ℂ} (hc : Continuous h) : MemLp h 2 ν := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with k hk
  exact hC k (Ioo_subset_Icc_self hk)

lemma continuous_inner_family {Φ : ℝ → H} (hΦ : Continuous Φ) (G : H) :
    Continuous fun k => ⟪Φ k, G⟫_ℂ := hΦ.inner continuous_const

/-- `T_Φ` as a linear map. -/
noncomputable def TL (Φ : ℝ → H) (hΦ : Continuous Φ) : H →ₗ[ℂ] K where
  toFun G := (memK (continuous_inner_family hΦ G)).toLp _
  map_add' G₁ G₂ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun k => inner_add_right _ _ _)
  map_smul' c G := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun k => inner_smul_right _ _ _)

lemma norm_TL_le {Φ : ℝ → H} (hΦ : Continuous Φ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ k ∈ Ioo (-1:ℝ) 1, ‖Φ k‖ ≤ B) (G : H) :
    ‖TL Φ hΦ G‖ ≤ measureUnivNNReal ν ^ (2:ℝ≥0∞).toReal⁻¹ * (B * ‖G‖) := by
  apply Lp.norm_le_of_ae_bound (by positivity)
  filter_upwards [MemLp.coeFn_toLp (memK (continuous_inner_family hΦ G)),
    ae_restrict_mem measurableSet_Ioo] with k hk hkI
  show ‖((memK (continuous_inner_family hΦ G)).toLp _ : ℝ → ℂ) k‖ ≤ _
  rw [hk]
  exact (norm_inner_le_norm _ _).trans (by gcongr; exact hB k hkI)

/-- `T_Φ` as a continuous linear map. -/
noncomputable def T (Φ : ℝ → H) (hΦ : Continuous Φ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ k ∈ Ioo (-1:ℝ) 1, ‖Φ k‖ ≤ B) : H →L[ℂ] K :=
  (TL Φ hΦ).mkContinuous (measureUnivNNReal ν ^ (2:ℝ≥0∞).toReal⁻¹ * B) fun G => by
    rw [mul_assoc]; exact norm_TL_le hΦ hB0 hB G

lemma T_apply_ae (Φ : ℝ → H) (hΦ : Continuous Φ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ k ∈ Ioo (-1:ℝ) 1, ‖Φ k‖ ≤ B) (G : H) :
    (T Φ hΦ hB0 hB G : ℝ → ℂ) =ᵐ[ν] fun k => ⟪Φ k, G⟫_ℂ :=
  MemLp.coeFn_toLp (memK (continuous_inner_family hΦ G))

lemma norm_T_le (Φ : ℝ → H) (hΦ : Continuous Φ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ k ∈ Ioo (-1:ℝ) 1, ‖Φ k‖ ≤ B) :
    ‖T Φ hΦ hB0 hB‖ ≤ measureUnivNNReal ν ^ (2:ℝ≥0∞).toReal⁻¹ * B :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- `T_Φ - T_Ψ = T_{Φ-Ψ}`, with an explicit norm bound. -/
lemma norm_T_sub_le (Φ Ψ : ℝ → H) (hΦ : Continuous Φ) (hΨ : Continuous Ψ) {B B' ε : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ k ∈ Ioo (-1:ℝ) 1, ‖Φ k‖ ≤ B)
    (hB0' : 0 ≤ B') (hB' : ∀ k ∈ Ioo (-1:ℝ) 1, ‖Ψ k‖ ≤ B') (hε0 : 0 ≤ ε)
    (hε : ∀ k ∈ Ioo (-1:ℝ) 1, ‖Φ k - Ψ k‖ ≤ ε) :
    ‖T Φ hΦ hB0 hB - T Ψ hΨ hB0' hB'‖ ≤ measureUnivNNReal ν ^ (2:ℝ≥0∞).toReal⁻¹ * ε := by
  have hD : Continuous (Φ - Ψ) := hΦ.sub hΨ
  have heq : T Φ hΦ hB0 hB - T Ψ hΨ hB0' hB' = T (Φ - Ψ) hD hε0 hε := by
    ext1 G
    show (TL Φ hΦ G) - (TL Ψ hΨ G) = TL (Φ - Ψ) hD G
    simp only [TL, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun k => (inner_sub_left _ _ _).symm)
  rw [heq]; exact norm_T_le _ _ _ _

/-- Finite-span families give compact operators. -/
lemma isCompact_T_finite {N : ℕ} (c : Fin N → ℝ → ℂ) (hc : ∀ n, Continuous (c n)) (p : Fin N → H)
    (hΦ : Continuous fun k => ∑ n, c n k • p n) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ k ∈ Ioo (-1:ℝ) 1, ‖∑ n, c n k • p n‖ ≤ B) :
    IsCompactOperator (T (fun k => ∑ n, c n k • p n) hΦ hB0 hB) := by
  -- G ↦ (⟪p n, G⟫)_n
  let P : H →L[ℂ] (Fin N → ℂ) := ContinuousLinearMap.pi fun n => innerSL ℂ (p n)
  have hcont : ∀ v : Fin N → ℂ, Continuous fun k => ∑ n, (starRingEnd ℂ) (c n k) * v n :=
    fun v => continuous_finsetSum _ fun n _ =>
      ((Complex.continuous_conj.comp (hc n)).mul continuous_const)
  let Lℓ : (Fin N → ℂ) →ₗ[ℂ] K :=
    { toFun := fun v => (memK (hcont v)).toLp _
      map_add' := fun v w => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun k => ?_)
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun k => ?_)
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring }
  let L : (Fin N → ℂ) →L[ℂ] K := LinearMap.toContinuousLinearMap Lℓ
  have hP : IsCompactOperator P := isCompactOperator_of_locallyCompactSpace_dom P
  have heq : T (fun k => ∑ n, c n k • p n) hΦ hB0 hB = L.comp P := by
    ext1 G
    show TL _ hΦ G = Lℓ (P G)
    simp only [TL, LinearMap.coe_mk, AddHom.coe_mk, Lℓ]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun k => ?_)
    simp only [P, ContinuousLinearMap.pi_apply, innerSL_apply_apply, sum_inner, inner_smul_left]
  rw [heq]
  exact hP.clm_comp L

end InverseProblemsLean.KernelOp
