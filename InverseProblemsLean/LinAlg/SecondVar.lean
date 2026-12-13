import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import InverseProblemsLean.LinAlg.MixedT

/-!
# Differentiating a parametric integral twice (second variation of `∫ ψ(γ) ρ`)

`d/da ∫₀ᵀ G(s, a) ds = ∫₀ᵀ ∂_a G` for `G ∈ C¹`, and for `F(s, a, b) ∈ C²`,
`∂_a ∂_b ∫₀ᵀ F = ∫₀ᵀ D²F(e_a, e_b)`.  For `F = ψ(γ) ρ` the integrand splits into the main term
`ρ D²ψ(γ)(γ_a, γ_b)` and terms linear in `ψ(γ)` and `Dψ(γ)`.
-/

open Set Filter Topology MeasureTheory

namespace InverseProblemsLean.LinAlg

/-- differentiation under the integral sign, `C¹` integrand -/
theorem hasDerivAt_integral_param {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (T a₀ : ℝ) :
    HasDerivAt (fun a => ∫ s in (0:ℝ)..T, G (s, a))
      (∫ s in (0:ℝ)..T, fderiv ℝ G (s, a₀) (0, 1)) a₀ := by
  have hc : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by norm_num)
  have hK : IsCompact (uIcc 0 T ×ˢ Metric.closedBall a₀ 1) :=
    isCompact_uIcc.prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have he : ‖((0:ℝ), (1:ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hγ : ∀ s a : ℝ, HasDerivAt (fun a : ℝ => ((s, a) : ℝ × ℝ)) ((0:ℝ), (1:ℝ)) a :=
    fun s a => (hasDerivAt_const a s).prodMk (hasDerivAt_id a)
  have hd : ∀ s a : ℝ, HasDerivAt (fun a => G (s, a)) (fderiv ℝ G (s, a) (0, 1)) a :=
    fun s a => HasFDerivAt.comp_hasDerivAt_of_eq
      (hl := ((hG.differentiable (by norm_num)) (s, a)).hasFDerivAt) (hf := hγ s a) (hy := rfl)
  have hGc : Continuous G := hG.continuous
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a s => G (s, a)) (F' := fun a s => fderiv ℝ G (s, a) (0, 1))
    (bound := fun _ => M) (s := Metric.ball a₀ 1) (Metric.ball_mem_nhds a₀ one_pos)
    (Eventually.of_forall fun a => (hGc.comp (continuous_id.prodMk continuous_const)
      ).aestronglyMeasurable)
    ((hGc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    ((((ContinuousLinearMap.apply ℝ ℝ ((0:ℝ), (1:ℝ))).continuous.comp hc).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (ae_of_all _ fun s hs a ha => ?_) intervalIntegrable_const
    (ae_of_all _ fun s _ a _ => hd s a)).2
  have hmem : ((s, a) : ℝ × ℝ) ∈ uIcc 0 T ×ˢ Metric.closedBall a₀ 1 :=
    ⟨uIoc_subset_uIcc hs, Metric.ball_subset_closedBall ha⟩
  calc ‖fderiv ℝ G (s, a) (0, 1)‖ ≤ ‖fderiv ℝ G (s, a)‖ * ‖((0:ℝ), (1:ℝ))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ M := by rw [he, mul_one]; exact hM _ hmem

/-- **mixed second derivative under the integral sign** -/
theorem mixed_integral_param {F : ℝ × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (T : ℝ) :
    HasDerivAt (fun a => deriv (fun b => ∫ s in (0:ℝ)..T, F (s, (a, b))) 0)
      (∫ s in (0:ℝ)..T, fderiv ℝ (fderiv ℝ F) (s, (0, 0)) (0, (1, 0)) (0, (0, 1))) 0 := by
  -- inner derivative
  set G : ℝ × ℝ → ℝ := fun q => fderiv ℝ F (q.1, (q.2, 0)) (0, (0, 1)) with hGdef
  have hι : ContDiff ℝ 2 fun q : ℝ × ℝ => ((q.1, (q.2, (0:ℝ))) : ℝ × (ℝ × ℝ)) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hG : ContDiff ℝ 1 G :=
    ((hF.fderiv_right (m := 1) le_rfl).comp (hι.of_le (by norm_num))).clm_apply contDiff_const
  have hinner : ∀ a, deriv (fun b => ∫ s in (0:ℝ)..T, F (s, (a, b))) 0 = ∫ s in (0:ℝ)..T, G (s, a) := by
    intro a
    set F2 : ℝ × ℝ → ℝ := fun q => F (q.1, (a, q.2))
    have hF2 : ContDiff ℝ 1 F2 :=
      (hF.of_le (by norm_num)).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    have h := hasDerivAt_integral_param hF2 T 0
    rw [h.deriv]
    congr 1; funext s
    have hl : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, (a, q.2)) : ℝ × (ℝ × ℝ)))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) (s, 0) :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_const a _).prodMk hasFDerivAt_snd)
    have := ((hF.differentiable (by norm_num)) (s, (a, 0))).hasFDerivAt.comp (s, (0:ℝ)) hl
    rw [show F2 = F ∘ fun q : ℝ × ℝ => ((q.1, (a, q.2)) : ℝ × (ℝ × ℝ)) from rfl, this.fderiv]
    simp [hGdef]
  simp_rw [hinner]
  have h := hasDerivAt_integral_param hG T 0
  convert h using 2
  funext s
  -- `∂_a G = D²F(e_a, e_b)`
  have hD : DifferentiableAt ℝ (fderiv ℝ F) (s, ((0:ℝ), (0:ℝ))) :=
    ((hF.fderiv_right (m := 1) le_rfl).differentiable (by norm_num)) _
  have hl : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, (q.2, (0:ℝ))) : ℝ × (ℝ × ℝ)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ))) (s, 0) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
  have hc := (hD.hasFDerivAt.comp (s, (0:ℝ)) hl).clm_apply
    (hasFDerivAt_const ((0:ℝ), ((0:ℝ), (1:ℝ))) (s, (0:ℝ)))
  rw [show G = fun q : ℝ × ℝ => (fderiv ℝ F ∘ fun q : ℝ × ℝ => ((q.1, (q.2, (0:ℝ))) : ℝ × (ℝ × ℝ)))
    q ((0:ℝ), ((0:ℝ), (1:ℝ))) from rfl, hc.fderiv]
  simp

/-- second derivative of `ψ(γ) ρ`: main term `ρ D²ψ(Dγ u, Dγ v)` plus terms linear in
`Dψ(γ)` and `ψ(γ)` -/
theorem fderiv2_comp_mul {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : P → E} {ψ : E → ℝ} {ρ : P → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hψ : ContDiff ℝ 2 ψ) (hρ : ContDiff ℝ 2 ρ) (p u v : P) :
    fderiv ℝ (fderiv ℝ fun q => ψ (γ q) * ρ q) p u v =
      ρ p * fderiv ℝ (fderiv ℝ ψ) (γ p) (fderiv ℝ γ p u) (fderiv ℝ γ p v)
      + fderiv ℝ ψ (γ p) (ρ p • fderiv ℝ (fderiv ℝ γ) p u v + fderiv ℝ ρ p u • fderiv ℝ γ p v
          + fderiv ℝ ρ p v • fderiv ℝ γ p u)
      + ψ (γ p) * fderiv ℝ (fderiv ℝ ρ) p u v := by
  have dγ : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have dψ : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have dρ : Differentiable ℝ ρ := hρ.differentiable (by norm_num)
  have dDγ : Differentiable ℝ (fderiv ℝ γ) := (hγ.fderiv_right (m := 1) le_rfl).differentiable (by norm_num)
  have dDψ : Differentiable ℝ (fderiv ℝ ψ) := (hψ.fderiv_right (m := 1) le_rfl).differentiable (by norm_num)
  have dDρ : Differentiable ℝ (fderiv ℝ ρ) := (hρ.fderiv_right (m := 1) le_rfl).differentiable (by norm_num)
  -- first derivative everywhere
  have h1 : ∀ q, fderiv ℝ (fun q => ψ (γ q) * ρ q) q v =
      fderiv ℝ ψ (γ q) (fderiv ℝ γ q v) * ρ q + ψ (γ q) * fderiv ℝ ρ q v := by
    intro q
    have hd := ((dψ (γ q)).hasFDerivAt.comp q (dγ q).hasFDerivAt).mul (dρ q).hasFDerivAt
    rw [show fderiv ℝ (fun q => ψ (γ q) * ρ q) q = _ from hd.fderiv]
    simp; ring
  have hfd : Differentiable ℝ (fderiv ℝ fun q => ψ (γ q) * ρ q) :=
    ((hψ.comp hγ).mul hρ |>.fderiv_right (m := 1) le_rfl).differentiable (by norm_num)
  rw [← fderiv_apply_const (hfd p) v u]
  simp_rw [h1]
  -- differentiate the explicit first derivative
  have hA : HasFDerivAt (fun q => fderiv ℝ ψ (γ q) (fderiv ℝ γ q v))
      ((fderiv ℝ ψ (γ p)).comp ((fderiv ℝ (fderiv ℝ γ) p).flip v) +
        ((fderiv ℝ (fderiv ℝ ψ) (γ p)).comp (fderiv ℝ γ p)).flip (fderiv ℝ γ p v)) p := by
    have hψ2 := (dDψ (γ p)).hasFDerivAt.comp p (dγ p).hasFDerivAt
    have hγ2 := (dDγ p).hasFDerivAt.clm_apply (hasFDerivAt_const v p)
    refine (hψ2.clm_apply hγ2).congr_fderiv ?_
    ext w; simp
  have hB := ((dψ (γ p)).hasFDerivAt.comp p (dγ p).hasFDerivAt)
  have hC := (dDρ p).hasFDerivAt.clm_apply (hasFDerivAt_const v p)
  have hall := (hA.mul (dρ p).hasFDerivAt).add (hB.mul hC)
  rw [show fderiv ℝ (fun p => fderiv ℝ ψ (γ p) (fderiv ℝ γ p v) * ρ p +
      ψ (γ p) * fderiv ℝ ρ p v) p = _ from hall.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
    ContinuousLinearMap.coe_comp', Function.comp_apply, map_add, map_smul,
    ContinuousLinearMap.zero_apply, add_zero, map_zero, mul_zero]
  ring

end InverseProblemsLean.LinAlg
