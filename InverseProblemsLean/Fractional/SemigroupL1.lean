/-
  分数阶微积分基础设施 · L¹ 函数的半群性与 Caputo 反演

  1. `rlIntegral_rlIntegral_L1`：φ ∈ L¹(0,t) 可测，α + β ≥ 1 时 I^α I^β φ(t) = I^{α+β} φ(t)
     （RLSemigroup 中的版本要求 φ 有界）。由加权卷积结合律（权 e ≡ 1）与
     I^β[σ^{α-1}](τ) = Γ(α)/Γ(α+β) τ^{α+β-1} 得到。
  2. `rlIntegral_caputo_L1`：I^γ ∂^γ ρ(t) = ∫₀ᵗ ρ'（ρ' ∈ L¹），即 ρ = ρ(0) + I^γ ∂^γ ρ。
  3. `integrableOn_kernel_mul_caputo`：s ↦ (T-s)^{γ-1} ∂^γ ρ(s) 在 (0,T] 上可积。
-/
import InverseProblemsLean.Fractional.FracIBP

open Real MeasureTheory Set Filter Interval

namespace InverseProblemsLean.Fractional

private lemma rlIntegral_def (a : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    rlIntegral a f x = ((Real.Gamma a)⁻¹ : ℝ) * ∫ s in (0:ℝ)..x, (((x - s) ^ (a - 1) : ℝ) : ℂ) * f s :=
  rfl

/-- **L¹ 半群性**（α + β ≥ 1）。 -/
theorem rlIntegral_rlIntegral_L1 {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hab : 1 ≤ α + β)
    (ht : 0 < t) {φ : ℝ → ℂ} (hφm : Measurable φ) (hφ : IntegrableOn φ (Ioc 0 t)) :
    rlIntegral α (fun s => rlIntegral β φ s) t = rlIntegral (α + β) φ t := by
  have key := (integral_rlIntegral_mul_weight (a := α) (δ := β) (T := t) (C := 1)
    (e := fun _ => (1:ℂ)) hα hβ hab ht hφm hφ measurable_const (fun _ _ => by simp)).2
  simp only [mul_one] at key
  have hker : ∀ᵐ r ∂volume, r ∈ Ι (0:ℝ) t →
      φ r * rlIntegral β (fun σ => ((σ ^ (α - 1) : ℝ) : ℂ)) (t - r)
        = (((Real.Gamma α / Real.Gamma (α + β)) : ℝ) : ℂ)
          * ((((t - r) ^ (α + β - 1) : ℝ) : ℂ) * φ r) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton t)] with r hrt hr
    rw [uIoc_of_le ht.le] at hr
    have hrt' : r < t := lt_of_le_of_ne hr.2 (fun h => hrt (by rw [h]; rfl))
    rw [rlIntegral_rpow hβ (by linarith : -1 < α - 1) (by linarith : 0 < t - r),
      show α - 1 + 1 = α by ring, show α - 1 + β + 1 = α + β by ring,
      show α - 1 + β = α + β - 1 by ring]
    push_cast; ring
  rw [intervalIntegral.integral_congr_ae hker, intervalIntegral.integral_const_mul] at key
  have hcomm : ∫ s in (0:ℝ)..t, (((t - s) ^ (α - 1) : ℝ) : ℂ) * rlIntegral β φ s
      = ∫ s in (0:ℝ)..t, rlIntegral β φ s * (((t - s) ^ (α - 1) : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr; intro s _; simp only; ring
  rw [rlIntegral_def α _ t, rlIntegral_def (α + β) φ t, hcomm, key]
  have hGα := (Real.Gamma_pos_of_pos hα).ne'
  have hGαβ := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
  push_cast
  field_simp

/-- **Caputo 反演（L¹ 版）**：`I^γ (∂^γ ρ)(t) = ∫₀ᵗ ρ'`（0 < γ < 1，ρ' ∈ L¹ 可测）。 -/
theorem rlIntegral_caputo_L1 {γ t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 < t)
    {φ : ℝ → ℂ} (hφm : Measurable φ) (hφ : IntegrableOn φ (Ioc 0 t)) :
    rlIntegral γ (fun s => caputo γ φ s) t = ∫ s in (0:ℝ)..t, φ s := by
  show rlIntegral γ (fun s => rlIntegral (1 - γ) φ s) t = _
  rw [rlIntegral_rlIntegral_L1 hγ0 (by linarith) (by linarith) ht hφm hφ,
    show γ + (1 - γ) = 1 by ring, rlIntegral_def]
  simp [Real.Gamma_one]

/-- `ρ(t) = ρ(0) + I^γ ∂^γ ρ(t)`（ρ ∈ W^{1,1}）。 -/
theorem caputo_inversion {γ t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 < t)
    {ρ ρ' : ℝ → ℂ} (hm : Measurable ρ') (hi : IntegrableOn ρ' (Ioc 0 t))
    (hρ : ρ t = ρ 0 + ∫ r in (0:ℝ)..t, ρ' r) :
    ρ t = ρ 0 + rlIntegral γ (fun s => caputo γ ρ' s) t := by
  rw [rlIntegral_caputo_L1 hγ0 hγ1 ht hm hi, hρ]

/-- `s ↦ (T-s)^{γ-1} ∂^γ ρ(s)` 在 (0,T] 上可积。 -/
theorem integrableOn_kernel_mul_caputo {γ T : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 < T)
    {φ : ℝ → ℂ} (hφm : Measurable φ) (hφ : IntegrableOn φ (Ioc 0 T)) :
    IntegrableOn (fun s => (((T - s) ^ (γ - 1) : ℝ) : ℂ) * caputo γ φ s) (Ioc 0 T) := by
  have key := (integral_rlIntegral_mul_weight (a := γ) (δ := 1 - γ) (T := T) (C := 1)
    (e := fun _ => (1:ℂ)) hγ0 (by linarith) (by linarith) hT hφm hφ measurable_const
    (fun _ _ => by simp)).1
  refine key.congr_fun (fun s _ => ?_) measurableSet_Ioc
  simp only [caputo, mul_one]; ring

end InverseProblemsLean.Fractional
