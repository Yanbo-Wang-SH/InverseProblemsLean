/-
  分数阶微积分基础设施 · Caputo 导数与 RL 积分的关系、分数阶分部积分

  1. `rlIntegral_caputo`：I^γ(∂^γ ρ) = ∫₀ᵗ ρ' （ρ' 有界可测），即 I^γ ∂^γ ρ = ρ - ρ(0)。
  2. `integral_rlIntegral_mul_weight`：卷积结合律（加权半群性）
        ∫₀ᵀ (I^δ φ)(s) · (T-s)^{a-1} e(T-s) ds = ∫₀ᵀ φ(r) · I^δ[σ^{a-1} e(σ)](T-r) dr，
     φ ∈ L¹(0,T) 可测，e 在 [0,T] 上有界可测，a + δ ≥ 1。
  3. 乘子 c(λ) 的分数阶表示：
        c(λ) = ρ(0) g_λ(T) + ∫₀ᵀ (∂^γ ρ)(T-s) h_{λ,γ}(s) ds,
        h_{λ,γ}(s) = iλ s^{α+γ-1} E_{α,α+γ}(-iλ s^α)，
     以及 h_{λ,1} = g_λ 与 Re h_{λ,γ} 的公式。
-/
import InverseProblemsLean.Fractional.ModalGeneral
import InverseProblemsLean.Fractional.MLSpecial
import InverseProblemsLean.Fractional.RLSemigroup

open Real MeasureTheory Set Filter

namespace InverseProblemsLean.Fractional

/-! ## Caputo 与 RL 积分 -/

/-- `I^γ (∂^γ f) = I^1 f' = ∫₀ᵗ f'`（0 < γ < 1，f' 有界可测）。 -/
theorem rlIntegral_caputo {γ t M : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 < t)
    {f' : ℝ → ℂ} (hm : Measurable f') (hb : ∀ r, ‖f' r‖ ≤ M) :
    rlIntegral γ (fun s => caputo γ f' s) t = ∫ s in (0:ℝ)..t, f' s := by
  unfold caputo
  rw [rlIntegral_rlIntegral hγ0 (by linarith) ht hm hb, show γ + (1 - γ) = 1 by ring]
  unfold rlIntegral
  simp [Real.Gamma_one]

/-- **Caputo 导数的左逆**：若 ρ(s) = ρ(0) + ∫₀ˢ ρ'，ρ' 有界可测，则 I^γ ∂^γ ρ = ρ - ρ(0)。 -/
theorem rlIntegral_caputo_eq_sub {γ t M : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 < t)
    {ρ ρ' : ℝ → ℂ} (hm : Measurable ρ') (hb : ∀ r, ‖ρ' r‖ ≤ M)
    (hρ : ρ t = ρ 0 + ∫ r in (0:ℝ)..t, ρ' r) :
    rlIntegral γ (fun s => caputo γ ρ' s) t = ρ t - ρ 0 := by
  rw [rlIntegral_caputo hγ0 hγ1 ht hm hb, hρ]; ring

/-! ## 卷积结合律 -/

/-- **卷积结合律（加权半群性）**。 -/
theorem integral_rlIntegral_mul_weight {a δ T C : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (had : 1 ≤ a + δ) (hT : 0 < T) {φ e : ℝ → ℂ} (hφm : Measurable φ)
    (hφ : IntegrableOn φ (Ioc 0 T)) (hem : Measurable e)
    (heb : ∀ s ∈ Icc (0:ℝ) T, ‖e s‖ ≤ C) :
    IntegrableOn (fun s => rlIntegral δ φ s * ((((T - s) ^ (a - 1) : ℝ) : ℂ) * e (T - s)))
        (Ioc 0 T) ∧
    ∫ s in (0:ℝ)..T, rlIntegral δ φ s * ((((T - s) ^ (a - 1) : ℝ) : ℂ) * e (T - s))
      = ∫ r in (0:ℝ)..T, φ r * rlIntegral δ (fun σ => ((σ ^ (a - 1) : ℝ) : ℂ) * e σ) (T - r) := by
  set μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) T) with hμ
  set K : ℝ × ℝ → ℝ := fun p => if p.2 ≤ p.1 then (T - p.1) ^ (a - 1) * (p.1 - p.2) ^ (δ - 1)
    else 0 with hK
  set G : ℝ × ℝ → ℂ := fun p => ((K p : ℝ) : ℂ) * (e (T - p.1) * φ p.2) with hG
  have hKm : Measurable K := by
    apply Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    · fun_prop
    · exact measurable_const
  have hGm : Measurable G := by
    simp only [hG]
    exact (Complex.measurable_ofReal.comp hKm).mul
      ((hem.comp (measurable_const.sub measurable_fst)).mul (hφm.comp measurable_snd))
  have hK0 : ∀ s ∈ Ioc (0:ℝ) T, ∀ r ∈ Ioc (0:ℝ) T, 0 ≤ K (s, r) := by
    intro s hs r _
    simp only [hK]
    split_ifs with h
    · exact mul_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)
        (Real.rpow_nonneg (by linarith) _)
    · exact le_refl 0
  have hne : ∀ᵐ r ∂μ, r ∉ ({T} : Set ℝ) :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton T))
  set B : ℝ := Real.Gamma a * Real.Gamma δ / Real.Gamma (a + δ) with hB
  have hB0 : 0 ≤ B := div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos ha).le
    (Real.Gamma_pos_of_pos hδ).le) (Real.Gamma_pos_of_pos (by linarith)).le
  -- 固定 s 的 r-积分
  have hKs : ∀ s ∈ Ioc (0:ℝ) T, ∫ r, G (s, r) ∂μ
      = ((((T - s) ^ (a - 1) : ℝ) : ℂ) * e (T - s))
        * ∫ r in (0:ℝ)..s, (((s - r) ^ (δ - 1) : ℝ) : ℂ) * φ r := by
    intro s hs
    rw [intervalIntegral.integral_of_le hs.1.le, ← integral_const_mul]
    have eq : ∀ r ∈ Ioc (0:ℝ) T, G (s, r) = (Ioc (0:ℝ) s).indicator
        (fun r => ((((T - s) ^ (a - 1) : ℝ) : ℂ) * e (T - s))
          * ((((s - r) ^ (δ - 1) : ℝ) : ℂ) * φ r)) r := by
      intro r hr
      by_cases h : r ≤ s
      · rw [indicator_of_mem (show r ∈ Ioc (0:ℝ) s from ⟨hr.1, h⟩)]
        simp only [hG, hK, h, ite_true]; push_cast; ring
      · rw [indicator_of_notMem (show r ∉ Ioc (0:ℝ) s from fun hm => h hm.2)]
        simp only [hG, hK, h, ite_false]; simp
    rw [hμ, setIntegral_congr_fun measurableSet_Ioc eq, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_right hs.2)]
  -- 固定 r 的 s-积分
  have hKr : ∀ r ∈ Ioc (0:ℝ) T, ∫ s, G (s, r) ∂μ
      = φ r * ∫ s in r..T, (((T - s) ^ (a - 1) * (s - r) ^ (δ - 1) : ℝ) : ℂ) * e (T - s) := by
    intro r hr
    have eq : ∀ s ∈ Ioc (0:ℝ) T, G (s, r) = (Icc r T).indicator
        (fun s => φ r * ((((T - s) ^ (a - 1) * (s - r) ^ (δ - 1) : ℝ) : ℂ) * e (T - s))) s := by
      intro s hs
      by_cases h : r ≤ s
      · rw [indicator_of_mem (show s ∈ Icc r T from ⟨h, hs.2⟩)]
        simp only [hG, hK, h, ite_true]; push_cast; ring
      · rw [indicator_of_notMem (show s ∉ Icc r T from fun hm => h hm.1)]
        simp only [hG, hK, h, ite_false]; simp
    rw [hμ, setIntegral_congr_fun measurableSet_Ioc eq, setIntegral_indicator measurableSet_Icc,
      show Ioc (0:ℝ) T ∩ Icc r T = Icc r T from inter_eq_right.mpr
        (fun s hs => ⟨by linarith [hr.1, hs.1], hs.2⟩),
      integral_Icc_eq_integral_Ioc, integral_const_mul, ← intervalIntegral.integral_of_le hr.2]
  -- 核关于 s 的积分
  have hKrR : ∀ r ∈ Ioc (0:ℝ) T, r < T → ∫ s, K (s, r) ∂μ = B * (T - r) ^ (a + δ - 1) := by
    intro r hr hrT
    have eq : ∀ s ∈ Ioc (0:ℝ) T, K (s, r)
        = (Icc r T).indicator (fun s => (T - s) ^ (a - 1) * (s - r) ^ (δ - 1)) s := by
      intro s hs
      by_cases h : r ≤ s
      · rw [indicator_of_mem (show s ∈ Icc r T from ⟨h, hs.2⟩)]; simp [hK, h]
      · rw [indicator_of_notMem (show s ∉ Icc r T from fun hm => h hm.1)]; simp [hK, h]
    rw [hμ, setIntegral_congr_fun measurableSet_Ioc eq, setIntegral_indicator measurableSet_Icc,
      show Ioc (0:ℝ) T ∩ Icc r T = Icc r T from inter_eq_right.mpr
        (fun s hs => ⟨by linarith [hr.1, hs.1], hs.2⟩),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrT.le,
      integral_rl_shift ha hδ hrT]
  have hKri : ∀ r ∈ Ioc (0:ℝ) T, r < T → Integrable (fun s => K (s, r)) μ := by
    intro r hr hrT
    have hi := (intervalIntegrable_rl_kernel ha (by linarith : -1 < δ - 1)
      (by linarith : 0 < T - r)).comp_sub_right r
    simp only [zero_add, sub_add_cancel] at hi
    have hi2 : IntegrableOn (fun s => (T - s) ^ (a - 1) * (s - r) ^ (δ - 1)) (Ioc r T) :=
      (hi.1).congr_fun (fun s _ => by
        simp only; rw [show T - r - (s - r) = T - s by ring]) measurableSet_Ioc
    refine ((hi2.integrable_indicator measurableSet_Ioc).mono_measure
      Measure.restrict_le_self).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton r))] with s hs hsr
    by_cases h : r < s
    · rw [indicator_of_mem (show s ∈ Ioc r T from ⟨h, hs.2⟩)]; simp [hK, h.le]
    · rw [indicator_of_notMem (show s ∉ Ioc r T from fun hm => h hm.1)]
      have h' : ¬ r ≤ s := fun h' => h (lt_of_le_of_ne h' (fun e' =>
        hsr (by rw [Set.mem_singleton_iff]; exact e'.symm)))
      simp [hK, h']
  -- 可积性
  have hHm : Measurable (fun p : ℝ × ℝ => K p * ‖φ p.2‖) :=
    hKm.mul (hφm.comp measurable_snd).norm
  have hHint : Integrable (fun p : ℝ × ℝ => K p * ‖φ p.2‖) (μ.prod μ) := by
    rw [integrable_prod_iff' hHm.aestronglyMeasurable]
    constructor
    · filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with r hrt hr
      have hrT : r < T := lt_of_le_of_ne hr.2 (fun h => hrt (by rw [h]; rfl))
      exact (hKri r hr hrT).mul_const _
    · refine (hφ.norm.const_mul (B * T ^ (a + δ - 1))).mono'
        (hHm.norm.stronglyMeasurable.integral_prod_left' (μ := μ)).aestronglyMeasurable ?_
      filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with r hrt hr
      have hrT : r < T := lt_of_le_of_ne hr.2 (fun h => hrt (by rw [h]; rfl))
      have h1 : ∫ s, ‖K (s, r) * ‖φ r‖‖ ∂μ = B * (T - r) ^ (a + δ - 1) * ‖φ r‖ := by
        rw [← hKrR r hr hrT, ← integral_mul_const, hμ]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        exact Real.norm_of_nonneg (mul_nonneg (hK0 s hs r hr) (norm_nonneg _))
      have hpow : (T - r) ^ (a + δ - 1) ≤ T ^ (a + δ - 1) :=
        Real.rpow_le_rpow (by linarith) (by linarith [hr.1]) (by linarith)
      have hnn : 0 ≤ B * (T - r) ^ (a + δ - 1) * ‖φ r‖ :=
        mul_nonneg (mul_nonneg hB0 (Real.rpow_nonneg (by linarith) _)) (norm_nonneg _)
      rw [h1, Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB0) (norm_nonneg _)
  have hGint : Integrable G (μ.prod μ) := by
    refine (hHint.const_mul C).mono' hGm.aestronglyMeasurable ?_
    have hprod : ∀ᵐ p ∂(μ.prod μ), p ∈ Ioc (0:ℝ) T ×ˢ Ioc (0:ℝ) T := by
      rw [hμ, Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
      exact Filter.Eventually.of_forall fun p hp => hp
    filter_upwards [hprod] with p hp
    have hT1 : T - p.1 ∈ Icc (0:ℝ) T := ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
    simp only [hG, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hK0 p.1 hp.1 p.2 hp.2)]
    calc K p * (‖e (T - p.1)‖ * ‖φ p.2‖) ≤ K p * (C * ‖φ p.2‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (heb _ hT1) (norm_nonneg _))
            (hK0 p.1 hp.1 p.2 hp.2)
      _ = C * (K p * ‖φ p.2‖) := by ring
  have hswap := integral_integral_swap (f := fun s r => G (s, r)) hGint
  -- 两边化成二重积分
  have hL : ∀ s ∈ Ioc (0:ℝ) T,
      rlIntegral δ φ s * ((((T - s) ^ (a - 1) : ℝ) : ℂ) * e (T - s))
        = (((Real.Gamma δ)⁻¹ : ℝ) : ℂ) * ∫ r, G (s, r) ∂μ := by
    intro s hs; rw [hKs s hs]; unfold rlIntegral; ring
  have hR : ∀ r ∈ Ioc (0:ℝ) T,
      φ r * rlIntegral δ (fun σ => ((σ ^ (a - 1) : ℝ) : ℂ) * e σ) (T - r)
        = (((Real.Gamma δ)⁻¹ : ℝ) : ℂ) * ∫ s, G (s, r) ∂μ := by
    intro r hr
    rw [hKr r hr]
    unfold rlIntegral
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun σ : ℝ => (((T - r - σ) ^ (δ - 1) : ℝ) : ℂ) * (((σ ^ (a - 1) : ℝ) : ℂ) * e σ))
      (a := r) (b := T) T
    simp only [sub_self] at hsub
    beta_reduce
    rw [← hsub]
    have h2 : ∫ s in r..T, (((T - r - (T - s)) ^ (δ - 1) : ℝ) : ℂ)
          * ((((T - s) ^ (a - 1) : ℝ) : ℂ) * e (T - s))
        = ∫ s in r..T, (((T - s) ^ (a - 1) * (s - r) ^ (δ - 1) : ℝ) : ℂ) * e (T - s) := by
      apply intervalIntegral.integral_congr
      intro s _
      simp only
      rw [show T - r - (T - s) = s - r by ring]; push_cast; ring
    rw [h2]; ring
  refine ⟨?_, ?_⟩
  · have hI : Integrable (fun s => (((Real.Gamma δ)⁻¹ : ℝ) : ℂ) * ∫ r, G (s, r) ∂μ) μ :=
      hGint.integral_prod_left.const_mul _
    exact IntegrableOn.congr_fun (s := Ioc (0:ℝ) T) hI (fun s hs => (hL s hs).symm)
      measurableSet_Ioc
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    setIntegral_congr_fun measurableSet_Ioc hL, setIntegral_congr_fun measurableSet_Ioc hR,
    integral_const_mul, integral_const_mul, ← hμ, hswap]

/-! ## 乘子的分数阶表示 -/

/-- `g_λ(s) = 1 - E_α(-iλ s^α)`。 -/
noncomputable def gML (α lam s : ℝ) : ℂ :=
  1 - mittagLeffler α 1 (-Complex.I * lam * ((s ^ α : ℝ) : ℂ))

/-- `h_{λ,γ}(s) = iλ s^{α+γ-1} E_{α,α+γ}(-iλ s^α)`。 -/
noncomputable def fracKernel (α γ lam s : ℝ) : ℂ :=
  Complex.I * lam * ((s ^ (α + γ - 1) : ℝ) : ℂ)
    * mittagLeffler α (α + γ) (-Complex.I * lam * ((s ^ α : ℝ) : ℂ))

/-- `g_λ(t) = iλ t^α E_{α,α+1}(-iλ t^α)`。 -/
lemma gML_eq {α : ℝ} (hα : 0 < α) (lam t : ℝ) :
    gML α lam t = Complex.I * lam * ((t ^ α : ℝ) : ℂ)
      * mittagLeffler α (α + 1) (-Complex.I * lam * ((t ^ α : ℝ) : ℂ)) := by
  unfold gML
  rw [mittagLeffler_succ hα one_pos, Real.Gamma_one, inv_one, Complex.ofReal_one]
  ring

/-- **`h_{λ,1} = g_λ`**。 -/
theorem fracKernel_one {α : ℝ} (hα : 0 < α) (lam s : ℝ) : fracKernel α 1 lam s = gML α lam s := by
  rw [gML_eq hα]; unfold fracKernel
  rw [show α + 1 - 1 = α by ring]

/-- `I^{1-γ} h_{λ,γ} = g_λ`（t ≥ 0）。 -/
theorem rlIntegral_fracKernel {α γ lam t : ℝ} (hα : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ht : 0 ≤ t) : rlIntegral (1 - γ) (fracKernel α γ lam) t = gML α lam t := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    rw [rlIntegral_zero_time, gML_eq hα, Real.zero_rpow hα.ne']
    simp
  have e : fracKernel α γ lam = fun s => (Complex.I * lam) * (((s ^ (α + γ - 1) : ℝ) : ℂ)
      * mittagLeffler α (α + γ) ((-Complex.I * lam) * ((s ^ α : ℝ) : ℂ))) := by
    funext s; unfold fracKernel; ring
  rw [e, rlIntegral_const_mul, rlIntegral_mittagLeffler hα (by linarith) (by linarith) hpos,
    gML_eq hα, show α + γ + (1 - γ) - 1 = α by ring, show α + γ + (1 - γ) = α + 1 by ring]
  ring

/-- 被积核中的有界因子 `e(σ) = iλ E_{α,α+γ}(-iλσ^α)` 连续。 -/
lemma continuous_fracWeight {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (lam : ℝ) :
    Continuous (fun σ : ℝ => Complex.I * lam
      * mittagLeffler α (α + γ) (-Complex.I * lam * ((σ ^ α : ℝ) : ℂ))) := by
  refine continuous_const.mul ((continuous_mittagLeffler hα (by linarith)).comp ?_)
  exact continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_rpow_const hα.le))

/-- **分数阶分部积分**：
  `∫₀ᵀ ρ'(T-s) g_λ(s) ds = ∫₀ᵀ (∂^γ ρ)(T-s) h_{λ,γ}(s) ds`，ρ' ∈ L¹ 可测，0 < γ < 1。 -/
theorem integral_frac_ibp {α γ T lam : ℝ} (hα : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 < T)
    {ρ' : ℝ → ℂ} (hm : Measurable ρ') (hi : IntegrableOn ρ' (Ioc 0 T)) :
    ∫ s in (0:ℝ)..T, ρ' (T - s) * gML α lam s
      = ∫ s in (0:ℝ)..T, caputo γ ρ' (T - s) * fracKernel α γ lam s := by
  set e : ℝ → ℂ := fun σ => Complex.I * lam
    * mittagLeffler α (α + γ) (-Complex.I * lam * ((σ ^ α : ℝ) : ℂ)) with he
  have hk : ∀ σ, fracKernel α γ lam σ = ((σ ^ (α + γ - 1) : ℝ) : ℂ) * e σ := by
    intro σ; simp only [he]; unfold fracKernel; ring
  have hcont : Continuous e := continuous_fracWeight hα hγ0 lam
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    hcont.continuousOn
  have key := integral_rlIntegral_mul_weight (a := α + γ) (δ := 1 - γ) (C := C)
    (by linarith) (by linarith) (by linarith) hT hm hi hcont.measurable hC |>.2
  have hR : ∫ s in (0:ℝ)..T, caputo γ ρ' (T - s) * fracKernel α γ lam s
      = ∫ s in (0:ℝ)..T, rlIntegral (1 - γ) ρ' s
          * ((((T - s) ^ (α + γ - 1) : ℝ) : ℂ) * e (T - s)) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun s => rlIntegral (1 - γ) ρ' s * ((((T - s) ^ (α + γ - 1) : ℝ) : ℂ) * e (T - s)))
      (a := 0) (b := T) T
    simp only [sub_self, sub_zero, sub_sub_cancel] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [caputo, hk]
  have hL : ∫ s in (0:ℝ)..T, ρ' (T - s) * gML α lam s
      = ∫ r in (0:ℝ)..T, ρ' r
          * rlIntegral (1 - γ) (fun σ => ((σ ^ (α + γ - 1) : ℝ) : ℂ) * e σ) (T - r) := by
    have h := intervalIntegral.integral_comp_sub_left (fun r => ρ' r * gML α lam (T - r))
      (a := 0) (b := T) T
    simp only [sub_self, sub_zero, sub_sub_cancel] at h
    rw [h]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hT.le] at hr
    simp only
    rw [← rlIntegral_fracKernel hα hγ0 hγ1 (by linarith [hr.2] : 0 ≤ T - r)]
    congr 2
    funext σ
    exact hk σ
  rw [hL, hR]
  exact key.symm

/-- **乘子的分数阶表示（模态形式）**：在 `modal_final_time_general` 的条件下，再设 ρ' 可测、0 < γ < 1，则
  `λ y(T) = -(ρ(0) g_λ(T) + ∫₀ᵀ (∂^γ ρ)(T-s) h_{λ,γ}(s) ds) f`。 -/
theorem modal_final_time_frac {α γ T lam My Mρ : ℝ} (hα : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hT : 0 < T) (f : ℂ) {ρ ρ' y : ℝ → ℂ} (hρm : Measurable ρ) (hρb : ∀ r, ‖ρ r‖ ≤ Mρ)
    (hρ'm : Measurable ρ') (hρ' : IntegrableOn ρ' (Ioc 0 T))
    (hρ : ∀ s ∈ Icc (0:ℝ) T, ρ s = ρ 0 + ∫ r in (0:ℝ)..s, ρ' r)
    (hym : Measurable y) (hyb : ∀ s ∈ Icc (0:ℝ) T, ‖y s‖ ≤ My)
    (heq : ∀ s ∈ Icc (0:ℝ) T,
      y s = (-Complex.I * lam) * rlIntegral α y s
        + rlIntegral α (fun r => -Complex.I * (ρ r * f)) s) :
    (lam : ℂ) * y T
      = -(ρ 0 * gML α lam T
          + ∫ s in (0:ℝ)..T, caputo γ ρ' (T - s) * fracKernel α γ lam s) * f := by
  rw [modal_final_time_general hα hT f hρm hρb hρ' hρ hym hyb heq,
    ← integral_frac_ibp hα hγ0 hγ1 hT hρ'm hρ']
  rfl

/-- **`Re h_{λ,γ}` 的公式**：s > 0 时
  `Re h_{λ,γ}(s) = λ² s^{2α+γ-1} E_{2α,2α+γ}(-λ² s^{2α})`（右边的 E 是实级数）。 -/
theorem re_fracKernel {α γ lam s : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hs : 0 < s) :
    (fracKernel α γ lam s).re
      = lam ^ 2 * s ^ (2 * α + γ - 1)
        * ∑' n : ℕ, (-(lam ^ 2 * s ^ (2 * α))) ^ n / Real.Gamma (2 * α * n + (2 * α + γ)) := by
  set x : ℝ := lam * s ^ α with hx
  have harg : -Complex.I * lam * ((s ^ α : ℝ) : ℂ) = -(Complex.I * (x : ℂ)) := by
    simp only [hx]; push_cast; ring
  have hsq : (-(Complex.I * (x : ℂ))) ^ 2 = ((-(lam ^ 2 * s ^ (2 * α)) : ℝ) : ℂ) := by
    rw [neg_sq, mul_pow, Complex.I_sq]
    have : x ^ 2 = lam ^ 2 * s ^ (2 * α) := by
      rw [hx, mul_pow, ← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs.le,
        show α * ((2:ℕ):ℝ) = 2 * α by push_cast; ring]
    rw [← Complex.ofReal_pow, this]; push_cast; ring
  unfold fracKernel
  rw [harg, mittagLeffler_even_odd hα (by linarith), hsq, mittagLeffler_ofReal,
    mittagLeffler_ofReal, show α + (α + γ) = 2 * α + γ by ring]
  set A : ℝ := ∑' n : ℕ, (-(lam ^ 2 * s ^ (2 * α))) ^ n / Real.Gamma (2 * α * n + (α + γ))
  set B : ℝ := ∑' n : ℕ, (-(lam ^ 2 * s ^ (2 * α))) ^ n / Real.Gamma (2 * α * n + (2 * α + γ))
  have hre : (Complex.I * (lam : ℂ) * ((s ^ (α + γ - 1) : ℝ) : ℂ)
      * ((A : ℂ) + -(Complex.I * (x : ℂ)) * (B : ℂ))).re
      = lam * s ^ (α + γ - 1) * x * B := by
    simp only [Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.mul_im, Complex.add_im,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre, hx]
  have hp : s ^ (α + γ - 1) * s ^ α = s ^ (2 * α + γ - 1) := by
    rw [← Real.rpow_add hs]; ring_nf
  calc lam * s ^ (α + γ - 1) * (lam * s ^ α) * B
      = lam ^ 2 * (s ^ (α + γ - 1) * s ^ α) * B := by ring
    _ = _ := by rw [hp]

/-- `s ↦ (∂^γ ρ)(T-s) h_{λ,γ}(s)` 在 [0,T] 上可积（ρ' ∈ L¹ 可测，0 < γ < 1）。 -/
theorem intervalIntegrable_caputo_mul_fracKernel {α γ T lam : ℝ} (hα : 0 < α) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hT : 0 < T) {ρ' : ℝ → ℂ} (hm : Measurable ρ') (hi : IntegrableOn ρ' (Ioc 0 T)) :
    IntervalIntegrable (fun s => caputo γ ρ' (T - s) * fracKernel α γ lam s) volume 0 T := by
  set e : ℝ → ℂ := fun σ => Complex.I * lam
    * mittagLeffler α (α + γ) (-Complex.I * lam * ((σ ^ α : ℝ) : ℂ)) with he
  have hk : ∀ σ, fracKernel α γ lam σ = ((σ ^ (α + γ - 1) : ℝ) : ℂ) * e σ := by
    intro σ; simp only [he]; unfold fracKernel; ring
  have hcont : Continuous e := continuous_fracWeight hα hγ0 lam
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    hcont.continuousOn
  have key := integral_rlIntegral_mul_weight (a := α + γ) (δ := 1 - γ) (C := C)
    (by linarith) (by linarith) (by linarith) hT hm hi hcont.measurable hC |>.1
  have h1 : IntervalIntegrable (fun s => rlIntegral (1 - γ) ρ' s
      * ((((T - s) ^ (α + γ - 1) : ℝ) : ℂ) * e (T - s))) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr key
  have h2 := h1.comp_sub_left T
  simp only [sub_self, sub_zero, sub_sub_cancel] at h2
  have e2 : (fun s => caputo γ ρ' (T - s) * fracKernel α γ lam s)
      = fun x => rlIntegral (1 - γ) ρ' (T - x) * (((x ^ (α + γ - 1) : ℝ) : ℂ) * e x) := by
    funext s; simp only [caputo, hk]
  rw [e2]
  exact h2.symm

end InverseProblemsLean.Fractional
