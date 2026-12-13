import InverseProblemsLean.HerglotzWiechert
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# The Herglotz–Wiechert formula in the ray-parameter form

`log(1/r_*) = (1/π) ∫_0^{ϑ_*} arcosh(p(ϑ)/p_*) dϑ`, where `ϑ ↦ p(ϑ)` is the ray parameter as a
function of the opening angle (the inverse of `Θ`), `p_* = p(ϑ_*) = η(r_*)`.
-/

open Real Set MeasureTheory

namespace InverseProblemsLean.HW

/-- `∫_{p_*}^x dq/√(q² - p_*²) = arcosh(x/p_*)` -/
theorem lintegral_arcosh {ps x : ℝ} (hps : 0 < ps) (hx : ps ≤ x) :
    ∫⁻ q in Ioo ps x, ENNReal.ofReal (1 / √(q ^ 2 - ps ^ 2)) = ENNReal.ofReal (arcosh (x / ps)) := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp [div_self hps.ne', arcosh_zero]
  have hF : ContinuousOn (fun q => arcosh (q / ps)) (Icc ps x) := by
    refine continuousOn_arcosh.comp (continuousOn_id.div_const ps) fun q hq => ?_
    simp only [mem_Ici, id]; rw [le_div_iff₀ hps]; linarith [hq.1]
  have hd : ∀ q ∈ Ioo ps x, HasDerivAt (fun q => arcosh (q / ps)) (1 / √(q ^ 2 - ps ^ 2)) q := by
    intro q hq
    have h1 : 1 < q / ps := by rw [lt_div_iff₀ hps]; linarith [hq.1]
    have := (hasDerivAt_arcosh (mem_Ioi.2 h1)).comp q ((hasDerivAt_id q).div_const ps)
    refine this.congr_deriv ?_
    have hq0 : 0 < q := hps.trans hq.1
    have e : √((q / ps) ^ 2 - 1) = √(q ^ 2 - ps ^ 2) / ps := by
      rw [show (q / ps) ^ 2 - 1 = (q ^ 2 - ps ^ 2) / ps ^ 2 by field_simp, sqrt_div' _ (sq_nonneg _),
        sqrt_sq hps.le]
    rw [e]
    have : 0 < √(q ^ 2 - ps ^ 2) := sqrt_pos.2 (by nlinarith [hq.1])
    field_simp
  have hpos : ∀ q ∈ Ioo ps x, 0 ≤ 1 / √(q ^ 2 - ps ^ 2) := fun q _ => by positivity
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hF hd hpos
  rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc fun q hq => by positivity),
    ← intervalIntegral.integral_of_le h.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le hF hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).2 hint)]
  simp [div_self hps.ne', arcosh_zero]

variable {η : ℝ → ℝ} (hηc : Continuous η) (hηm : StrictMonoOn η (Icc 0 1)) (hη0 : η 0 = 0)
  (hη1 : η 1 = 1)
include hηc hηm hη0 hη1

/-- **Herglotz–Wiechert** in the ray-parameter form: if `p(ϑ)` is the inverse of the angle
function, i.e. for `ϑ ∈ (0, ϑ_*)` and `q ∈ (p_*, 1)`, `q < p(ϑ) ⟺ ϑ < Θ(q)`, with
`p_* ≤ p(ϑ) ≤ 1` and `Θ(q) ≤ ϑ_*`, then `∫_0^{ϑ_*} arcosh(p(ϑ)/p_*) dϑ = π log(1/r_*)`. -/
theorem hw_theta {rs θs : ℝ} (hrs : rs ∈ Ioo (0:ℝ) 1) {pθ : ℝ → ℝ} (hpm : Measurable pθ)
    (hpr : ∀ θ ∈ Ioo 0 θs, η rs ≤ pθ θ ∧ pθ θ ≤ 1)
    (hfin : ∀ q ∈ Ioo (η rs) 1, Theta η q ≠ ⊤ ∧ (Theta η q).toReal ≤ θs)
    (hinv : ∀ θ ∈ Ioo 0 θs, ∀ q ∈ Ioo (η rs) 1, q < pθ θ ↔ θ < (Theta η q).toReal) :
    ∫⁻ θ in Ioo 0 θs, ENNReal.ofReal (arcosh (pθ θ / η rs)) =
      ENNReal.ofReal (π * Real.log (1 / rs)) := by
  set ps := η rs with hps_def
  have hps0 : 0 < ps := by
    rw [hps_def, ← hη0]; exact hηm ⟨le_rfl, zero_le_one⟩ ⟨hrs.1.le, hrs.2.le⟩ hrs.1
  set c : ℝ → ENNReal := fun q => ENNReal.ofReal (1 / √(q ^ 2 - ps ^ 2)) with hc
  have hcm : Measurable c := by rw [hc]; fun_prop
  set R : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 < θs ∧ ps < z.2 ∧ z.2 < pθ z.1} with hR
  have hRm : MeasurableSet R := by
    rw [hR]; simp only [Set.setOf_and]
    refine (measurableSet_lt (f := fun _ : ℝ × ℝ => (0:ℝ)) measurable_const measurable_fst).inter ?_
    refine (measurableSet_lt (g := fun _ : ℝ × ℝ => θs) measurable_fst measurable_const).inter ?_
    refine (measurableSet_lt (f := fun _ : ℝ × ℝ => ps) measurable_const measurable_snd).inter ?_
    exact measurableSet_lt measurable_snd (hpm.comp measurable_fst)
  set G : ℝ → ℝ → ENNReal := fun θ q => R.indicator (fun z => c z.2) (θ, q) with hG
  have ha : ∫⁻ θ in Ioo 0 θs, ENNReal.ofReal (arcosh (pθ θ / ps)) = ∫⁻ θ, ∫⁻ q, G θ q := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun θ => ?_
    by_cases hθ : θ ∈ Ioo 0 θs
    · rw [indicator_of_mem hθ, ← lintegral_arcosh hps0 (hpr θ hθ).1,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun q => ?_
      by_cases hq : q ∈ Ioo ps (pθ θ)
      · have hmem : (θ, q) ∈ R := ⟨hθ.1, hθ.2, hq.1, hq.2⟩
        simp only [G, indicator_of_mem hmem, indicator_of_mem hq, c]
      · have hmem : (θ, q) ∉ R := fun h => hq ⟨h.2.2.1, h.2.2.2⟩
        simp only [G, indicator_of_notMem hmem, indicator_of_notMem hq]
    · rw [indicator_of_notMem hθ]; symm
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun q => ?_)
      have hmem : (θ, q) ∉ R := fun h => hθ ⟨h.1, h.2.1⟩
      simp only [G, indicator_of_notMem hmem, Pi.zero_apply]
  have hb : ∫⁻ θ, ∫⁻ q, G θ q = ∫⁻ q, ∫⁻ θ, G θ q :=
    lintegral_lintegral_swap (((hcm.comp measurable_snd).indicator hRm).aemeasurable)
  have hcq : ∀ q, ∫⁻ θ, G θ q = (Ioo ps 1).indicator (fun q => Theta η q * c q) q := by
    intro q
    by_cases hq : q ∈ Ioo ps 1
    · rw [indicator_of_mem hq]
      obtain ⟨hT, hTle⟩ := hfin q hq
      have e : ∀ θ, G θ q = (Ioo 0 (Theta η q).toReal).indicator (fun _ => c q) θ := by
        intro θ
        by_cases hθ : θ ∈ Ioo 0 (Theta η q).toReal
        · have hθ' : θ ∈ Ioo 0 θs := ⟨hθ.1, hθ.2.trans_le hTle⟩
          have hmem : (θ, q) ∈ R := ⟨hθ.1, hθ'.2, hq.1, (hinv θ hθ' q hq).2 hθ.2⟩
          simp only [G, indicator_of_mem hmem, indicator_of_mem hθ]
        · have hmem : (θ, q) ∉ R := by
            rintro ⟨h1, h2, h3, h4⟩
            exact hθ ⟨h1, (hinv θ ⟨h1, h2⟩ q hq).1 h4⟩
          simp only [G, indicator_of_notMem hmem, indicator_of_notMem hθ]
      simp_rw [e]
      rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, sub_zero,
        ENNReal.ofReal_toReal hT, mul_comm]
    · rw [indicator_of_notMem hq]
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun θ => ?_)
      have hmem : (θ, q) ∉ R := by
        rintro ⟨h1, h2, h3, h4⟩
        exact hq ⟨h3, h4.trans_le (hpr θ ⟨h1, h2⟩).2⟩
      simp only [G, indicator_of_notMem hmem, Pi.zero_apply]
  rw [ha, hb]
  simp_rw [hcq]
  rw [lintegral_indicator measurableSet_Ioo]
  exact hw_p hηc hηm hη0 hη1 hrs

end InverseProblemsLean.HW
