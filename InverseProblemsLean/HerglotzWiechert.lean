import InverseProblemsLean.AbelKey
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Herglotz–Wiechert formula

A radial medium on the unit ball, `η(r) = r n(r)`, continuous, strictly increasing on `[0,1]`,
`η(0) = 0`, `η(1) = 1` (so `n = 1` at the boundary; `(rn)' > 0` is Herglotz's condition).  A ray
with parameter `p ∈ (0,1)` turns at the radius `r_p` with `η(r_p) = p`, and its angular length is
`Θ(p) = 2 ∫_{r_p}^1 p dr / (r √(η(r)² - p²))`.

**Herglotz–Wiechert** (p-form): for `r_* ∈ (0,1)`, `p_* = η(r_*)`,
`(1/π) ∫_{p_*}^1 Θ(p) dp / √(p² - p_*²) = log(1/r_*)`.
All integrals are Lebesgue integrals of nonnegative functions (`lintegral`), so no integrability
or differentiability of `η` is needed.  The proof is Tonelli plus the Abel kernel integral.
-/

open Real Set MeasureTheory

namespace InverseProblemsLean.HW

/-- the angular length of the ray with parameter `p` -/
noncomputable def Theta (η : ℝ → ℝ) (p : ℝ) : ENNReal :=
  ∫⁻ r in {r | r ∈ Ioo (0:ℝ) 1 ∧ p < η r}, ENNReal.ofReal (2 * p / (r * √(η r ^ 2 - p ^ 2)))

variable {η : ℝ → ℝ} (hηc : Continuous η) (hηm : StrictMonoOn η (Icc 0 1)) (hη0 : η 0 = 0)
  (hη1 : η 1 = 1)
include hηc hηm hη0 hη1

lemma meas_S (p : ℝ) : MeasurableSet {r | r ∈ Ioo (0:ℝ) 1 ∧ p < η r} :=
  measurableSet_Ioo.inter (measurableSet_lt measurable_const hηc.measurable)

/-- **Herglotz–Wiechert, p-form** -/
theorem hw_p {rs : ℝ} (hrs : rs ∈ Ioo (0:ℝ) 1) :
    ∫⁻ p in Ioo (η rs) 1, Theta η p * ENNReal.ofReal (1 / √(p ^ 2 - η rs ^ 2)) =
      ENNReal.ofReal (π * Real.log (1 / rs)) := by
  set ps := η rs with hps_def
  have hps0 : 0 < ps := by
    rw [← hη0]; exact hηm ⟨le_rfl, zero_le_one⟩ ⟨hrs.1.le, hrs.2.le⟩ hrs.1
  have hps1 : ps < 1 := by
    rw [← hη1]; exact hηm ⟨hrs.1.le, hrs.2.le⟩ ⟨zero_le_one, le_rfl⟩ hrs.2
  -- the region
  set R : Set (ℝ × ℝ) := {q | ps < q.1 ∧ q.1 < 1 ∧ 0 < q.2 ∧ q.2 < 1 ∧ q.1 < η q.2} with hR
  have hRm : MeasurableSet R := by
    have hm := hηc.measurable
    rw [hR]; simp only [Set.setOf_and]
    refine (measurableSet_lt (f := fun _ : ℝ × ℝ => ps) measurable_const measurable_fst).inter ?_
    refine (measurableSet_lt (g := fun _ : ℝ × ℝ => (1:ℝ)) measurable_fst measurable_const).inter ?_
    refine (measurableSet_lt (f := fun _ : ℝ × ℝ => (0:ℝ)) measurable_const measurable_snd).inter ?_
    exact (measurableSet_lt (g := fun _ : ℝ × ℝ => (1:ℝ)) measurable_snd measurable_const).inter
      (measurableSet_lt measurable_fst (hm.comp measurable_snd))
  set g : ℝ × ℝ → ENNReal := fun q => ENNReal.ofReal (2 / q.2 * Abel.ker ps (η q.2) q.1) with hg
  have hgm : Measurable g := by
    have hm := hηc.measurable
    unfold Abel.ker at hg
    rw [hg]
    fun_prop
  set G : ℝ → ℝ → ENNReal := fun p r => R.indicator g (p, r) with hG
  -- step (a)
  have ha : ∫⁻ p in Ioo ps 1, Theta η p * ENNReal.ofReal (1 / √(p ^ 2 - ps ^ 2)) =
      ∫⁻ p, ∫⁻ r, G p r := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ Ioo ps 1
    · rw [indicator_of_mem hp, Theta, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator (meas_S hηc hηm hη0 hη1 p)]
      refine lintegral_congr fun r => ?_
      by_cases hr : r ∈ {r | r ∈ Ioo (0:ℝ) 1 ∧ p < η r}
      · have hmem : (p, r) ∈ R := ⟨hp.1, hp.2, hr.1.1, hr.1.2, hr.2⟩
        simp only [G, indicator_of_mem hmem, indicator_of_mem hr, g]
        have h1 : 0 < η r ^ 2 - p ^ 2 := by nlinarith [hr.2, hp.1]
        have h2 : 0 < p ^ 2 - ps ^ 2 := by nlinarith [hp.1]
        have hr0 := hr.1.1
        have hpp : 0 < p := hps0.trans hp.1
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold Abel.ker
        field_simp
      · have hmem : (p, r) ∉ R := fun h => hr ⟨⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩
        simp only [G, indicator_of_notMem hmem, indicator_of_notMem hr, zero_mul]
    · rw [indicator_of_notMem hp]
      symm
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun r => ?_)
      have hmem : (p, r) ∉ R := fun h => hp ⟨h.1, h.2.1⟩
      simp only [G, indicator_of_notMem hmem, Pi.zero_apply]
  -- step (b): swap
  have hb : ∫⁻ p, ∫⁻ r, G p r = ∫⁻ r, ∫⁻ p, G p r :=
    lintegral_lintegral_swap ((hgm.indicator hRm).aemeasurable)
  -- step (c): the inner integral
  have hc : ∀ r, ∫⁻ p, G p r = (Ioo rs 1).indicator (fun r => ENNReal.ofReal (π / r)) r := by
    intro r
    by_cases hr : r ∈ Ioo rs 1
    · rw [indicator_of_mem hr]
      have hr0 : 0 < r := hrs.1.trans hr.1
      have hηr : ps < η r := hηm ⟨hrs.1.le, hrs.2.le⟩ ⟨hr0.le, hr.2.le⟩ hr.1
      have hηr1 : η r < 1 := by
        rw [← hη1]; exact hηm ⟨hr0.le, hr.2.le⟩ ⟨zero_le_one, le_rfl⟩ hr.2
      have e : ∀ p, G p r = (Ioo ps (η r)).indicator
          (fun p => ENNReal.ofReal (2 / r) * ENNReal.ofReal (Abel.ker ps (η r) p)) p := by
        intro p
        by_cases hp : p ∈ Ioo ps (η r)
        · have hmem : (p, r) ∈ R := ⟨hp.1, hp.2.trans hηr1, hr0, hr.2, hp.2⟩
          simp only [G, indicator_of_mem hmem, indicator_of_mem hp, g]
          rw [ENNReal.ofReal_mul (by positivity)]
        · have hmem : (p, r) ∉ R := fun h => hp ⟨h.1, h.2.2.2.2⟩
          simp only [G, indicator_of_notMem hmem, indicator_of_notMem hp]
      simp_rw [e]
      rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        Abel.lintegral_ker hps0.le hηr, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    · rw [indicator_of_notMem hr]
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun p => ?_)
      have hmem : (p, r) ∉ R := by
        rintro ⟨h1, -, h3, h4, h5⟩
        apply hr
        refine ⟨?_, h4⟩
        by_contra hle; push_neg at hle
        have : η r ≤ ps := hηm.monotoneOn ⟨h3.le, h4.le⟩ ⟨hrs.1.le, hrs.2.le⟩ hle
        linarith
      simp only [G, indicator_of_notMem hmem, Pi.zero_apply]
  -- step (d)
  rw [ha, hb]
  simp_rw [hc]
  rw [lintegral_indicator measurableSet_Ioo]
  have hint : IntegrableOn (fun r : ℝ => π / r) (Ioc rs 1) := by
    have : ContinuousOn (fun r : ℝ => π / r) (Icc rs 1) :=
      continuousOn_const.div continuousOn_id fun r hr => (hrs.1.trans_le hr.1).ne'
    exact (this.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => (div_pos pi_pos (hrs.1.trans hr.1)).le),
    ← intervalIntegral.integral_of_le hrs.2.le]
  congr 1
  simp_rw [div_eq_mul_inv π]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hrs.1 one_pos]

end InverseProblemsLean.HW
