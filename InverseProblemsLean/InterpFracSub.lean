import InverseProblemsLean.InterpFrac

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace InverseProblemsLean.InterpFrac

/-! ### subadditivity of the seminorm -/

lemma kernel_meas {g : ℝ → ℝ} (hg : Continuous g) (σ : ℝ) :
    Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((g p.1 - g p.2) ^ 2 / |p.1 - p.2| ^ (1 + 2 * σ)) := by
  apply Measurable.ennreal_ofReal
  exact (((hg.measurable.comp measurable_fst).sub (hg.measurable.comp measurable_snd)).pow_const 2).div
    ((continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.pow_const _)


/-- `[g - h]²_σ ≤ 2[g]²_σ + 2[h]²_σ` -/
lemma Sem_sub_le (σ : ℝ) {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) (a b : ℝ) :
    Sem σ (fun x => g x - h x) a b ≤ 2 * Sem σ g a b + 2 * Sem σ h a b := by
  have mi : ∀ {f : ℝ → ℝ}, Continuous f → Measurable fun x => ∫⁻ y in Ioc a b,
      ENNReal.ofReal ((f x - f y) ^ 2 / |x - y| ^ (1 + 2 * σ)) := fun hf => by
    have := (kernel_meas hf σ).lintegral_prod_right' (ν := volume.restrict (Ioc a b))
    exact this
  have my : ∀ {f : ℝ → ℝ}, Continuous f → ∀ x, Measurable fun y =>
      ENNReal.ofReal ((f x - f y) ^ 2 / |x - y| ^ (1 + 2 * σ)) := fun hf x => by
    exact (((measurable_const.sub hf.measurable).pow_const 2).div
      ((continuous_abs.comp (continuous_const.sub continuous_id)).measurable.pow_const _)).ennreal_ofReal
  have pt : ∀ x y, ENNReal.ofReal ((g x - h x - (g y - h y)) ^ 2 / |x - y| ^ (1 + 2 * σ)) ≤
      2 * ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ)) +
        2 * ENNReal.ofReal ((h x - h y) ^ 2 / |x - y| ^ (1 + 2 * σ)) := by
    intro x y
    have hd : 0 ≤ |x - y| ^ (1 + 2 * σ) := Real.rpow_nonneg (abs_nonneg _) _
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ hd
    have e : g x - h x - (g y - h y) = (g x - g y) - (h x - h y) := by ring
    rw [e]
    have := sq_nonneg ((g x - g y) + (h x - h y))
    have e2 : ((g x - g y) - (h x - h y)) ^ 2 + ((g x - g y) + (h x - h y)) ^ 2 =
      2 * (g x - g y) ^ 2 + 2 * (h x - h y) ^ 2 := by ring
    linarith
  unfold Sem
  calc ∫⁻ x in Ioc a b, ∫⁻ y in Ioc a b,
        ENNReal.ofReal ((g x - h x - (g y - h y)) ^ 2 / |x - y| ^ (1 + 2 * σ))
      ≤ ∫⁻ x in Ioc a b, ((2 * ∫⁻ y in Ioc a b, ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ))) +
          2 * ∫⁻ y in Ioc a b, ENNReal.ofReal ((h x - h y) ^ 2 / |x - y| ^ (1 + 2 * σ))) := by
        refine lintegral_mono fun x => ?_
        refine (lintegral_mono fun y => pt x y).trans (le_of_eq ?_)
        rw [lintegral_add_left ((my hg x).const_mul 2), lintegral_const_mul _ (my hg x),
          lintegral_const_mul _ (my hh x)]
    _ = _ := by
        rw [lintegral_add_left ((mi hg).const_mul 2), lintegral_const_mul _ (mi hg),
          lintegral_const_mul _ (mi hh)]

end InverseProblemsLean.InterpFrac
