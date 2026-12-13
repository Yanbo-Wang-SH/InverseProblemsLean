import InverseProblemsLean.Hankel.Pollard
import InverseProblemsLean.Fractional.MLRelaxation
import InverseProblemsLean.Fractional.MLSpecial
import InverseProblemsLean.Fractional.MittagLefflerDeriv

/-! # Positivity of `E_{a,c}(-t)` for `0 < a ≤ 1`, `c > a`

* `s^{a-1} E_{a,a}(-s^a) = -(d/ds) E_a(-s^a) > 0` (Pollard's representation);
* `t^{c-1} E_{a,c}(-t^a) = I^{c-a}[s^{a-1}E_{a,a}(-s^a)](t) > 0` (Riemann–Liouville integral).

In particular `E_{2α,2α+γ}(-t) > 0` when `2α ≤ 1` (Popov–Sedletskii). -/

open Complex MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Hankel

open InverseProblemsLean.Fractional

variable {β : ℝ}

/-- The real Mittag-Leffler series `Σ rⁿ/Γ(an+b)`. -/
noncomputable def ER (a b r : ℝ) : ℝ := ∑' n : ℕ, r ^ n / Real.Gamma (a * n + b)

lemma ML_ofReal_ER (a b r : ℝ) : mittagLeffler a b (r : ℂ) = (ER a b r : ℂ) :=
  mittagLeffler_ofReal a b r

lemma FLderiv_neg (hβ : 0 < β) (hβ1 : β < 1) {τ : ℝ} (hτ : 0 < τ) :
    (∫ s in Ioi (0:ℝ), -s * Real.exp (-(s * τ)) * Kp β s) < 0 := by
  have hpos : 0 < ∫ s in Ioi (0:ℝ), s * Real.exp (-(s * τ)) * Kp β s := by
    set C := Real.sin (β * Real.pi) / Real.pi / (1 - |Real.cos (β * Real.pi)|)
    have hk := kcos_lt hβ hβ1
    have hint : IntegrableOn (fun s => s * Real.exp (-(s * τ)) * Kp β s) (Ioi 0) := by
      refine ((InverseProblemsLean.Fractional.integrableOn_rpow_mul_exp_neg (q := β) (by linarith)
        hτ).const_mul C).mono'
        (((by fun_prop : Measurable fun s : ℝ => s * Real.exp (-(s * τ))).mul
          measurable_Kp).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
      have hs0 : (0:ℝ) < s := hs
      rw [Real.norm_of_nonneg (by have := Kp_nonneg hβ hβ1 hs0; positivity)]
      have h3 : s * s ^ (β - 1) = s ^ β := by
        rw [Real.rpow_sub_one hs0.ne']; field_simp
      calc s * Real.exp (-(s * τ)) * Kp β s ≤ s * Real.exp (-(s * τ)) * (C * s ^ (β - 1)) :=
            mul_le_mul_of_nonneg_left (Kp_le hβ hβ1 hs0) (by positivity)
        _ = C * (s ^ β * Real.exp (-(τ * s))) := by rw [← h3, mul_comm s τ]; ring
    rw [integral_pos_iff_support_of_nonneg_ae _ hint]
    · rw [Measure.restrict_apply' measurableSet_Ioi]
      have : Function.support (fun s => s * Real.exp (-(s * τ)) * Kp β s) ∩ Ioi 0 = Ioi 0 := by
        ext s
        simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
        constructor
        · exact fun h => h.2
        · intro hs; exact ⟨(by have := Kp_nonneg hβ hβ1 hs; positivity), hs⟩
      rw [this, Real.volume_Ioi]; exact ENNReal.zero_lt_top
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
        have hs0 : (0:ℝ) < s := hs
        have := Kp_nonneg hβ hβ1 hs0
        show (0:ℝ) ≤ s * Real.exp (-(s * τ)) * Kp β s
        positivity
  have : (∫ s in Ioi (0:ℝ), -s * Real.exp (-(s * τ)) * Kp β s) =
      -∫ s in Ioi (0:ℝ), s * Real.exp (-(s * τ)) * Kp β s := by
    rw [← MeasureTheory.integral_neg]; congr 1; funext s; ring
  rw [this]; linarith

/-- `s^{a-1} E_{a,a}(-s^a) > 0` for `0 < a ≤ 1`, `s > 0`. -/
theorem pos_ER_aa {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {s : ℝ} (hs : 0 < s) :
    0 < s ^ (a - 1) * ER a a (-(s ^ a)) := by
  rcases ha1.lt_or_eq with ha1 | rfl
  · have h1 := hasDerivAt_mittagLeffler_rpow ha (-1) hs
    have h2 := (hasDerivAt_FL ha ha1 hs).ofReal_comp
    have heq : (fun s' : ℝ => mittagLeffler a 1 (-1 * ((s' ^ a : ℝ) : ℂ))) =ᶠ[𝓝 s]
        fun s' => ((FL a s' : ℝ) : ℂ) := by
      filter_upwards [lt_mem_nhds hs] with s' hs'
      have := pollard ha ha1 hs'
      rw [neg_one_mul, this]; rfl
    have hu := h1.unique (h2.congr_of_eventuallyEq heq)
    rw [show (-1 : ℂ) * ((s ^ a : ℝ) : ℂ) = ((-(s ^ a) : ℝ) : ℂ) by push_cast; ring,
      ML_ofReal_ER] at hu
    have hneg := FLderiv_neg ha ha1 hs
    have : s ^ (a - 1) * ER a a (-(s ^ a)) =
        -∫ σ in Ioi (0:ℝ), -σ * Real.exp (-(σ * s)) * Kp a σ := by
      have h3 : ((-(s ^ (a - 1) * ER a a (-(s ^ a))) : ℝ) : ℂ) =
          ((∫ σ in Ioi (0:ℝ), -σ * Real.exp (-(σ * s)) * Kp a σ : ℝ) : ℂ) := by
        rw [← hu]; push_cast; ring
      have := ofReal_injective h3
      linarith
    rw [this]; linarith
  · rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
    have h := ML_ofReal_ER 1 1 (-s)
    rw [mittagLeffler_one_one, ← ofReal_exp] at h
    have := ofReal_injective h
    rw [← this]; exact Real.exp_pos _

lemma continuous_ER (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Continuous (ER a b) := by
  have : ER a b = fun r : ℝ => (mittagLeffler a b (r : ℂ)).re := by
    funext r; rw [ML_ofReal_ER, ofReal_re]
  rw [this]
  exact continuous_re.comp ((continuous_mittagLeffler ha hb).comp continuous_ofReal)

/-- **`E_{a,a+γ}(-t^a) > 0`** for `0 < a ≤ 1`, `γ > 0`, `t > 0`. -/
theorem pos_ER_shift {a γ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hγ : 0 < γ) {t : ℝ} (ht : 0 < t) :
    0 < ER a (a + γ) (-(t ^ a)) := by
  have hrl := rlIntegral_mittagLeffler (α := a) (β := a) ha ha hγ ht (-1)
  set w : ℝ → ℝ := fun s => ER a a (-(s ^ a))
  have hw : Continuous w :=
    (continuous_ER a a ha ha).comp (Real.continuous_rpow_const ha.le).neg
  set h : ℝ → ℝ := fun s => (t - s) ^ (γ - 1) * s ^ (a - 1) * w s
  have hfun : ∀ s : ℝ, (((t - s) ^ (γ - 1) : ℝ) : ℂ) * (((s ^ (a - 1) : ℝ) : ℂ) *
      mittagLeffler a a (-1 * ((s ^ a : ℝ) : ℂ))) = ((h s : ℝ) : ℂ) := fun s => by
    rw [show (-1 : ℂ) * ((s ^ a : ℝ) : ℂ) = ((-(s ^ a) : ℝ) : ℂ) by push_cast; ring, ML_ofReal_ER]
    simp only [h, w]; push_cast; ring
  unfold rlIntegral at hrl
  simp_rw [hfun] at hrl
  rw [intervalIntegral.integral_ofReal,
    show (-1 : ℂ) * ((t ^ a : ℝ) : ℂ) = ((-(t ^ a) : ℝ) : ℂ) by push_cast; ring, ML_ofReal_ER,
    ← ofReal_mul, ← ofReal_mul] at hrl
  have hrl' := ofReal_injective hrl
  have hint : IntervalIntegrable h volume 0 t := by
    have hk := intervalIntegrable_rl_kernel (p := a - 1) hγ (by linarith) ht
    exact hk.mul_continuousOn hw.continuousOn
  have hpos : 0 < ∫ s in (0:ℝ)..t, h s := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hint (fun s hs => ?_) ht
    have h1 : 0 < (t - s) ^ (γ - 1) := Real.rpow_pos_of_pos (by linarith [hs.2]) _
    have h2 := pos_ER_aa ha ha1 hs.1
    simp only [h, w]
    rw [mul_assoc]; exact mul_pos h1 h2
  have hG : 0 < (Real.Gamma γ)⁻¹ := inv_pos.2 (Real.Gamma_pos_of_pos hγ)
  have htp : 0 < t ^ (a + γ - 1) := Real.rpow_pos_of_pos ht _
  have := mul_pos hG hpos
  rw [hrl'] at this
  exact pos_of_mul_pos_right this htp.le

/-- **The Popov–Sedletskii input for `2α ≤ 1`**: `Σ (-t)ⁿ/Γ(2αn + 2α+γ) > 0` for `t > 0`. -/
theorem popov_sedletskii_small {α γ : ℝ} (hα : 0 < α) (hα2 : α ≤ 1 / 2) (hγ : 0 < γ) :
    ∀ t : ℝ, 0 < t → 0 < ∑' n : ℕ, (-t) ^ n / Real.Gamma (2 * α * n + (2 * α + γ)) := by
  intro t ht
  have ha : 0 < 2 * α := by linarith
  have h := pos_ER_shift ha (by linarith) hγ (Real.rpow_pos_of_pos ht (1 / (2 * α)))
  rw [← Real.rpow_mul ht.le, one_div_mul_cancel ha.ne', Real.rpow_one] at h
  exact h

end InverseProblemsLean.Hankel
