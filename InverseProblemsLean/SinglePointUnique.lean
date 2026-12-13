/-
  单点观测唯一性：
  若 Re a_n > 0、a_n 两两不同、|a_n| → ∞（且 |a_n| ≥ 1）、Σ|b_n| < ∞，并且
      Σ_n b_n E_α(-a_n t^α) = θ     对一切 t > 0，
  则所有 b_n = 0 且 θ = 0。
  证明：取 Laplace 变换（逐项积分，|E_α| ≤ 1）得 Σ b_n s^{α-1}/(s^α + a_n) = θ/s，
  令 r = s^α 得 θ/r = Σ b_n/(r + a_n)（r > 0），再用部分分式唯一性（正实轴版本）。
-/
import InverseProblemsLean.Fractional.MLLaplaceExt
import InverseProblemsLean.PartialFraction
import InverseProblemsLean.Fractional.MLLaplaceSector

open Complex MeasureTheory Set Filter Topology

namespace InverseProblemsLean.SinglePoint

open InverseProblemsLean.Fractional (mittagLeffler lapF lapL norm_lapF_le integrableOn_lapF
  laplace_mittagLeffler_left integral_exp_Ioi_eq)

theorem ml_series_unique {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {a b : ℕ → ℂ}
    (ha : Tendsto (fun n => ‖a n‖) atTop atTop) (ha_inj : Function.Injective a)
    (hre : ∀ n, 0 < (a n).re) (ha1 : ∀ n, 1 ≤ ‖a n‖) (hb : Summable fun n => ‖b n‖) (θ : ℂ)
    (heq : ∀ t : ℝ, 0 < t → ∑' n, b n * mittagLeffler α 1 (-(a n) * ((t ^ α : ℝ) : ℂ)) = θ) :
    (∀ n, b n = 0) ∧ θ = 0 := by
  have ha0 : ∀ n, a n ≠ 0 := fun n h => by have := hre n; rw [h] at this; simp at this
  have hb' : Summable fun n => ‖b n‖ / ‖a n‖ :=
    Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => div_le_self (norm_nonneg _) (ha1 n)) hb
  -- Laplace transform of both sides
  have hlap : ∀ s : ℝ, 0 < s → θ / s = ∑' n, b n * (((s ^ (α - 1) : ℝ) : ℂ) /
      (((s ^ α : ℝ) : ℂ) + a n)) := by
    intro s hs
    have hlam : ∀ n, (-(a n)).re ≤ 0 := fun n => by simp; exact (hre n).le
    set F : ℕ → ℝ → ℂ := fun n t => b n * lapF α s (-(a n)) t
    have hFi : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n =>
      (integrableOn_lapF hα0 hα1 hs (hlam n) le_rfl).const_mul (b n)
    have hFn : ∀ n, ∫ t in Ioi (0:ℝ), ‖F n t‖ ≤ ‖b n‖ * (1 / s) := by
      intro n
      have h1 : ∫ t in Ioi (0:ℝ), ‖F n t‖ ≤ ∫ t in Ioi (0:ℝ), ‖b n‖ * Real.exp (-(s * t)) := by
        refine setIntegral_mono_on (hFi n).norm
          (((InverseProblemsLean.Fractional.integrableOn_exp_Ioi hs 0)).const_mul _) measurableSet_Ioi
          fun t ht => ?_
        simp only [F, norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_lapF_le hα0 hα1 s (hlam n) (le_of_lt ht))
          (norm_nonneg _)
      rw [MeasureTheory.integral_const_mul, integral_exp_Ioi_eq hs 0] at h1
      simpa using h1
    have hsum : Summable fun n => ∫ t in Ioi (0:ℝ), ‖F n t‖ :=
      Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) hFn
        (hb.mul_right _)
    have hswap := integral_tsum_of_summable_integral_norm hFi hsum
    have hL : ∀ n, ∫ t in Ioi (0:ℝ), F n t =
        b n * (((s ^ (α - 1) : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) + a n)) := by
      intro n
      simp only [F]
      rw [MeasureTheory.integral_const_mul]
      have := laplace_mittagLeffler_left hα0 hα1 hs (lam := -(a n)) (by simp; exact hre n)
      unfold lapL at this
      rw [this, sub_neg_eq_add]
    have hR : ∫ t in Ioi (0:ℝ), (∑' n, F n t) = θ / s := by
      have : ∀ t ∈ Ioi (0:ℝ), (∑' n, F n t) = ((Real.exp (-(s * t)) : ℝ) : ℂ) * θ := by
        intro t ht
        simp only [F, lapF]
        rw [← heq t ht, ← tsum_mul_left]
        exact tsum_congr fun n => by ring
      rw [setIntegral_congr_fun measurableSet_Ioi this, MeasureTheory.integral_mul_const,
        integral_complex_ofReal, integral_exp_Ioi_eq hs 0]
      simp; ring
    rw [← hR, ← hswap]
    exact tsum_congr hL
  refine InverseProblemsLean.PartialFraction.partial_fraction_unique_pos ha hb' θ ha_inj ha0
    (fun n r hr h => by
      have := congrArg Complex.re h
      simp at this; linarith [hre n]) (fun r hr => ?_)
  set s := r ^ α⁻¹
  have hs : 0 < s := Real.rpow_pos_of_pos hr _
  have hsα : s ^ α = r := Real.rpow_inv_rpow hr.le hα0.ne'
  have h := hlap s hs
  rw [hsα] at h
  have hc : ((s ^ (α - 1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hs _).ne'
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hcr : ((s ^ (α - 1) : ℝ) : ℂ) = (r : ℂ) / (s : ℂ) := by
    rw [Real.rpow_sub_one hs.ne' α, hsα]; push_cast; ring
  have hθ : θ / (s : ℂ) = ((s ^ (α - 1) : ℝ) : ℂ) * (θ / r) := by
    rw [hcr]; field_simp
  have e : ∀ n, b n * (((s ^ (α - 1) : ℝ) : ℂ) / ((r : ℂ) + a n)) =
      ((s ^ (α - 1) : ℝ) : ℂ) * (b n / ((r : ℂ) + a n)) := fun n => by ring
  simp_rw [e] at h
  rw [tsum_mul_left, hθ] at h
  exact mul_left_cancel₀ hc h

/-- **Uniqueness, sector version** (`d > 0`): the same conclusion when every `-a_n` lies in the
sector `|arg| > απ/2` (for `a_n = λ_n e^{iβ}` this is `|β| < π - απ/2`). -/
theorem ml_series_unique_sector {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {a b : ℕ → ℂ}
    (ha : Tendsto (fun n => ‖a n‖) atTop atTop) (ha_inj : Function.Injective a)
    (harg : ∀ n, α * Real.pi / 2 < |Complex.arg (-(a n))|) (ha1 : ∀ n, 1 ≤ ‖a n‖)
    (hb : Summable fun n => ‖b n‖) (θ : ℂ)
    (heq : ∀ t : ℝ, 0 < t → ∑' n, b n * mittagLeffler α 1 (-(a n) * ((t ^ α : ℝ) : ℂ)) = θ) :
    (∀ n, b n = 0) ∧ θ = 0 := by
  have hpi := Real.pi_pos
  have hθ0 : 0 < α * Real.pi / 2 := by positivity
  have hθ1 : α * Real.pi / 2 ≤ Real.pi / 2 := by nlinarith
  have ha0 : ∀ n, a n ≠ 0 := fun n h => by
    have := harg n; rw [h, neg_zero, Complex.arg_zero, abs_zero] at this; linarith
  have hb' : Summable fun n => ‖b n‖ / ‖a n‖ :=
    Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => div_le_self (norm_nonneg _) (ha1 n)) hb
  obtain ⟨C, hC0, hbd⟩ := InverseProblemsLean.Fractional.exists_bound_sector hα0 hα1
  have hbd' : ∀ n s t, 0 < t → ‖lapF α s (-(a n)) t‖ ≤ C * Real.exp (-(s * t)) := by
    intro n s t ht
    rcases InverseProblemsLean.Fractional.mem_Hpm_of_arg hθ0 hθ1 (harg n) with h | h
    · exact hbd 1 (Or.inl rfl) _ h s t ht
    · exact hbd (-1) (Or.inr rfl) _ h s t ht
  have hlap : ∀ s : ℝ, 0 < s → θ / s = ∑' n, b n * (((s ^ (α - 1) : ℝ) : ℂ) /
      (((s ^ α : ℝ) : ℂ) + a n)) := by
    intro s hs
    set F : ℕ → ℝ → ℂ := fun n t => b n * lapF α s (-(a n)) t
    have hli : ∀ n, IntegrableOn (lapF α s (-(a n))) (Ioi 0) := by
      intro n
      refine ((InverseProblemsLean.Fractional.integrableOn_exp_Ioi hs 0).const_mul C).mono'
        (InverseProblemsLean.Fractional.continuous_lapF hα0 s _).aestronglyMeasurable ?_
      exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => hbd' n s t ht)
    have hFi : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n => (hli n).const_mul (b n)
    have hFn : ∀ n, ∫ t in Ioi (0:ℝ), ‖F n t‖ ≤ ‖b n‖ * (C * (1 / s)) := by
      intro n
      have h1 : ∫ t in Ioi (0:ℝ), ‖F n t‖ ≤ ∫ t in Ioi (0:ℝ), ‖b n‖ * (C * Real.exp (-(s * t))) := by
        refine setIntegral_mono_on (hFi n).norm
          (((InverseProblemsLean.Fractional.integrableOn_exp_Ioi hs 0).const_mul C).const_mul _)
          measurableSet_Ioi fun t ht => ?_
        simp only [F, norm_mul]
        exact mul_le_mul_of_nonneg_left (hbd' n s t ht) (norm_nonneg _)
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        integral_exp_Ioi_eq hs 0] at h1
      simpa using h1
    have hsum : Summable fun n => ∫ t in Ioi (0:ℝ), ‖F n t‖ :=
      Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) hFn
        (hb.mul_right _)
    have hswap := integral_tsum_of_summable_integral_norm hFi hsum
    have hL : ∀ n, ∫ t in Ioi (0:ℝ), F n t =
        b n * (((s ^ (α - 1) : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) + a n)) := by
      intro n
      simp only [F]
      rw [MeasureTheory.integral_const_mul]
      have := InverseProblemsLean.Fractional.laplace_mittagLeffler_sector hα0 hα1 hs (harg n)
      unfold lapL at this
      rw [this, sub_neg_eq_add]
    have hR : ∫ t in Ioi (0:ℝ), (∑' n, F n t) = θ / s := by
      have : ∀ t ∈ Ioi (0:ℝ), (∑' n, F n t) = ((Real.exp (-(s * t)) : ℝ) : ℂ) * θ := by
        intro t ht
        simp only [F, lapF]
        rw [← heq t ht, ← tsum_mul_left]
        exact tsum_congr fun n => by ring
      rw [setIntegral_congr_fun measurableSet_Ioi this, MeasureTheory.integral_mul_const,
        integral_complex_ofReal, integral_exp_Ioi_eq hs 0]
      simp; ring
    rw [← hR, ← hswap]
    exact tsum_congr hL
  refine InverseProblemsLean.PartialFraction.partial_fraction_unique_pos ha hb' θ ha_inj ha0
    (fun n r hr h => by
      have h' : -(a n) = (r : ℂ) := by linear_combination -h
      have := harg n
      rw [h', Complex.arg_ofReal_of_nonneg hr.le, abs_zero] at this
      linarith) (fun r hr => ?_)
  set s := r ^ α⁻¹
  have hs : 0 < s := Real.rpow_pos_of_pos hr _
  have hsα : s ^ α = r := Real.rpow_inv_rpow hr.le hα0.ne'
  have h := hlap s hs
  rw [hsα] at h
  have hc : ((s ^ (α - 1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hs _).ne'
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hcr : ((s ^ (α - 1) : ℝ) : ℂ) = (r : ℂ) / (s : ℂ) := by
    rw [Real.rpow_sub_one hs.ne' α, hsα]; push_cast; ring
  have hθ : θ / (s : ℂ) = ((s ^ (α - 1) : ℝ) : ℂ) * (θ / r) := by
    rw [hcr]; field_simp
  have e : ∀ n, b n * (((s ^ (α - 1) : ℝ) : ℂ) / ((r : ℂ) + a n)) =
      ((s ^ (α - 1) : ℝ) : ℂ) * (b n / ((r : ℂ) + a n)) := fun n => by ring
  simp_rw [e] at h
  rw [tsum_mul_left, hθ] at h
  exact mul_left_cancel₀ hc h

/-- **Uniqueness, `ℓ²`-type version**: if every `-a_n` lies in the strict sector `|arg| ≥ απ/2 + δ`,
only `Σ |b_n|/|a_n| < ∞` is needed (e.g. `b ∈ ℓ²`, `Σ |a_n|^{-2} < ∞`). -/
theorem ml_series_unique_strict {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {a b : ℕ → ℂ}
    (ha : Tendsto (fun n => ‖a n‖) atTop atTop) (ha_inj : Function.Injective a)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ α * Real.pi)
    (harg : ∀ n, α * Real.pi / 2 + δ ≤ |Complex.arg (-(a n))|) (ha0 : ∀ n, a n ≠ 0)
    (hb : Summable fun n => ‖b n‖ / ‖a n‖) (θ : ℂ)
    (heq : ∀ t : ℝ, 0 < t → ∑' n, b n * mittagLeffler α 1 (-(a n) * ((t ^ α : ℝ) : ℂ)) = θ) :
    (∀ n, b n = 0) ∧ θ = 0 := by
  have hpi := Real.pi_pos
  have hθ0 : 0 < α * Real.pi / 2 := by positivity
  have hθ1 : α * Real.pi / 2 ≤ Real.pi / 2 := by nlinarith
  have hb' := hb
  have hstrict : ∀ n, α * Real.pi / 2 < |Complex.arg (-(a n))| := fun n => by
    have := harg n; linarith
  obtain ⟨C, hC⟩ := InverseProblemsLean.Hankel.norm_ML_sector' hα0 hα1 hδ0 hδ
  have hC0 : 0 ≤ C := by
    have h := hC (-(a 0)) (harg 0)
    have hpos : 0 < 1 + ‖-(a 0)‖ := by positivity
    have := (norm_nonneg _).trans h
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hpos))
  have hbd' : ∀ n s t, 0 < t → ‖lapF α s (-(a n)) t‖ ≤
      C / ‖a n‖ * (t ^ (-α) * Real.exp (-(s * t))) := by
    intro n s t ht
    have han := norm_pos_iff.2 (ha0 n)
    have htα := Real.rpow_pos_of_pos ht α
    unfold lapF
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hE := hC (-(a n) * ((t ^ α : ℝ) : ℂ)) (by
      rw [Complex.arg_mul_real htα]; exact harg n)
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg htα.le] at hE
    have h2 : C / (1 + ‖a n‖ * t ^ α) ≤ C / ‖a n‖ * t ^ (-α) := by
      rw [Real.rpow_neg ht.le, show C / ‖a n‖ * (t ^ α)⁻¹ = C / (‖a n‖ * t ^ α) by
        field_simp]
      exact div_le_div_of_nonneg_left hC0 (by positivity) (by linarith)
    calc Real.exp (-(s * t)) * ‖mittagLeffler α 1 (-(a n) * ((t ^ α : ℝ) : ℂ))‖
        ≤ Real.exp (-(s * t)) * (C / ‖a n‖ * t ^ (-α)) :=
          mul_le_mul_of_nonneg_left (hE.trans h2) (Real.exp_pos _).le
      _ = _ := by ring
  have hlap : ∀ s : ℝ, 0 < s → θ / s = ∑' n, b n * (((s ^ (α - 1) : ℝ) : ℂ) /
      (((s ^ α : ℝ) : ℂ) + a n)) := by
    intro s hs
    set F : ℕ → ℝ → ℂ := fun n t => b n * lapF α s (-(a n)) t
    have hli : ∀ n, IntegrableOn (lapF α s (-(a n))) (Ioi 0) := by
      intro n
      refine ((InverseProblemsLean.Fractional.integrableOn_rpow_mul_exp_neg (q := -α) (by linarith) hs).const_mul
        (C / ‖a n‖)).mono' (InverseProblemsLean.Fractional.continuous_lapF hα0 s _).aestronglyMeasurable ?_
      exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => hbd' n s t ht)
    have hFi : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n => (hli n).const_mul (b n)
    set Γs := s ^ (-(-α + 1)) * Real.Gamma (-α + 1)
    have hFn : ∀ n, ∫ t in Ioi (0:ℝ), ‖F n t‖ ≤ ‖b n‖ / ‖a n‖ * (C * Γs) := by
      intro n
      have h1 : ∫ t in Ioi (0:ℝ), ‖F n t‖ ≤
          ∫ t in Ioi (0:ℝ), ‖b n‖ * (C / ‖a n‖ * (t ^ (-α) * Real.exp (-(s * t)))) := by
        refine setIntegral_mono_on (hFi n).norm
          (((InverseProblemsLean.Fractional.integrableOn_rpow_mul_exp_neg (q := -α) (by linarith) hs).const_mul
            _).const_mul _) measurableSet_Ioi fun t ht => ?_
        simp only [F, norm_mul]
        exact mul_le_mul_of_nonneg_left (hbd' n s t ht) (norm_nonneg _)
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        InverseProblemsLean.Fractional.integral_rpow_mul_exp_neg (by linarith) hs] at h1
      refine h1.trans (le_of_eq ?_)
      simp only [Γs]; ring
    have hsum : Summable fun n => ∫ t in Ioi (0:ℝ), ‖F n t‖ :=
      Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) hFn
        (hb.mul_right _)
    have hswap := integral_tsum_of_summable_integral_norm hFi hsum
    have hL : ∀ n, ∫ t in Ioi (0:ℝ), F n t =
        b n * (((s ^ (α - 1) : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) + a n)) := by
      intro n
      simp only [F]
      rw [MeasureTheory.integral_const_mul]
      have := InverseProblemsLean.Fractional.laplace_mittagLeffler_sector hα0 hα1 hs (hstrict n)
      unfold lapL at this
      rw [this, sub_neg_eq_add]
    have hR : ∫ t in Ioi (0:ℝ), (∑' n, F n t) = θ / s := by
      have : ∀ t ∈ Ioi (0:ℝ), (∑' n, F n t) = ((Real.exp (-(s * t)) : ℝ) : ℂ) * θ := by
        intro t ht
        simp only [F, lapF]
        rw [← heq t ht, ← tsum_mul_left]
        exact tsum_congr fun n => by ring
      rw [setIntegral_congr_fun measurableSet_Ioi this, MeasureTheory.integral_mul_const,
        integral_complex_ofReal, integral_exp_Ioi_eq hs 0]
      simp; ring
    rw [← hR, ← hswap]
    exact tsum_congr hL
  refine InverseProblemsLean.PartialFraction.partial_fraction_unique_pos ha hb' θ ha_inj ha0
    (fun n r hr h => by
      have h' : -(a n) = (r : ℂ) := by linear_combination -h
      have := harg n
      rw [h', Complex.arg_ofReal_of_nonneg hr.le, abs_zero] at this
      have : 0 < α * Real.pi / 2 := by positivity
      linarith) (fun r hr => ?_)
  set s := r ^ α⁻¹
  have hs : 0 < s := Real.rpow_pos_of_pos hr _
  have hsα : s ^ α = r := Real.rpow_inv_rpow hr.le hα0.ne'
  have h := hlap s hs
  rw [hsα] at h
  have hc : ((s ^ (α - 1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hs _).ne'
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hcr : ((s ^ (α - 1) : ℝ) : ℂ) = (r : ℂ) / (s : ℂ) := by
    rw [Real.rpow_sub_one hs.ne' α, hsα]; push_cast; ring
  have hθ : θ / (s : ℂ) = ((s ^ (α - 1) : ℝ) : ℂ) * (θ / r) := by
    rw [hcr]; field_simp
  have e : ∀ n, b n * (((s ^ (α - 1) : ℝ) : ℂ) / ((r : ℂ) + a n)) =
      ((s ^ (α - 1) : ℝ) : ℂ) * (b n / ((r : ℂ) + a n)) := fun n => by ring
  simp_rw [e] at h
  rw [tsum_mul_left, hθ] at h
  exact mul_left_cancel₀ hc h

/-- **Uniqueness, closed-sector version** (`d ≥ 0`, including the Naber case `d = 0`):
every `-a_n` in `|arg| ≥ απ/2`. -/
theorem ml_series_unique_closed {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {a b : ℕ → ℂ}
    (ha : Tendsto (fun n => ‖a n‖) atTop atTop) (ha_inj : Function.Injective a)
    (harg : ∀ n, α * Real.pi / 2 ≤ |Complex.arg (-(a n))|) (ha1 : ∀ n, 1 ≤ ‖a n‖)
    (hb : Summable fun n => ‖b n‖) (θ : ℂ)
    (heq : ∀ t : ℝ, 0 < t → ∑' n, b n * mittagLeffler α 1 (-(a n) * ((t ^ α : ℝ) : ℂ)) = θ) :
    (∀ n, b n = 0) ∧ θ = 0 := by
  have hpi := Real.pi_pos
  have hθ0 : 0 < α * Real.pi / 2 := by positivity
  have hθ1 : α * Real.pi / 2 ≤ Real.pi / 2 := by nlinarith
  have ha0 : ∀ n, a n ≠ 0 := fun n h => by
    have := ha1 n; rw [h, norm_zero] at this; linarith
  have hb' : Summable fun n => ‖b n‖ / ‖a n‖ :=
    Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => div_le_self (norm_nonneg _) (ha1 n)) hb
  obtain ⟨C, hC0, hbd⟩ := InverseProblemsLean.Fractional.exists_bound_closed hα0 hα1
  have hbd' : ∀ n s t, 0 < t → ‖lapF α s (-(a n)) t‖ ≤ C * Real.exp (-(s * t)) :=
    fun n s t ht => hbd _ (harg n) s t ht
  have hlap : ∀ s : ℝ, 0 < s → θ / s = ∑' n, b n * (((s ^ (α - 1) : ℝ) : ℂ) /
      (((s ^ α : ℝ) : ℂ) + a n)) := by
    intro s hs
    set F : ℕ → ℝ → ℂ := fun n t => b n * lapF α s (-(a n)) t
    have hli : ∀ n, IntegrableOn (lapF α s (-(a n))) (Ioi 0) := by
      intro n
      refine ((InverseProblemsLean.Fractional.integrableOn_exp_Ioi hs 0).const_mul C).mono'
        (InverseProblemsLean.Fractional.continuous_lapF hα0 s _).aestronglyMeasurable ?_
      exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => hbd' n s t ht)
    have hFi : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n => (hli n).const_mul (b n)
    have hFn : ∀ n, ∫ t in Ioi (0:ℝ), ‖F n t‖ ≤ ‖b n‖ * (C * (1 / s)) := by
      intro n
      have h1 : ∫ t in Ioi (0:ℝ), ‖F n t‖ ≤ ∫ t in Ioi (0:ℝ), ‖b n‖ * (C * Real.exp (-(s * t))) := by
        refine setIntegral_mono_on (hFi n).norm
          (((InverseProblemsLean.Fractional.integrableOn_exp_Ioi hs 0).const_mul C).const_mul _)
          measurableSet_Ioi fun t ht => ?_
        simp only [F, norm_mul]
        exact mul_le_mul_of_nonneg_left (hbd' n s t ht) (norm_nonneg _)
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        integral_exp_Ioi_eq hs 0] at h1
      simpa using h1
    have hsum : Summable fun n => ∫ t in Ioi (0:ℝ), ‖F n t‖ :=
      Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) hFn
        (hb.mul_right _)
    have hswap := integral_tsum_of_summable_integral_norm hFi hsum
    have hL : ∀ n, ∫ t in Ioi (0:ℝ), F n t =
        b n * (((s ^ (α - 1) : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) + a n)) := by
      intro n
      simp only [F]
      rw [MeasureTheory.integral_const_mul]
      have := InverseProblemsLean.Fractional.laplace_mittagLeffler_closed hα0 hα1 hs (neg_ne_zero.2 (ha0 n)) (harg n)
      unfold lapL at this
      rw [this, sub_neg_eq_add]
    have hR : ∫ t in Ioi (0:ℝ), (∑' n, F n t) = θ / s := by
      have : ∀ t ∈ Ioi (0:ℝ), (∑' n, F n t) = ((Real.exp (-(s * t)) : ℝ) : ℂ) * θ := by
        intro t ht
        simp only [F, lapF]
        rw [← heq t ht, ← tsum_mul_left]
        exact tsum_congr fun n => by ring
      rw [setIntegral_congr_fun measurableSet_Ioi this, MeasureTheory.integral_mul_const,
        integral_complex_ofReal, integral_exp_Ioi_eq hs 0]
      simp; ring
    rw [← hR, ← hswap]
    exact tsum_congr hL
  refine InverseProblemsLean.PartialFraction.partial_fraction_unique_pos ha hb' θ ha_inj ha0
    (fun n r hr h => by
      have h' : -(a n) = (r : ℂ) := by linear_combination -h
      have := harg n
      rw [h', Complex.arg_ofReal_of_nonneg hr.le, abs_zero] at this
      linarith) (fun r hr => ?_)
  set s := r ^ α⁻¹
  have hs : 0 < s := Real.rpow_pos_of_pos hr _
  have hsα : s ^ α = r := Real.rpow_inv_rpow hr.le hα0.ne'
  have h := hlap s hs
  rw [hsα] at h
  have hc : ((s ^ (α - 1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hs _).ne'
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hcr : ((s ^ (α - 1) : ℝ) : ℂ) = (r : ℂ) / (s : ℂ) := by
    rw [Real.rpow_sub_one hs.ne' α, hsα]; push_cast; ring
  have hθ : θ / (s : ℂ) = ((s ^ (α - 1) : ℝ) : ℂ) * (θ / r) := by
    rw [hcr]; field_simp
  have e : ∀ n, b n * (((s ^ (α - 1) : ℝ) : ℂ) / ((r : ℂ) + a n)) =
      ((s ^ (α - 1) : ℝ) : ℂ) * (b n / ((r : ℂ) + a n)) := fun n => by ring
  simp_rw [e] at h
  rw [tsum_mul_left, hθ] at h
  exact mul_left_cancel₀ hc h

end InverseProblemsLean.SinglePoint
