import InverseProblemsLean.Cert.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# `Γ(s)` between two finite sums (`1 ≤ s ≤ 2`)

`(-1)^n (e^{-t} - ∑_{k<n} (-t)^k/k!) ≥ 0` for `t ≥ 0`; integrating against `t^{s-1}` on `[0, T]`
and bounding the tail by `2 e^{-T/2}`:
`∑_{k<2m} a_k ≤ Γ(s) ≤ ∑_{k<2m+1} a_k + 2e^{-T/2}`, `a_k = (-1)^k T^{s+k}/(k!(s+k))`.
-/

open Finset Real MeasureTheory Set intervalIntegral

namespace InverseProblemsLean.Cert

/-- the Taylor polynomial of `e^{-t}` -/
noncomputable def pe (n : ℕ) (t : ℝ) : ℝ := ∑ k ∈ range n, (-t) ^ k / k.factorial

lemma hasDerivAt_pe (n : ℕ) (t : ℝ) : HasDerivAt (pe (n + 1)) (-pe n t) t := by
  unfold pe
  induction n with
  | zero => simp; exact hasDerivAt_const _ _
  | succ n ih =>
    rw [show (fun t => ∑ k ∈ range (n + 1 + 1), (-t) ^ k / (k.factorial : ℝ)) =
      fun t => ∑ k ∈ range (n + 1), (-t) ^ k / (k.factorial : ℝ) +
        (-t) ^ (n + 1) / ((n + 1).factorial : ℝ) by funext t; rw [sum_range_succ]]
    have h2 : HasDerivAt (fun t : ℝ => (-t) ^ (n + 1) / ((n + 1).factorial : ℝ))
        (-((-t) ^ n / (n.factorial : ℝ))) t := by
      have := ((hasDerivAt_neg t).pow (n + 1)).div_const ((n + 1).factorial : ℝ)
      convert this using 1
      rw [Nat.factorial_succ]; push_cast; field_simp
    convert ih.add h2 using 1
    rw [sum_range_succ]; ring

/-- **alternating bounds**: `(-1)^n (e^{-t} - pe n t) ≥ 0` for `t ≥ 0` -/
theorem exp_neg_alt (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (-1) ^ n * (Real.exp (-t) - pe n t) := by
  induction n generalizing t with
  | zero => simp [pe]; exact (Real.exp_pos _).le
  | succ n ih =>
    -- `g(t) = (-1)^{n+1}(e^{-t} - pe (n+1) t)`, `g(0) = 0`, `g' = (-1)^n (e^{-t} - pe n t) ≥ 0`
    set g : ℝ → ℝ := fun t => (-1) ^ (n + 1) * (Real.exp (-t) - pe (n + 1) t) with hg
    have hd : ∀ t, HasDerivAt g ((-1) ^ n * (Real.exp (-t) - pe n t)) t := by
      intro t
      have h1 := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).sub (hasDerivAt_pe n t)
      have := h1.const_mul ((-1 : ℝ) ^ (n + 1))
      refine this.congr_deriv ?_ |>.congr_of_eventuallyEq ?_
      · simp only [pow_succ]; ring
      · exact Filter.Eventually.of_forall fun y => rfl
    have hmono : MonotoneOn g (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (fun t _ => (hd t).continuousAt.continuousWithinAt)
      · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
      · intro t ht'
        rw [interior_Ici] at ht'
        rw [(hd t).deriv]; exact ih (le_of_lt ht')
    have h0 : g 0 = 0 := by simp [hg, pe, sum_range_succ', Nat.factorial]
    have := hmono (self_mem_Ici) ht ht
    rw [h0] at this; exact this

lemma cont_integrand {s : ℝ} (hs : 1 ≤ s) :
    Continuous fun t : ℝ => t ^ (s - 1) * Real.exp (-t) :=
  (continuous_id.rpow_const fun _ => Or.inr (by linarith)).mul (Real.continuous_exp.comp continuous_neg)

lemma cont_poly {s : ℝ} (hs : 1 ≤ s) (n : ℕ) : Continuous fun t : ℝ => t ^ (s - 1) * pe n t := by
  refine (continuous_id.rpow_const fun _ => Or.inr (by linarith)).mul ?_
  unfold pe; exact continuous_finsetSum _ fun k _ => (continuous_neg.pow k).div_const _

/-- `Γ(s) = ∫₀^T + tail`, `0 ≤ tail ≤ 2e^{-T/2}` -/
theorem gamma_split {s T : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (hT : 1 ≤ T) :
    ∃ tail, Real.Gamma s = (∫ t in (0:ℝ)..T, t ^ (s - 1) * Real.exp (-t)) + tail ∧
      0 ≤ tail ∧ tail ≤ 2 * Real.exp (-(T / 2)) := by
  have hs : 0 < s := by linarith
  have hint := Real.GammaIntegral_convergent hs
  set f : ℝ → ℝ := fun x => Real.exp (-x) * x ^ (s - 1) with hf
  refine ⟨∫ x in Ioi T, f x, ?_, ?_, ?_⟩
  · rw [Real.Gamma_eq_integral hs, ← Ioc_union_Ioi_eq_Ioi (by linarith : (0:ℝ) ≤ T),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi (by linarith))),
      ← intervalIntegral.integral_of_le (by linarith)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hf]; ring
  · refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
    have : 0 < x := by have := mem_Ioi.mp hx; linarith
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg this.le _)
  · have hg : IntegrableOn (fun x : ℝ => Real.exp (-(1/2) * x)) (Ioi T) :=
      integrableOn_exp_mul_Ioi (by norm_num) T
    have hval : ∫ x in Ioi T, Real.exp (-(1/2) * x) = 2 * Real.exp (-(T / 2)) := by
      rw [integral_exp_mul_Ioi (by norm_num)]; ring_nf
    rw [← hval]
    refine setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi (by linarith))) hg measurableSet_Ioi
      fun x hx => ?_
    have hx : T < x := hx
    have hx1 : 1 ≤ x := by linarith
    have h1 : x ^ (s - 1) ≤ x := by
      calc x ^ (s - 1) ≤ x ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := Real.rpow_one x
    have h2 : x ≤ Real.exp (x / 2) := by
      have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x / 2 by linarith); nlinarith
    simp only [hf]
    calc Real.exp (-x) * x ^ (s - 1) ≤ Real.exp (-x) * Real.exp (x / 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le
      _ = Real.exp (-(1/2) * x) := by rw [← Real.exp_add]; ring_nf

/-- the truncated integral of the Taylor polynomial -/
noncomputable def gA (s T : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, (-1) ^ k * T ^ (s + k) / (k.factorial * (s + k))

theorem integral_poly {s T : ℝ} (hs1 : 1 ≤ s) (hT : 0 ≤ T) (n : ℕ) :
    ∫ t in (0:ℝ)..T, t ^ (s - 1) * pe n t = gA s T n := by
  unfold pe gA
  have h1 : ∀ k ∈ range n, IntervalIntegrable (fun t : ℝ => t ^ (s - 1) * ((-t) ^ k / k.factorial))
      MeasureTheory.volume 0 T := fun k _ =>
    ((continuous_id.rpow_const fun _ => Or.inr (by linarith)).mul
      ((continuous_neg.pow k).div_const _)).intervalIntegrable _ _
  simp_rw [mul_sum]
  rw [intervalIntegral.integral_finsetSum h1]
  refine sum_congr rfl fun k _ => ?_
  have e : ∀ t ∈ Set.uIoc (0:ℝ) T, t ^ (s - 1) * ((-t) ^ k / k.factorial) =
      (-1) ^ k / k.factorial * t ^ ((s - 1) + k) := by
    intro t ht
    rw [Set.uIoc_of_le hT] at ht
    rw [Real.rpow_add ht.1, Real.rpow_natCast, neg_pow]; ring
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall e),
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by have := (k.cast_nonneg : (0:ℝ) ≤ k); linarith))]
  have hk : (0:ℝ) < s + k := by have := (k.cast_nonneg : (0:ℝ) ≤ k); linarith
  rw [show s - 1 + (k : ℝ) + 1 = s + k by ring, Real.zero_rpow hk.ne', sub_zero]
  field_simp

/-- **`Γ(s)` between two finite sums** -/
theorem gamma_bounds {s T : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (hT : 1 ≤ T) (m : ℕ) :
    gA s T (2 * m) ≤ Real.Gamma s ∧ Real.Gamma s ≤ gA s T (2 * m + 1) + 2 * Real.exp (-(T / 2)) := by
  obtain ⟨tail, he, ht0, ht1⟩ := gamma_split hs1 hs2 hT
  have hT0 : (0:ℝ) ≤ T := by linarith
  have hpt : ∀ n : ℕ, ∀ t ∈ Set.Icc (0:ℝ) T,
      0 ≤ (-1) ^ n * (t ^ (s - 1) * Real.exp (-t) - t ^ (s - 1) * pe n t) := by
    intro n t ht
    have := exp_neg_alt n ht.1
    have h0 : 0 ≤ t ^ (s - 1) := Real.rpow_nonneg ht.1 _
    have : (-1) ^ n * (t ^ (s - 1) * Real.exp (-t) - t ^ (s - 1) * pe n t) =
      t ^ (s - 1) * ((-1) ^ n * (Real.exp (-t) - pe n t)) := by ring
    rw [this]; positivity
  have i1 := (cont_integrand hs1).intervalIntegrable (μ := MeasureTheory.volume) 0 T
  constructor
  · rw [← integral_poly hs1 hT0, he]
    have : ∫ t in (0:ℝ)..T, t ^ (s - 1) * pe (2 * m) t ≤
        ∫ t in (0:ℝ)..T, t ^ (s - 1) * Real.exp (-t) := by
      refine intervalIntegral.integral_mono_on hT0 ((cont_poly hs1 _).intervalIntegrable _ _) i1
        fun t ht => ?_
      have := hpt (2 * m) t ht
      rw [pow_mul, neg_one_sq, one_pow, one_mul] at this; linarith
    linarith
  · rw [← integral_poly hs1 hT0, he]
    have : ∫ t in (0:ℝ)..T, t ^ (s - 1) * Real.exp (-t) ≤
        ∫ t in (0:ℝ)..T, t ^ (s - 1) * pe (2 * m + 1) t := by
      refine intervalIntegral.integral_mono_on hT0 i1 ((cont_poly hs1 _).intervalIntegrable _ _)
        fun t ht => ?_
      have := hpt (2 * m + 1) t ht
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at this; linarith
    linarith

end InverseProblemsLean.Cert
