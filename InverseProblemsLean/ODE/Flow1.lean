import InverseProblemsLean.ODE.Global
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Differentiability of a flow with respect to the initial point

`V : E → E` with `DV` bounded by `L` and `M`-Lipschitz.  If `φ` is a flow of `V` (`φ 0 a = a`,
`∂ₜφ = V ∘ φ`) and `J` solves the variational equation `J' = DV(φ(t,a)) J`, `J 0 = id`, then
`φ t` is differentiable at `a` with derivative `J t` (`t ≥ 0`), with the quantitative remainder
`‖φ t (a+h) - φ t a - J t h‖ ≤ M e^{2Lt} g(t) ‖h‖²`.
-/

open Set Filter Topology Asymptotics
open scoped NNReal

namespace InverseProblemsLean.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma gronwallBound_zero_mul (K ε x : ℝ) :
    gronwallBound 0 K ε x = ε * gronwallBound 0 K 1 x := by
  unfold gronwallBound; split_ifs <;> ring

lemma gronwallBound_one_nonneg {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) : 0 ≤ gronwallBound 0 K 1 x := by
  unfold gronwallBound
  split_ifs with h
  · simpa using hx
  · have : 0 < K := lt_of_le_of_ne hK (Ne.symm h)
    have : 1 ≤ Real.exp (K * x) := Real.one_le_exp (by positivity)
    simp only [zero_mul, zero_add]
    apply mul_nonneg (by positivity); linarith

lemma norm_sub_le_of_mem_segment' {x y z : E} (hz : z ∈ segment ℝ x y) : ‖z - x‖ ≤ ‖y - x‖ := by
  rw [segment_eq_image'] at hz
  obtain ⟨θ, hθ, rfl⟩ := hz
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hθ.2

variable {V : E → E} {DV : E → E →L[ℝ] E} {L : ℝ≥0} {M : ℝ}
  (hV : ∀ x, HasFDerivAt V (DV x) x) (hDV : ∀ x, ‖DV x‖ ≤ L)
  (hM : 0 ≤ M) (hDVl : ∀ x y, ‖DV x - DV y‖ ≤ M * ‖x - y‖)
include hV hDV

lemma lip_V : LipschitzWith L V := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hV z).hasFDerivWithinAt) (fun z _ => hDV z) (mem_univ _) (mem_univ _)

include hM hDVl in
lemma taylor_V (x y : E) : ‖V y - V x - DV x (y - x)‖ ≤ M * ‖y - x‖ ^ 2 := by
  have h := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := V) (f' := DV) (φ := DV x) (C := M * ‖y - x‖)
    (fun z _ => (hV z).hasFDerivWithinAt)
    (fun z hz => (hDVl z x).trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment' hz) hM))
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  calc ‖V y - V x - DV x (y - x)‖ ≤ M * ‖y - x‖ * ‖y - x‖ := h
    _ = M * ‖y - x‖ ^ 2 := by ring

variable {T : ℝ} {φ : ℝ → E → E} (hφ0 : ∀ a, φ 0 a = a)
  (hφc : ∀ a, ContinuousOn (fun t => φ t a) (Icc 0 T))
  (hφd : ∀ a, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => φ t a) (V (φ t a)) (Ici t) t)
include hφ0 hφc hφd

/-- Lipschitz dependence on the initial point -/
lemma flow_lip (a b : E) {t : ℝ} (ht : t ∈ Icc 0 T) : ‖φ t b - φ t a‖ ≤ ‖b - a‖ * Real.exp (L * t) := by
  have h := dist_le_of_trajectories_ODE (v := fun _ => V) (K := L) (a := 0) (b := t)
    (f := fun s => φ s b) (g := fun s => φ s a) (δ := ‖b - a‖) (fun _ => lip_V hV hDV)
    ((hφc b).mono (Icc_subset_Icc_right ht.2))
    (fun s hs => hφd b s ⟨hs.1, hs.2.trans_le ht.2⟩)
    ((hφc a).mono (Icc_subset_Icc_right ht.2))
    (fun s hs => hφd a s ⟨hs.1, hs.2.trans_le ht.2⟩)
    (by rw [hφ0, hφ0, dist_eq_norm]) t ⟨ht.1, le_rfl⟩
  rwa [dist_eq_norm, sub_zero] at h

include hM hDVl in
/-- **the quantitative first-order expansion of the flow** -/
theorem flow_expansion {a : E} {J : ℝ → E →L[ℝ] E} (hJ0 : J 0 = ContinuousLinearMap.id ℝ E)
    (hJc : ContinuousOn J (Icc 0 T))
    (hJd : ∀ t ∈ Ico 0 T, HasDerivWithinAt J ((DV (φ t a)).comp (J t)) (Ici t) t) (h : E) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ‖φ t (a + h) - φ t a - J t h‖ ≤
      M * Real.exp (2 * L * t) * gronwallBound 0 L 1 t * ‖h‖ ^ 2 := by
  set y : ℝ → E := fun s => φ s (a + h) - φ s a - J s h with hy
  have hyd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y
      (V (φ s (a + h)) - V (φ s a) - (DV (φ s a)).comp (J s) h) (Ici s) s := by
    intro s hs
    have hJh := (hJd s hs).clm_apply (hasDerivWithinAt_const s _ h)
    exact (((hφd (a + h) s hs).sub (hφd a s hs)).sub hJh).congr_deriv (by simp)
  have hyc : ContinuousOn y (Icc 0 T) :=
    ((hφc (a + h)).sub (hφc a)).sub (hJc.clm_apply continuousOn_const)
  have hy0 : ‖y 0‖ ≤ 0 := by simp [hy, hφ0, hJ0]
  have bound : ∀ s ∈ Ico 0 t, ‖V (φ s (a + h)) - V (φ s a) - (DV (φ s a)).comp (J s) h‖ ≤
      L * ‖y s‖ + M * Real.exp (2 * L * t) * ‖h‖ ^ 2 := by
    intro s hs
    have e : V (φ s (a + h)) - V (φ s a) - (DV (φ s a)).comp (J s) h =
        (V (φ s (a + h)) - V (φ s a) - DV (φ s a) (φ s (a + h) - φ s a)) + DV (φ s a) (y s) := by
      simp only [hy, ContinuousLinearMap.comp_apply, map_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have t1 := taylor_V hV hDV hM hDVl (φ s a) (φ s (a + h))
    have hl := flow_lip hV hDV hφ0 hφc hφd a (a + h) ⟨hs.1, hs.2.le.trans ht.2⟩
    rw [add_sub_cancel_left] at hl
    have t2 : ‖φ s (a + h) - φ s a‖ ^ 2 ≤ ‖h‖ ^ 2 * Real.exp (2 * L * t) := by
      have h3 : Real.exp (L * s) ^ 2 ≤ Real.exp (2 * L * t) := by
        rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.2; push_cast
        have := mul_le_mul_of_nonneg_left hs.2.le (NNReal.coe_nonneg L)
        linarith
      calc ‖φ s (a + h) - φ s a‖ ^ 2 ≤ (‖h‖ * Real.exp (L * s)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hl 2
        _ = ‖h‖ ^ 2 * Real.exp (L * s) ^ 2 := by ring
        _ ≤ ‖h‖ ^ 2 * Real.exp (2 * L * t) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    have t3 : ‖DV (φ s a) (y s)‖ ≤ L * ‖y s‖ := (DV (φ s a)).le_of_opNorm_le (hDV _) _
    calc ‖V (φ s (a + h)) - V (φ s a) - DV (φ s a) (φ s (a + h) - φ s a)‖ + ‖DV (φ s a) (y s)‖
        ≤ M * (‖h‖ ^ 2 * Real.exp (2 * L * t)) + L * ‖y s‖ :=
          add_le_add (t1.trans (mul_le_mul_of_nonneg_left t2 hM)) t3
      _ = L * ‖y s‖ + M * Real.exp (2 * L * t) * ‖h‖ ^ 2 := by ring
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := y) (a := 0) (b := t)
    (hyc.mono (Icc_subset_Icc_right ht.2))
    (fun s hs => hyd s ⟨hs.1, hs.2.trans_le ht.2⟩)
    hy0 bound t ⟨ht.1, le_rfl⟩
  rw [sub_zero, gronwallBound_zero_mul] at hg
  calc ‖y t‖ ≤ M * Real.exp (2 * L * t) * ‖h‖ ^ 2 * gronwallBound 0 L 1 t := hg
    _ = _ := by ring

include hM hDVl in
/-- **differentiability of the flow in the initial point** -/
theorem flow_hasFDerivAt {a : E} {J : ℝ → E →L[ℝ] E} (hJ0 : J 0 = ContinuousLinearMap.id ℝ E)
    (hJc : ContinuousOn J (Icc 0 T))
    (hJd : ∀ t ∈ Ico 0 T, HasDerivWithinAt J ((DV (φ t a)).comp (J t)) (Ici t) t) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    HasFDerivAt (φ t) (J t) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h : E => φ t (a + h) - φ t a - J t h) =O[𝓝 0] fun h => ‖h‖ ^ 2 := by
    refine IsBigO.of_bound (M * Real.exp (2 * L * t) * gronwallBound 0 L 1 t)
      (Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact flow_expansion hV hDV hM hDVl hφ0 hφc hφd hJ0 hJc hJd h ht
  exact hO.trans_isLittleO (isLittleO_norm_pow_id one_lt_two)

end InverseProblemsLean.ODE
