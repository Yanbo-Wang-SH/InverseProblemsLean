import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc

/-!
# Global existence for globally Lipschitz ODEs (Bielecki weight)

For `f : ℝ → E → E` jointly continuous and `K`-Lipschitz in `x` for every `t`, the integral
equation `x(t) = x₀ + ∫_a^t f(s, x(s)) ds` has a continuous solution on `[a, b]`; hence
`x' = f(t, x)` on `[a, b]` (one-sided at the ends).  Banach fixed point for the conjugated map
`h ↦ e^{-l(t-a)} P(e^{l(·-a)} h)` on `C([a,b], E)` with `l = 2K + 1`.
-/

open Set Filter Topology MeasureTheory intervalIntegral
open scoped NNReal

namespace InverseProblemsLean.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma int_exp_le {l D a t : ℝ} (hl : 0 < l) (hat : a ≤ t) (hD : 0 ≤ D) :
    ∫ s in a..t, D * Real.exp (l * (s - a)) ≤ D * Real.exp (l * (t - a)) / l := by
  have hd : ∀ s, HasDerivAt (fun s => D * Real.exp (l * (s - a)) / l) (D * Real.exp (l * (s - a))) s :=
    fun s => by
      have := (((hasDerivAt_id s).sub_const a).const_mul l).exp.const_mul D |>.div_const l
      convert this using 1
      · rfl
      · simp only [id]; field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((by fun_prop : Continuous fun s => D * Real.exp (l * (s - a))).intervalIntegrable _ _)]
  have : 0 ≤ D * Real.exp (l * (a - a)) / l := by positivity
  linarith

/-- **global existence** -/
theorem exists_solution {f : ℝ → E → E} (hfc : Continuous (Function.uncurry f)) {K : ℝ≥0}
    (hK : ∀ t, LipschitzWith K (f t)) {a b : ℝ} (hab : a ≤ b) (x0 : E) :
    ∃ x : ℝ → E, Continuous x ∧ ∀ t ∈ Icc a b, x t = x0 + ∫ s in a..t, f s (x s) := by
  set l : ℝ := 2 * K + 1 with hl_def
  have hl : 0 < l := by positivity
  set P : ℝ → Icc a b := projIcc a b hab
  have hP : Continuous P := continuous_projIcc
  -- lift `h ∈ C([a,b])` to `ℝ` with the weight
  let lift : C(Icc a b, E) → ℝ → E := fun h t => Real.exp (l * ((P t : ℝ) - a)) • h (P t)
  have hlift : ∀ h, Continuous (lift h) := fun h =>
    ((Real.continuous_exp.comp (continuous_const.mul
      ((continuous_subtype_val.comp hP).sub continuous_const))).smul (h.continuous.comp hP))
  have hFc : ∀ h, Continuous fun s => f s (lift h s) := fun h =>
    hfc.comp (continuous_id.prodMk (hlift h))
  let Θf : C(Icc a b, E) → Icc a b → E := fun h t =>
    Real.exp (-(l * ((t : ℝ) - a))) • (x0 + ∫ s in a..(t : ℝ), f s (lift h s))
  have hΘc : ∀ h, Continuous (Θf h) := fun h => by
    have h1 : Continuous fun t : ℝ => ∫ s in a..t, f s (lift h s) :=
      intervalIntegral.continuous_primitive (fun _ _ => (hFc h).intervalIntegrable _ _) a
    exact ((Real.continuous_exp.comp ((continuous_const.mul
      (continuous_subtype_val.sub continuous_const)).neg))).smul
      (continuous_const.add (h1.comp continuous_subtype_val))
  let Θ : C(Icc a b, E) → C(Icc a b, E) := fun h => ⟨Θf h, hΘc h⟩
  have hcontr : ∀ h₁ h₂, dist (Θ h₁) (Θ h₂) ≤ (1 / 2) * dist h₁ h₂ := by
    intro h₁ h₂
    set D := dist h₁ h₂
    have hD : 0 ≤ D := dist_nonneg
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    have ht := t.2
    have hpt : ∀ s ∈ Icc a (t : ℝ), ‖f s (lift h₁ s) - f s (lift h₂ s)‖ ≤ K * D * Real.exp (l * (s - a)) := by
      intro s hs
      have hs1 : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
      have hPs : (P s : ℝ) = s := by simp [P, projIcc_of_mem hab hs1]
      refine ((hK s).norm_sub_le _ _).trans ?_
      have : ‖lift h₁ s - lift h₂ s‖ ≤ Real.exp (l * (s - a)) * D := by
        show ‖Real.exp (l * ((P s : ℝ) - a)) • h₁ (P s) - Real.exp (l * ((P s : ℝ) - a)) • h₂ (P s)‖ ≤ _
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hPs]
        exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _)
          (Real.exp_pos _).le
      calc (K : ℝ) * ‖lift h₁ s - lift h₂ s‖ ≤ K * (Real.exp (l * (s - a)) * D) :=
            mul_le_mul_of_nonneg_left this K.2
        _ = K * D * Real.exp (l * (s - a)) := by ring
    have hint : ‖∫ s in a..(t : ℝ), (f s (lift h₁ s) - f s (lift h₂ s))‖ ≤
        K * D * Real.exp (l * ((t : ℝ) - a)) / l := by
      refine (norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun s hs => hpt s
        ⟨hs.1.le, hs.2⟩) ((by fun_prop : Continuous fun s => (K : ℝ) * D * Real.exp (l * (s - a))).intervalIntegrable
          _ _)).trans ?_
      exact int_exp_le hl ht.1 (by positivity)
    show dist (Θf h₁ t) (Θf h₂ t) ≤ 1 / 2 * D
    rw [dist_eq_norm]
    have e : Θf h₁ t - Θf h₂ t = Real.exp (-(l * ((t : ℝ) - a))) •
        ∫ s in a..(t : ℝ), (f s (lift h₁ s) - f s (lift h₂ s)) := by
      simp only [Θf]
      rw [← smul_sub, intervalIntegral.integral_sub ((hFc h₁).intervalIntegrable _ _)
        ((hFc h₂).intervalIntegrable _ _)]
      congr 1; abel
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(l * ((t : ℝ) - a))) * ‖∫ s in a..(t : ℝ), (f s (lift h₁ s) - f s (lift h₂ s))‖
        ≤ Real.exp (-(l * ((t : ℝ) - a))) * (K * D * Real.exp (l * ((t : ℝ) - a)) / l) :=
          mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
      _ = K / l * D := by rw [Real.exp_neg]; field_simp
      _ ≤ 1 / 2 * D := by
          apply mul_le_mul_of_nonneg_right _ hD
          rw [div_le_iff₀ hl]; linarith
  have hC : ContractingWith (1 / 2 : ℝ≥0) Θ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun h₁ h₂ => ?_⟩
    have := hcontr h₁ h₂
    simpa using this
  set h0 := ContractingWith.fixedPoint Θ hC
  have hfix : Θ h0 = h0 := ContractingWith.fixedPoint_isFixedPt hC
  refine ⟨lift h0, hlift h0, fun t ht => ?_⟩
  have hPt : P t = ⟨t, ht⟩ := by simp [P, projIcc_of_mem hab ht]
  have h1 : h0 ⟨t, ht⟩ = Θf h0 ⟨t, ht⟩ := by
    have := congrArg (fun h : C(Icc a b, E) => h ⟨t, ht⟩) hfix
    exact this.symm
  show Real.exp (l * ((P t : ℝ) - a)) • h0 (P t) = _
  rw [hPt, h1]
  show Real.exp (l * (t - a)) • (Real.exp (-(l * (t - a))) • (x0 + ∫ s in a..t, f s (lift h0 s))) = _
  rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

/-- the solution solves the ODE -/
theorem exists_solution_deriv {f : ℝ → E → E} (hfc : Continuous (Function.uncurry f)) {K : ℝ≥0}
    (hK : ∀ t, LipschitzWith K (f t)) {a b : ℝ} (hab : a ≤ b) (x0 : E) :
    ∃ x : ℝ → E, Continuous x ∧ x a = x0 ∧
      ∀ t ∈ Ioo a b, HasDerivAt x (f t (x t)) t := by
  obtain ⟨x, hxc, hx⟩ := exists_solution hfc hK hab x0
  refine ⟨x, hxc, by simpa using hx a ⟨le_rfl, hab⟩, fun t ht => ?_⟩
  have hc : Continuous fun s => f s (x s) := hfc.comp (continuous_id.prodMk hxc)
  have hI := (hc.integral_hasStrictDerivAt a t).hasDerivAt
  refine (hI.const_add x0).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact hx s ⟨hs.1.le, hs.2.le⟩

/-- the solution solves the ODE, with one-sided derivatives on `[a, b)` -/
theorem exists_solution_within {f : ℝ → E → E} (hfc : Continuous (Function.uncurry f)) {K : ℝ≥0}
    (hK : ∀ t, LipschitzWith K (f t)) {a b : ℝ} (hab : a ≤ b) (x0 : E) :
    ∃ x : ℝ → E, Continuous x ∧ x a = x0 ∧
      ∀ t ∈ Ico a b, HasDerivWithinAt x (f t (x t)) (Ici t) t := by
  obtain ⟨x, hxc, hx⟩ := exists_solution hfc hK hab x0
  refine ⟨x, hxc, by simpa using hx a ⟨le_rfl, hab⟩, fun t ht => ?_⟩
  have hc : Continuous fun s => f s (x s) := hfc.comp (continuous_id.prodMk hxc)
  have hI := ((hc.integral_hasStrictDerivAt a t).hasDerivAt.const_add x0).hasDerivWithinAt
    (s := Icc a b)
  have h2 : HasDerivWithinAt x (f t (x t)) (Icc a b) t :=
    hI.congr (fun s hs => hx s hs) (hx t (Ico_subset_Icc_self ht))
  exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

end InverseProblemsLean.ODE
