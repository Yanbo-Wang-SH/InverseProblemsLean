import InverseProblemsLean.FIO.Parametrix

/-!
# Differentiating `τ ↦ ∫ G(τ, x) φ(x) dx` (compact `x`-support)

`G` smooth on `(−T, T) × V`, `G(τ, x) = 0` for `x ∉ K` (`K ⊆ V` compact, `V` open), `φ` continuous
on `V`: then `d/dτ ∫ G(τ,x) φ(x) dx = ∫ ∂_τG(τ,x) φ(x) dx` (`pint_hasDerivAt`).
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `∂_τ G` -/
noncomputable def Gt (G : ℝ × E → ℂ) (q : ℝ × E) : ℂ := fderiv ℝ G q ((1 : ℝ), (0 : E))

variable {T : ℝ} {V K : Set E} {G : ℝ × E → ℂ} {φ : E → ℂ}

lemma Gt_smooth (hV : IsOpen V) (hG : ContDiffOn ℝ ∞ G (Ioo (-T) T ×ˢ V)) :
    ContDiffOn ℝ ∞ (Gt G) (Ioo (-T) T ×ˢ V) :=
  (hG.fderiv_of_isOpen (isOpen_Ioo.prod hV) (by simp)).clm_apply contDiffOn_const

lemma Gt_vanish (hK : IsCompact K) (hG0 : ∀ τ x, x ∉ K → G (τ, x) = 0) :
    ∀ τ x, x ∉ K → Gt G (τ, x) = 0 := by
  intro τ x hx
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Kᶜ) := isOpen_univ.prod hK.isClosed.isOpen_compl
  have hev : G =ᶠ[𝓝 (τ, x)] fun _ => 0 :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨mem_univ _, hx⟩) fun q hq => by
      rw [show q = (q.1, q.2) from rfl]; exact hG0 q.1 q.2 hq.2
  simp [Gt, hev.fderiv_eq]

lemma pint_cont (hV : IsOpen V) (hKV : K ⊆ V) (hK : IsCompact K)
    (hG : ContDiffOn ℝ ∞ G (Ioo (-T) T ×ˢ V)) (hG0 : ∀ τ x, x ∉ K → G (τ, x) = 0)
    (hφ : ContinuousOn φ V) {τ : ℝ} (hτ : τ ∈ Ioo (-T) T) :
    Continuous fun x => G (τ, x) * φ x := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ K
  · have hxV := hKV hx
    have h1 : ContinuousAt (fun x => G (τ, x)) x :=
      (hG.continuousOn.continuousAt ((isOpen_Ioo.prod hV).mem_nhds ⟨hτ, hxV⟩)).comp (by fun_prop)
    exact h1.mul (hφ.continuousAt (hV.mem_nhds hxV))
  · have hev : (fun x => G (τ, x) * φ x) =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => by
        simp [hG0 τ y hy]
    exact (continuousAt_const).congr hev.symm

/-- **differentiation under the integral sign** -/
theorem pint_hasDerivAt (hV : IsOpen V) (hKV : K ⊆ V) (hK : IsCompact K)
    (hG : ContDiffOn ℝ ∞ G (Ioo (-T) T ×ˢ V)) (hG0 : ∀ τ x, x ∉ K → G (τ, x) = 0)
    (hφ : ContinuousOn φ V) {τ : ℝ} (hτ : τ ∈ Ioo (-T) T) :
    HasDerivAt (fun τ => ∫ x, G (τ, x) * φ x) (∫ x, Gt G (τ, x) * φ x) τ := by
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, Icc (τ - δ) (τ + δ) ⊆ Ioo (-T) T := by
    have h1 : 0 < τ + T := by linarith [hτ.1]
    have h2 : 0 < T - τ := by linarith [hτ.2]
    set m := min (τ + T) (T - τ) with hm
    have hm0 : 0 < m := lt_min h1 h2
    have hm1 : m ≤ τ + T := min_le_left _ _
    have hm2 : m ≤ T - τ := min_le_right _ _
    refine ⟨m / 2, half_pos hm0, fun s hs => ⟨?_, ?_⟩⟩
    · linarith [hs.1]
    · linarith [hs.2]
  have hS : Icc (τ - δ) (τ + δ) ∈ 𝓝 τ := Icc_mem_nhds (by linarith) (by linarith)
  have hGt := Gt_smooth hV hG
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hGt.continuousOn.mono (prod_mono hδs hKV))
  obtain ⟨Mφ, hMφ⟩ := hK.exists_bound_of_continuousOn (hφ.mono hKV)
  set bound : E → ℝ := K.indicator fun _ => M * Mφ
  have hbi : Integrable bound volume :=
    (integrableOn_const (hK.measure_lt_top).ne).integrable_indicator hK.isClosed.measurableSet
  have hcont : ∀ s ∈ Ioo (-T) T, Continuous fun x => G (s, x) * φ x := fun s hs =>
    pint_cont hV hKV hK hG hG0 hφ hs
  have hcont' : Continuous fun x => Gt G (τ, x) * φ x :=
    pint_cont hV hKV hK hGt (Gt_vanish hK hG0) hφ hτ
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (bound := bound)
    (F := fun s x => G (s, x) * φ x) (F' := fun s x => Gt G (s, x) * φ x) hS ?_ ?_
    hcont'.aestronglyMeasurable ?_ hbi ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs
    exact (hcont s hs).aestronglyMeasurable
  · exact (hcont τ hτ).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx => by simp [hG0 τ x hx])
  · refine Eventually.of_forall fun x s hs => ?_
    by_cases hx : x ∈ K
    · simp only [bound, indicator_of_mem hx, norm_mul]
      exact mul_le_mul (hM (s, x) ⟨hs, hx⟩) (hMφ x hx) (norm_nonneg _)
        ((norm_nonneg _).trans (hM (s, x) ⟨hs, hx⟩))
    · simp [bound, indicator_of_notMem hx, Gt_vanish hK hG0 s x hx]
  · refine Eventually.of_forall fun x s hs => ?_
    by_cases hx : x ∈ K
    · have hd : DifferentiableAt ℝ G (s, x) :=
        (hG.contDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨hδs hs, hKV hx⟩)).differentiableAt (by simp)
      exact (dslice_t hd).mul_const (φ x)
    · have h0 : (fun s' => G (s', x) * φ x) = fun _ => 0 := funext fun s' => by simp [hG0 s' x hx]
      rw [h0, Gt_vanish hK hG0 s x hx, zero_mul]
      exact hasDerivAt_const _ _

end InverseProblemsLean.FIO
