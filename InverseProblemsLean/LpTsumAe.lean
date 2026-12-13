import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Identifying an `Lᵖ`-sum with the pointwise sum

If `Σ fₙ` converges in `Lᵖ` and, for a.e. `x`, the partial sums `Σ_{n<N} fₙ(x)` converge to
`g x`, then the `Lᵖ`-sum equals `g` a.e. (a subsequence of the partial sums converges a.e.). -/

open MeasureTheory Filter Topology Finset

namespace InverseProblemsLean.LpTsum

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  {p : ENNReal} [Fact (1 ≤ p)]

lemma coeFn_finset_sum (f : ℕ → Lp E p μ) (s : Finset ℕ) :
    ⇑(∑ n ∈ s, f n) =ᵐ[μ] fun x => ∑ n ∈ s, (f n : α → E) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun _ => rfl)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [ih] with x hx
    simp only [Pi.add_apply, hx]

theorem tsum_ae_eq {f : ℕ → Lp E p μ} (hs : Summable f) {g : α → E}
    (hg : ∀ᵐ x ∂μ, Tendsto (fun N => ∑ n ∈ range N, (f n : α → E) x) atTop (𝓝 (g x))) :
    ⇑(∑' n, f n) =ᵐ[μ] g := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos (Fact.out : 1 ≤ p)).ne'
  have hT := hs.hasSum.tendsto_sum_nat
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hT
  have hM : TendstoInMeasure μ (fun N => ⇑(∑ n ∈ range N, f n)) atTop ⇑(∑' n, f n) :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 hT
  obtain ⟨ns, hns, hae⟩ := hM.exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂μ, ∀ N, (⇑(∑ n ∈ range N, f n)) x = ∑ n ∈ range N, (f n : α → E) x :=
    ae_all_iff.2 fun N => coeFn_finset_sum f (range N)
  filter_upwards [hae, hall, hg] with x h1 h2 h3
  have h4 : Tendsto (fun i => ∑ n ∈ range (ns i), (f n : α → E) x) atTop (𝓝 (g x)) :=
    h3.comp hns.tendsto_atTop
  simp only [h2] at h1
  exact tendsto_nhds_unique h1 h4

end InverseProblemsLean.LpTsum
