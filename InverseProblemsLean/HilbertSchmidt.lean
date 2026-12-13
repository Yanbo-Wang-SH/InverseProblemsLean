/-
  Hilbert–Schmidt 型算子的紧性：
  设 F 为复 Banach 空间，ψ : ℕ → F 满足 ∑ ‖ψ_n‖² < ∞，则
      Q : ℓ²(ℕ) → F，Q b = ∑ b_n ψ_n
  是有界线性算子，‖Q b‖ ≤ (∑‖ψ_n‖²)^{1/2} ‖b‖，并且 Q 是紧算子
  （有限秩算子 Q_N = ∑_{n<N} b_n ψ_n 在算子范数下收敛到 Q）。
-/
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter Topology

namespace InverseProblemsLean.HS

noncomputable section

open scoped ENNReal

abbrev L2 := lp (fun _ : ℕ => ℂ) 2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

lemma two_toReal : ((2 : ℝ≥0∞)).toReal = 2 := by norm_num

lemma l2_summable (b : L2) : Summable (fun n => ‖b n‖ ^ (2:ℝ)) := by
  have := (lp.memℓp b).summable (by rw [two_toReal]; norm_num)
  simpa [two_toReal] using this

lemma l2_norm_eq (b : L2) : ‖b‖ = (∑' n, ‖b n‖ ^ (2:ℝ)) ^ (1 / (2:ℝ)) := by
  have := lp.norm_eq_tsum_rpow (by rw [two_toReal]; norm_num) b
  simpa [two_toReal] using this

/-- Hölder（p = q = 2）在任意平移后的形式。 -/
lemma holder_tail (b : L2) {ψ : ℕ → F} (hψ : Summable fun n => ‖ψ n‖ ^ (2:ℝ)) (N : ℕ) :
    Summable (fun n => ‖b (n + N)‖ * ‖ψ (n + N)‖) ∧
    ∑' n, ‖b (n + N)‖ * ‖ψ (n + N)‖ ≤ ‖b‖ * (∑' n, ‖ψ (n + N)‖ ^ (2:ℝ)) ^ (1 / (2:ℝ)) := by
  have hb := l2_summable b
  have hbN : Summable (fun n => ‖b (n + N)‖ ^ (2:ℝ)) := (summable_nat_add_iff N).mpr hb
  have hψN : Summable (fun n => ‖ψ (n + N)‖ ^ (2:ℝ)) := (summable_nat_add_iff N).mpr hψ
  have hs := Real.summable_mul_of_Lp_Lq_of_nonneg Real.HolderConjugate.two_two
    (fun n => norm_nonneg (b (n + N))) (fun n => norm_nonneg (ψ (n + N))) hbN hψN
  refine ⟨hs, ?_⟩
  have hi := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (fun n => norm_nonneg (b (n + N))) (fun n => norm_nonneg (ψ (n + N))) hbN hψN
  refine hi.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [l2_norm_eq b]
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  have := Summable.sum_add_tsum_nat_add N hb
  have h0 : 0 ≤ ∑ i ∈ Finset.range N, ‖b i‖ ^ (2:ℝ) :=
    Finset.sum_nonneg (fun i _ => by positivity)
  linarith

lemma summable_smul (b : L2) {ψ : ℕ → F} (hψ : Summable fun n => ‖ψ n‖ ^ (2:ℝ)) :
    Summable (fun n => b n • ψ n) := by
  have h := (holder_tail b hψ 0).1
  simp only [add_zero] at h
  exact Summable.of_norm_bounded h (fun n => by rw [norm_smul])

lemma norm_tsum_le (b : L2) {ψ : ℕ → F} (hψ : Summable fun n => ‖ψ n‖ ^ (2:ℝ)) (N : ℕ) :
    ‖∑' n, b (n + N) • ψ (n + N)‖ ≤ ‖b‖ * (∑' n, ‖ψ (n + N)‖ ^ (2:ℝ)) ^ (1 / (2:ℝ)) := by
  obtain ⟨hs, hle⟩ := holder_tail b hψ N
  have hsn : Summable (fun n => ‖b (n + N) • ψ (n + N)‖) := by
    simpa [norm_smul] using hs
  calc ‖∑' n, b (n + N) • ψ (n + N)‖ ≤ ∑' n, ‖b (n + N) • ψ (n + N)‖ := norm_tsum_le_tsum_norm hsn
    _ = ∑' n, ‖b (n + N)‖ * ‖ψ (n + N)‖ := by simp [norm_smul]
    _ ≤ _ := hle

/-- 算子 `Q b = ∑ b_n ψ_n`。 -/
def hsOp (ψ : ℕ → F) (hψ : Summable fun n => ‖ψ n‖ ^ (2:ℝ)) : L2 →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun b => ∑' n, b n • ψ n
      map_add' := by
        intro b c
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (summable_smul b hψ).tsum_add (summable_smul c hψ)
      map_smul' := by
        intro r b
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]
        exact tsum_const_smul'' r }
    ((∑' n, ‖ψ n‖ ^ (2:ℝ)) ^ (1 / (2:ℝ)))
    (fun b => by
      have := norm_tsum_le b hψ 0
      simp only [add_zero] at this
      simpa [mul_comm] using this)

lemma hsOp_apply (ψ : ℕ → F) (hψ : Summable fun n => ‖ψ n‖ ^ (2:ℝ)) (b : L2) :
    hsOp ψ hψ b = ∑' n, b n • ψ n := rfl

/-- 坐标泛函。 -/
def evalCLM (n : ℕ) : L2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun b => b n
      map_add' := fun b c => by simp
      map_smul' := fun r b => by simp }
    1 (fun b => by
      rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) b n)

lemma evalCLM_apply (n : ℕ) (b : L2) : evalCLM n b = b n := rfl

/-- 有限秩截断。 -/
def truncOp (ψ : ℕ → F) (N : ℕ) : L2 →L[ℂ] F :=
  ∑ n ∈ Finset.range N, (ContinuousLinearMap.toSpanSingleton ℂ (ψ n)).comp (evalCLM n)

lemma truncOp_apply (ψ : ℕ → F) (N : ℕ) (b : L2) :
    truncOp ψ N b = ∑ n ∈ Finset.range N, b n • ψ n := by
  simp [truncOp, evalCLM_apply]

lemma truncOp_compact (ψ : ℕ → F) (N : ℕ) : IsCompactOperator (truncOp ψ N) := by
  induction N with
  | zero => simpa [truncOp] using (isCompactOperator_zero : IsCompactOperator (0 : L2 → F))
  | succ N ih =>
    have h1 : IsCompactOperator ((ContinuousLinearMap.toSpanSingleton ℂ (ψ N)) ∘ (evalCLM N)) :=
      (isCompactOperator_of_locallyCompactSpace_dom (evalCLM N)).clm_comp _
    have e : (truncOp ψ (N + 1) : L2 → F) = (truncOp ψ N : L2 → F)
        + ((ContinuousLinearMap.toSpanSingleton ℂ (ψ N)) ∘ (evalCLM N)) := by
      funext b
      simp [truncOp, Finset.sum_range_succ]
    rw [e]; exact ih.add h1

/-- **Hilbert–Schmidt 型算子是紧算子**。 -/
theorem hsOp_compact (ψ : ℕ → F) (hψ : Summable fun n => ‖ψ n‖ ^ (2:ℝ)) :
    IsCompactOperator (hsOp ψ hψ) := by
  refine isCompactOperator_of_tendsto (l := atTop) (F := fun N => truncOp ψ N) ?_
    (Eventually.of_forall (truncOp_compact ψ))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have htail : Tendsto (fun N => (∑' n, ‖ψ (n + N)‖ ^ (2:ℝ)) ^ (1 / (2:ℝ))) atTop (𝓝 0) := by
    have := (tendsto_sum_nat_add (fun n => ‖ψ n‖ ^ (2:ℝ))).rpow_const (p := 1 / (2:ℝ))
      (Or.inr (by norm_num))
    simpa [Real.zero_rpow (by norm_num : (1 / (2:ℝ)) ≠ 0)] using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htail
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun b => ?_)
  rw [ContinuousLinearMap.sub_apply, truncOp_apply, hsOp_apply,
    ← Summable.sum_add_tsum_nat_add N (summable_smul b hψ), sub_add_cancel_left, norm_neg]
  rw [mul_comm]
  exact norm_tsum_le b hψ N

end

end InverseProblemsLean.HS
