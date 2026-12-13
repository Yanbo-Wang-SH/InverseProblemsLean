/-
  紧性—唯一性论证：
  P 有下界 ‖Px‖ ≥ c‖x‖，Q 紧，P + Q 单射，E 完备 ⇒ P + Q 有下界。
-/
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter Topology Metric

namespace InverseProblemsLean

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem bounded_below_of_compact_perturbation (P Q : E →L[𝕜] F) {c : ℝ} (hc : 0 < c)
    (hP : ∀ x, c * ‖x‖ ≤ ‖P x‖) (hQ : IsCompactOperator Q)
    (hinj : ∀ x, P x + Q x = 0 → x = 0) :
    ∃ c' > 0, ∀ x, c' * ‖x‖ ≤ ‖P x + Q x‖ := by
  by_contra hcon
  push_neg at hcon
  -- 单位向量序列 u n，‖(P+Q) u n‖ < 1/(n+1)
  have hseq : ∀ n : ℕ, ∃ u : E, ‖u‖ = 1 ∧ ‖P u + Q u‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨x, hx⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
    have hx0 : x ≠ 0 := by
      rintro rfl; simp at hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    refine ⟨((‖x‖ : 𝕜))⁻¹ • x, ?_, ?_⟩
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hxn.ne']
    · rw [map_smul, map_smul, ← smul_add, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm]
      rw [inv_mul_lt_iff₀ hxn]; linarith [mul_comm (1 / ((n : ℝ) + 1)) ‖x‖]
  choose u hu1 hu2 using hseq
  -- Q u n 落在紧集中
  obtain ⟨K, hK, hQK⟩ := (hQ : IsCompactOperator (Q : E →ₗ[𝕜] F)).image_closedBall_subset_compact 1
  have hmem : ∀ n, Q (u n) ∈ K := fun n =>
    hQK ⟨u n, by simp [hu1 n], rfl⟩
  obtain ⟨y, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  -- (P+Q) u (φ k) → 0
  have hT0 : Tendsto (fun k => P (u (φ k)) + Q (u (φ k))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => (hu2 (φ k)).le) ?_
    have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact this.comp hφ.tendsto_atTop
  have hPlim : Tendsto (fun k => P (u (φ k))) atTop (𝓝 (0 - y)) := by
    have := hT0.sub hlim
    refine this.congr fun k => ?_
    simp
  -- u ∘ φ 是 Cauchy 列
  have hcauchy : CauchySeq (fun k => u (φ k)) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff'.mp hPlim.cauchySeq) (c * ε) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [dist_eq_norm, ← map_sub] at h1
    have h2 := hP (u (φ n) - u (φ N))
    rw [dist_eq_norm]
    nlinarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx1 : ‖x‖ = 1 := by
    have := (continuous_norm.tendsto x).comp hx
    have h' : Tendsto (fun k => ‖u (φ k)‖) atTop (𝓝 1) := by
      simp only [hu1]; exact tendsto_const_nhds
    exact tendsto_nhds_unique this h'
  have hTx : P x + Q x = 0 := by
    have : Tendsto (fun k => P (u (φ k)) + Q (u (φ k))) atTop (𝓝 (P x + Q x)) :=
      ((P.continuous.tendsto x).comp hx).add ((Q.continuous.tendsto x).comp hx)
    exact tendsto_nhds_unique this hT0
  have := hinj x hTx
  rw [this, norm_zero] at hx1
  exact zero_ne_one hx1

end InverseProblemsLean
