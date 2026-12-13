/-
  Bessel 型算子（Riesz 序列的综合算子）：设 F 为复 Banach 空间，ψ : ℕ → F 满足
      ‖Σ_{n∈s} θ_n ψ_n‖² ≤ C Σ_{n∈s} |θ_n|²   （对一切有限集 s 与系数 θ），
  则 P b = Σ b_n ψ_n 在 ℓ² 上收敛，定义有界线性算子，‖P b‖² ≤ C‖b‖²；
  若另有有限和下界 c Σ_s |θ_n|² ≤ ‖Σ_s θ_n ψ_n‖²，则 c‖b‖² ≤ ‖P b‖²。
  （Ingham 不等式 ⇒ 指数族 e^{-iω_n t} 在 L²(0,T) 上给出这样的算子。）
-/
import InverseProblemsLean.HilbertSchmidt

open Filter Topology

namespace InverseProblemsLean.HS

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

lemma l2_summable_sq (b : L2) : Summable (fun n => ‖b n‖ ^ 2) := by
  simpa only [Real.rpow_two] using l2_summable b

lemma l2_norm_sq (b : L2) : ‖b‖ ^ 2 = ∑' n, ‖b n‖ ^ 2 := by
  rw [l2_norm_eq b, ← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun n => by positivity)]
  norm_num

variable {ψ : ℕ → F} {C : ℝ}

lemma bessel_summable (hC : 0 ≤ C)
    (hB : ∀ (s : Finset ℕ) (θ : ℕ → ℂ), ‖∑ n ∈ s, θ n • ψ n‖ ^ 2 ≤ C * ∑ n ∈ s, ‖θ n‖ ^ 2)
    (b : L2) : Summable (fun n => b n • ψ n) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have hg := l2_summable_sq b
  rw [summable_iff_vanishing_norm] at hg
  obtain ⟨s, hs⟩ := hg (ε ^ 2 / (C + 1)) (by positivity)
  refine ⟨s, fun t ht => ?_⟩
  have h1 := hs t ht
  have h0 : 0 ≤ ∑ n ∈ t, ‖b n‖ ^ 2 := Finset.sum_nonneg fun n _ => by positivity
  rw [Real.norm_of_nonneg h0] at h1
  have h2 := hB t (fun n => b n)
  have h3 : C * ∑ n ∈ t, ‖b n‖ ^ 2 < ε ^ 2 := by
    calc C * ∑ n ∈ t, ‖b n‖ ^ 2 ≤ (C + 1) * ∑ n ∈ t, ‖b n‖ ^ 2 := by nlinarith
      _ < (C + 1) * (ε ^ 2 / (C + 1)) := by gcongr
      _ = ε ^ 2 := by field_simp
  have h4 : ‖∑ n ∈ t, b n • ψ n‖ ^ 2 < ε ^ 2 := h2.trans_lt h3
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (by norm_num)).1 h4

lemma bessel_norm_sq_le (hC : 0 ≤ C)
    (hB : ∀ (s : Finset ℕ) (θ : ℕ → ℂ), ‖∑ n ∈ s, θ n • ψ n‖ ^ 2 ≤ C * ∑ n ∈ s, ‖θ n‖ ^ 2)
    (b : L2) : ‖∑' n, b n • ψ n‖ ^ 2 ≤ C * ‖b‖ ^ 2 := by
  have hs := (bessel_summable hC hB b).hasSum.tendsto_sum_nat
  have hlim : Tendsto (fun N => ‖∑ n ∈ Finset.range N, b n • ψ n‖ ^ 2) atTop
      (𝓝 (‖∑' n, b n • ψ n‖ ^ 2)) := ((continuous_norm.pow 2).tendsto _).comp hs
  refine le_of_tendsto hlim (Eventually.of_forall fun N => ?_)
  rw [l2_norm_sq]
  refine (hB _ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact (l2_summable_sq b).sum_le_tsum _ (fun n _ => by positivity)

omit [CompleteSpace F] in
lemma bessel_norm_sq_ge {c : ℝ}
    (hc : ∀ (s : Finset ℕ) (θ : ℕ → ℂ), c * ∑ n ∈ s, ‖θ n‖ ^ 2 ≤ ‖∑ n ∈ s, θ n • ψ n‖ ^ 2)
    (hsum : ∀ b : L2, Summable (fun n => b n • ψ n)) (b : L2) :
    c * ‖b‖ ^ 2 ≤ ‖∑' n, b n • ψ n‖ ^ 2 := by
  have hs := (hsum b).hasSum.tendsto_sum_nat
  have hlim : Tendsto (fun N => ‖∑ n ∈ Finset.range N, b n • ψ n‖ ^ 2) atTop
      (𝓝 (‖∑' n, b n • ψ n‖ ^ 2)) := ((continuous_norm.pow 2).tendsto _).comp hs
  have hl : Tendsto (fun N => c * ∑ n ∈ Finset.range N, ‖b n‖ ^ 2) atTop (𝓝 (c * ‖b‖ ^ 2)) := by
    rw [l2_norm_sq]; exact ((l2_summable_sq b).hasSum.tendsto_sum_nat).const_mul c
  exact le_of_tendsto_of_tendsto' hl hlim fun N => hc _ _

/-- the synthesis operator `b ↦ Σ b_n ψ_n` of a Bessel family. -/
def besselOp (ψ : ℕ → F) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ (s : Finset ℕ) (θ : ℕ → ℂ), ‖∑ n ∈ s, θ n • ψ n‖ ^ 2 ≤ C * ∑ n ∈ s, ‖θ n‖ ^ 2) :
    L2 →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun b => ∑' n, b n • ψ n
      map_add' := by
        intro b c
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (bessel_summable hC hB b).tsum_add (bessel_summable hC hB c)
      map_smul' := by
        intro r b
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]
        exact tsum_const_smul'' r }
    (Real.sqrt C)
    (fun b => by
      have h := bessel_norm_sq_le hC hB b
      have : ‖∑' n, b n • ψ n‖ ≤ Real.sqrt (C * ‖b‖ ^ 2) :=
        Real.le_sqrt_of_sq_le h
      rwa [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _)] at this)

lemma besselOp_apply (hC : 0 ≤ C)
    (hB : ∀ (s : Finset ℕ) (θ : ℕ → ℂ), ‖∑ n ∈ s, θ n • ψ n‖ ^ 2 ≤ C * ∑ n ∈ s, ‖θ n‖ ^ 2)
    (b : L2) : besselOp ψ C hC hB b = ∑' n, b n • ψ n := rfl

/-- a Riesz family: the synthesis operator is bounded below. -/
theorem besselOp_lower (hC : 0 ≤ C)
    (hB : ∀ (s : Finset ℕ) (θ : ℕ → ℂ), ‖∑ n ∈ s, θ n • ψ n‖ ^ 2 ≤ C * ∑ n ∈ s, ‖θ n‖ ^ 2)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ (s : Finset ℕ) (θ : ℕ → ℂ), c * ∑ n ∈ s, ‖θ n‖ ^ 2 ≤ ‖∑ n ∈ s, θ n • ψ n‖ ^ 2)
    (b : L2) : Real.sqrt c * ‖b‖ ≤ ‖besselOp ψ C hC hB b‖ := by
  have h := bessel_norm_sq_ge hc (bessel_summable hC hB) b
  rw [besselOp_apply]
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_mul hc0, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

end

end InverseProblemsLean.HS
