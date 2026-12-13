import InverseProblemsLean.PDE.UCAux

/-!
# Unique continuation: absorbing the lower-order terms

`carleman_P`: `τ³ ∫ e^{2τΨ} v² ≤ C ∫ e^{2τΨ} (P v)²` for `v ∈ C³` supported in a small ball.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma pw_alg {e Pv Lv vv τ B G Γ γ : ℝ} {β gv gΨ gw : E}
    (hgw : gw = e • (gv + (τ * vv) • gΨ)) (hP : Pv = Lv + ⟪β, gv⟫_ℝ + γ * vv)
    (hB : ‖β‖ ≤ B) (hG : ‖gΨ‖ ≤ G) (hΓ : |γ| ≤ Γ) (hτ : 1 ≤ τ) :
    (e * Lv) ^ 2 ≤ 3 * (e * Pv) ^ 2 +
      (6 * B ^ 2 + 6 * B ^ 2 * G ^ 2 + 3 * Γ ^ 2) * (‖gw‖ ^ 2 + τ ^ 2 * (e * vv) ^ 2) := by
  have hX : e • gv = gw - (τ * (e * vv)) • gΨ := by
    rw [hgw, smul_add, smul_smul, show e * (τ * vv) = τ * (e * vv) by ring]; abel
  have hXn : ‖e • gv‖ ≤ ‖gw‖ + |τ * (e * vv)| * G := by
    rw [hX]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hG (abs_nonneg _)
  have hX2 : ‖e • gv‖ ^ 2 ≤ 2 * ‖gw‖ ^ 2 + 2 * τ ^ 2 * (e * vv) ^ 2 * G ^ 2 := by
    have h0 : 0 ≤ ‖e • gv‖ := norm_nonneg _
    have h1 : ‖e • gv‖ ^ 2 ≤ (‖gw‖ + |τ * (e * vv)| * G) ^ 2 := pow_le_pow_left₀ h0 hXn 2
    have h2 : (|τ * (e * vv)| * G) ^ 2 = τ ^ 2 * (e * vv) ^ 2 * G ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    nlinarith [sq_nonneg (‖gw‖ - |τ * (e * vv)| * G)]
  have hI : ⟪β, e • gv⟫_ℝ ^ 2 ≤ B ^ 2 * ‖e • gv‖ ^ 2 := by
    have h := abs_real_inner_le_norm β (e • gv)
    have hb0 : 0 ≤ ‖β‖ := norm_nonneg _
    calc ⟪β, e • gv⟫_ℝ ^ 2 = |⟪β, e • gv⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖β‖ * ‖e • gv‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ ≤ (B * ‖e • gv‖) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)
      _ = B ^ 2 * ‖e • gv‖ ^ 2 := by ring
  have hγ2 : γ ^ 2 ≤ Γ ^ 2 := by
    rw [← sq_abs γ]; exact pow_le_pow_left₀ (abs_nonneg _) hΓ 2
  have hL : e * Lv = e * Pv - ⟪β, e • gv⟫_ℝ - γ * (e * vv) := by
    rw [hP, inner_smul_right]; ring
  have h3 : (e * Lv) ^ 2 ≤ 3 * (e * Pv) ^ 2 + 3 * ⟪β, e • gv⟫_ℝ ^ 2 + 3 * (γ ^ 2 * (e * vv) ^ 2) := by
    rw [hL]
    nlinarith [sq_nonneg (e * Pv + ⟪β, e • gv⟫_ℝ), sq_nonneg (e * Pv + γ * (e * vv)),
      sq_nonneg (⟪β, e • gv⟫_ℝ - γ * (e * vv))]
  have hτ2 : 1 ≤ τ ^ 2 := by nlinarith
  have hw0 : 0 ≤ (e * vv) ^ 2 := sq_nonneg _
  have hγw : γ ^ 2 * (e * vv) ^ 2 ≤ Γ ^ 2 * (τ ^ 2 * (e * vv) ^ 2) := by
    have : Γ ^ 2 * (e * vv) ^ 2 ≤ Γ ^ 2 * (τ ^ 2 * (e * vv) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right hγ2 hw0]
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg _
  have hBX : B ^ 2 * ‖e • gv‖ ^ 2 ≤ B ^ 2 * (2 * ‖gw‖ ^ 2 + 2 * τ ^ 2 * (e * vv) ^ 2 * G ^ 2) :=
    mul_le_mul_of_nonneg_left hX2 hB2
  have hn1 : 0 ≤ (6 * B ^ 2 * G ^ 2 + 3 * Γ ^ 2) * ‖gw‖ ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hn2 : 0 ≤ B ^ 2 * (τ ^ 2 * (e * vv) ^ 2) := mul_nonneg hB2 (by positivity)
  have e1 : B ^ 2 * (2 * ‖gw‖ ^ 2 + 2 * τ ^ 2 * (e * vv) ^ 2 * G ^ 2) =
      2 * B ^ 2 * ‖gw‖ ^ 2 + 2 * (B ^ 2 * G ^ 2) * (τ ^ 2 * (e * vv) ^ 2) := by ring
  have e2 : (6 * B ^ 2 + 6 * B ^ 2 * G ^ 2 + 3 * Γ ^ 2) * (‖gw‖ ^ 2 + τ ^ 2 * (e * vv) ^ 2) =
      6 * B ^ 2 * ‖gw‖ ^ 2 + (6 * B ^ 2 * G ^ 2 + 3 * Γ ^ 2) * ‖gw‖ ^ 2 +
        6 * (B ^ 2 * (τ ^ 2 * (e * vv) ^ 2)) + 6 * (B ^ 2 * G ^ 2) * (τ ^ 2 * (e * vv) ^ 2) +
        3 * (Γ ^ 2 * (τ ^ 2 * (e * vv) ^ 2)) := by ring
  rw [e2]; rw [e1] at hBX
  linarith

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

lemma integrable_of_vanish {f : E → ℝ} {s : Set E} (hf : Continuous f) (hs : IsCompact s)
    (h : ∀ x, x ∉ s → f x = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hs h)

/-- the Carleman estimate for `P`, lower-order terms absorbed -/
theorem carleman_P {a : E → E →L[ℝ] E} (hsym : ∀ x u v, ⟪a x u, v⟫_ℝ = ⟪u, a x v⟫_ℝ)
    (ha : ContDiff ℝ 3 a) {Ψ : E → ℝ} (hΨ : ContDiff ℝ 4 Ψ) (q : E)
    (hpc : ∀ (ζ : E) (t : ℝ), (ζ, t) ≠ 0 → ⟪a q ζ, ζ⟫_ℝ - t ^ 2 * qf a Ψ q = 0 →
      ⟪a q (gradv Ψ q), ζ⟫_ℝ = 0 → 0 < Gf a Ψ q ζ + t ^ 2 * Gf a Ψ q (gradv Ψ q))
    {β : E → E} {γ : E → ℝ} (hβ : Continuous β) (hγ : Continuous γ) :
    ∃ r C τ₁ : ℝ, 0 < r ∧ 0 ≤ C ∧ 1 ≤ τ₁ ∧ ∀ τ : ℝ, τ₁ ≤ τ → ∀ v : E → ℝ, ContDiff ℝ 3 v →
      tsupport v ⊆ ball q r →
      τ ^ 3 * ∫ x, (Real.exp (τ * Ψ x) * v x) ^ 2 ≤
        C * ∫ x, (Real.exp (τ * Ψ x) * Pop a β γ v x) ^ 2 := by
  obtain ⟨r, C, τ₀, hr, hC, hcar⟩ := carleman_v hsym ha hΨ q hpc
  have hK := isCompact_closedBall q r
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hβ.continuousOn
  obtain ⟨Γ, hΓ⟩ := hK.exists_bound_of_continuousOn hγ.continuousOn
  obtain ⟨G, hG⟩ := hK.exists_bound_of_continuousOn
    (contDiff_gradv (n := 3) hΨ).continuous.continuousOn
  obtain ⟨K, hKdef⟩ : ∃ K, K = 6 * B ^ 2 + 6 * B ^ 2 * G ^ 2 + 3 * Γ ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  refine ⟨r, 6 * C, max (max τ₀ 1) (2 * C * K), hr, by positivity,
    le_max_of_le_left (le_max_right _ _), fun τ hτ v hv hsupp => ?_⟩
  have hτ0 : τ₀ ≤ τ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hτ
  have hτ1 : 1 ≤ τ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hτ
  have hτK : 2 * C * K ≤ τ := le_trans (le_max_right _ _) hτ
  have hvd : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hΨd : Differentiable ℝ Ψ := hΨ.differentiable (by norm_num)
  have hnot : ∀ x, x ∉ closedBall q r → x ∉ tsupport v := fun x hx h =>
    hx (ball_subset_closedBall (hsupp h))
  have hz : ∀ x, x ∉ tsupport v → v x = 0 ∧ gradv v x = 0 ∧ Lop a v x = 0 ∧
      Pop a β γ v x = 0 := fun x hx =>
    ⟨(vanish_of_notMem (a := a) (Ψ := Ψ) (τ := τ) hx).1,
      (vanish_of_notMem (a := a) (Ψ := Ψ) (τ := τ) hx).2.1,
      lop_zero_of_notMem hx, pop_zero_of_notMem hx⟩
  have hpw : ∀ x, (Real.exp (τ * Ψ x) * Lop a v x) ^ 2 ≤
      3 * (Real.exp (τ * Ψ x) * Pop a β γ v x) ^ 2 +
        K * (‖gradv (fun y => Real.exp (τ * Ψ y) * v y) x‖ ^ 2 +
          τ ^ 2 * (Real.exp (τ * Ψ x) * v x) ^ 2) := by
    intro x
    by_cases hx : x ∈ tsupport v
    · have hxb : x ∈ closedBall q r := ball_subset_closedBall (hsupp hx)
      rw [hKdef]
      exact pw_alg (gradv_expmul hΨd hvd τ x) rfl (hB x hxb) (hG x hxb)
        (by simpa [Real.norm_eq_abs] using hΓ x hxb) hτ1
    · rw [(hz x hx).2.2.1, mul_zero]
      have : 0 ≤ K * (‖gradv (fun y => Real.exp (τ * Ψ y) * v y) x‖ ^ 2 +
          τ ^ 2 * (Real.exp (τ * Ψ x) * v x) ^ 2) := mul_nonneg hK0 (by positivity)
      nlinarith [sq_nonneg (Real.exp (τ * Ψ x) * Pop a β γ v x)]
  -- continuity
  have hgv : ContDiff ℝ 2 (gradv v) := contDiff_gradv (n := 2) hv
  have hLc : Continuous (Lop a v) := by
    show Continuous fun x => divg (fun y => a y (gradv v y)) x
    exact (contDiff_divg (n := 1) ((ha.of_le (by norm_num)).clm_apply hgv)).continuous
  have hPc : Continuous (Pop a β γ v) :=
    (hLc.add (hβ.inner hgv.continuous)).add (hγ.mul hv.continuous)
  have hEc : ContDiff ℝ 3 fun y => Real.exp (τ * Ψ y) :=
    Real.contDiff_exp.comp (contDiff_const.mul (hΨ.of_le (by norm_num)))
  have hw : ContDiff ℝ 3 fun y => Real.exp (τ * Ψ y) * v y := hEc.mul hv
  have hgw : Continuous (gradv fun y => Real.exp (τ * Ψ y) * v y) :=
    (contDiff_gradv (n := 2) hw).continuous
  have hgw0 : ∀ x, x ∉ tsupport v → gradv (fun y => Real.exp (τ * Ψ y) * v y) x = 0 := by
    intro x hx
    rw [gradv_expmul hΨd hvd τ x, (hz x hx).1, (hz x hx).2.1]; simp
  -- integrability
  have iL : Integrable fun x => (Real.exp (τ * Ψ x) * Lop a v x) ^ 2 :=
    integrable_of_vanish ((hEc.continuous.mul hLc).pow 2) hK
      (fun x hx => by simp [(hz x (hnot x hx)).2.2.1])
  have iP : Integrable fun x => (Real.exp (τ * Ψ x) * Pop a β γ v x) ^ 2 :=
    integrable_of_vanish ((hEc.continuous.mul hPc).pow 2) hK
      (fun x hx => by simp [(hz x (hnot x hx)).2.2.2])
  have iw2 : Integrable fun x => (Real.exp (τ * Ψ x) * v x) ^ 2 :=
    integrable_of_vanish ((hEc.continuous.mul hv.continuous).pow 2) hK
      (fun x hx => by simp [(hz x (hnot x hx)).1])
  have iW : Integrable fun x => ‖gradv (fun y => Real.exp (τ * Ψ y) * v y) x‖ ^ 2 +
      τ ^ 2 * (Real.exp (τ * Ψ x) * v x) ^ 2 :=
    integrable_of_vanish ((hgw.norm.pow 2).add (continuous_const.mul
      ((hEc.continuous.mul hv.continuous).pow 2))) hK
      (fun x hx => by simp [hgw0 x (hnot x hx), (hz x (hnot x hx)).1])
  obtain ⟨Iw, hIw⟩ : ∃ I, I = ∫ x, (‖gradv (fun y => Real.exp (τ * Ψ y) * v y) x‖ ^ 2 +
      τ ^ 2 * (Real.exp (τ * Ψ x) * v x) ^ 2) := ⟨_, rfl⟩
  have hcar' := hcar τ hτ0 v hv hsupp
  rw [← hIw] at hcar'
  have hint : ∫ x, (Real.exp (τ * Ψ x) * Lop a v x) ^ 2 ≤
      3 * (∫ x, (Real.exp (τ * Ψ x) * Pop a β γ v x) ^ 2) + K * Iw := by
    have hadd := integral_add (iP.const_mul 3) (iW.const_mul K)
    rw [integral_const_mul, integral_const_mul] at hadd
    rw [hIw, ← hadd]
    exact integral_mono iL ((iP.const_mul 3).add (iW.const_mul K)) hpw
  have hlow : τ ^ 2 * (∫ x, (Real.exp (τ * Ψ x) * v x) ^ 2) ≤ Iw := by
    rw [hIw, ← integral_const_mul]
    refine integral_mono (iw2.const_mul _) iW (fun x => ?_)
    have := sq_nonneg ‖gradv (fun y => Real.exp (τ * Ψ y) * v y) x‖
    simp only; linarith
  have hIw0 : 0 ≤ Iw := by
    rw [hIw]; exact integral_nonneg fun x => by positivity
  have h1 : τ * Iw ≤ C * (3 * (∫ x, (Real.exp (τ * Ψ x) * Pop a β γ v x) ^ 2) + K * Iw) := hcar'.trans (mul_le_mul_of_nonneg_left hint hC)
  have h2 : C * K * Iw ≤ τ / 2 * Iw := mul_le_mul_of_nonneg_right (by linarith) hIw0
  have h3 : τ * (τ ^ 2 * (∫ x, (Real.exp (τ * Ψ x) * v x) ^ 2)) ≤ τ * Iw := mul_le_mul_of_nonneg_left hlow (by linarith)
  nlinarith

end InverseProblemsLean.PDE
