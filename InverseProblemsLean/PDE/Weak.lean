import InverseProblemsLean.PDE.Green
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Weak solutions of `-Δu + cu = f` in `H¹₀(Ω)`

`Ω` is an open subset of a finite-dimensional real inner product space with additive Haar
measure `μ`, `c ≥ 0`.  The test functions `C_c^∞(Ω)` carry the inner product
`a(φ, ψ) = ∫ (∇φ·∇ψ + c φψ) dμ`; `H¹₀(Ω)` is the completion (`H10`), a Hilbert space, provided
`a` is coercive (`Coercive`: `∫ φ² ≤ K a(φ, φ)`), which holds for `c > 0` and, by the Poincaré
inequality `d² ∫ φ² ≤ 4R² ∫ |∇φ|²` (`poincare`), for every `c ≥ 0` when `Ω ⊆ B_R`.
* For `f` with `∫ f² < ∞`, the weak problem `a(u, φ) = ∫ fφ` for all test `φ` has a unique
  solution `u ∈ H¹₀(Ω)` (`weak_solution_exists_unique`, Riesz/Lax–Milgram); in particular the
  Dirichlet problem for `-Δu = f` on bounded `Ω` (`poisson_weak_exists_unique`).
* For `u ∈ C²`: `a(u, φ) = ∫ (-Δu + cu) φ` (`weak_form`); hence a `C²` function satisfying the
  weak equation with continuous `f` is a classical solution in `Ω` (`classical_of_weak`), and a
  classical solution in `C_c^∞(Ω)` is the weak solution (`weak_of_classical`).
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian
open scoped ContDiff

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- the test functions `C_c^∞(Ω)` as a submodule -/
def testSub (Ω : Set E) : Submodule ℝ (E → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω}
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, ha.2.1.add hb.2.1,
    (tsupport_add _ _).trans (union_subset ha.2.2 hb.2.2)⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  smul_mem' := fun c φ h => ⟨contDiff_const.smul h.1, h.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ : E => c) φ).trans h.2.2⟩

lemma mem_testSub {Ω : Set E} {φ : E → ℝ} :
    φ ∈ testSub Ω ↔ ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω :=
  ⟨fun h => h, fun h => h⟩

/-- the `H¹` bilinear form `a(φ, ψ) = ∫ (∇φ·∇ψ + c φψ)` -/
noncomputable def aform [MeasurableSpace E] (μ : Measure E) (c : ℝ) (φ ψ : E → ℝ) : ℝ :=
  ∫ x, (∑ i, fderiv ℝ φ x (bas E i) * fderiv ℝ ψ x (bas E i) + c * (φ x * ψ x)) ∂μ

section facts
variable {Ω : Set E} {φ : E → ℝ}

lemma testSub_smooth (h : φ ∈ testSub Ω) : ContDiff ℝ ∞ φ := (mem_testSub.1 h).1
lemma testSub_hc (h : φ ∈ testSub Ω) : HasCompactSupport φ := (mem_testSub.1 h).2.1
lemma testSub_supp (h : φ ∈ testSub Ω) : tsupport φ ⊆ Ω := (mem_testSub.1 h).2.2
lemma testSub_c1 (h : φ ∈ testSub Ω) : ContDiff ℝ 1 φ :=
  (testSub_smooth h).of_le (by exact_mod_cast le_top)
lemma testSub_diff (h : φ ∈ testSub Ω) : Differentiable ℝ φ :=
  (testSub_c1 h).differentiable (by norm_num)
lemma testSub_cD (h : φ ∈ testSub Ω) (v : E) : Continuous fun x => fderiv ℝ φ x v :=
  ((testSub_c1 h).continuous_fderiv (by norm_num)).clm_apply continuous_const
lemma testSub_hcD (h : φ ∈ testSub Ω) (v : E) : HasCompactSupport fun x => fderiv ℝ φ x v :=
  ((testSub_hc h).fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℝ => L v) (by simp)

end facts

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable {Ω : Set E}

/-- the integrand of `a` is integrable when one factor is a test function -/
lemma aform_integrable (c : ℝ) {φ ψ : E → ℝ} (hφ : φ ∈ testSub Ω) (hψ : ContDiff ℝ 1 ψ) :
    Integrable (fun x => ∑ i, fderiv ℝ φ x (bas E i) * fderiv ℝ ψ x (bas E i) +
      c * (φ x * ψ x)) μ := by
  have cψ : ∀ v, Continuous fun x => fderiv ℝ ψ x v := fun v =>
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  refine Integrable.add (integrable_finsetSum (f := fun i x => fderiv ℝ φ x (bas E i) *
    fderiv ℝ ψ x (bas E i)) Finset.univ fun i _ => ?_) ?_
  · exact ((testSub_cD hφ _).mul (cψ _)).integrable_of_hasCompactSupport
      (testSub_hcD hφ _).mul_right
  · exact (continuous_const.mul ((testSub_smooth hφ).continuous.mul hψ.continuous)).integrable_of_hasCompactSupport
      ((testSub_hc hφ).mul_right.mul_left)

lemma aform_symm (c : ℝ) (φ ψ : E → ℝ) : aform μ c φ ψ = aform μ c ψ φ := by
  unfold aform
  congr 1; funext x
  rw [Finset.sum_congr rfl fun i _ => mul_comm (fderiv ℝ φ x (bas E i)) _, mul_comm (φ x)]

lemma aform_add_left (c : ℝ) {φ₁ φ₂ ψ : E → ℝ} (h₁ : φ₁ ∈ testSub Ω) (h₂ : φ₂ ∈ testSub Ω)
    (hψ : ContDiff ℝ 1 ψ) : aform μ c (φ₁ + φ₂) ψ = aform μ c φ₁ ψ + aform μ c φ₂ ψ := by
  unfold aform
  rw [← integral_add (aform_integrable μ c h₁ hψ) (aform_integrable μ c h₂ hψ)]
  congr 1; funext x
  have hd : fderiv ℝ (φ₁ + φ₂) x = fderiv ℝ φ₁ x + fderiv ℝ φ₂ x :=
    ((testSub_diff h₁ x).hasFDerivAt.add (testSub_diff h₂ x).hasFDerivAt).fderiv
  simp only [hd, ContinuousLinearMap.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma aform_smul_left (c r : ℝ) {φ ψ : E → ℝ} (hφ : φ ∈ testSub Ω) :
    aform μ c (r • φ) ψ = r * aform μ c φ ψ := by
  unfold aform
  rw [← integral_const_mul]
  congr 1; funext x
  have hd : fderiv ℝ (r • φ) x = r • fderiv ℝ φ x :=
    ((testSub_diff hφ x).hasFDerivAt.const_smul r).fderiv
  simp only [hd, ContinuousLinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by ring) (by ring)

lemma aform_self_nonneg {c : ℝ} (hc : 0 ≤ c) (φ : E → ℝ) : 0 ≤ aform μ c φ φ :=
  integral_nonneg fun x => add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    (mul_nonneg hc (mul_self_nonneg _))

lemma aform_definite {c : ℝ} (hc : 0 < c) {φ : E → ℝ} (hφ : φ ∈ testSub Ω)
    (h : aform μ c φ φ = 0) : φ = 0 := by
  set g := fun x => ∑ i, fderiv ℝ φ x (bas E i) * fderiv ℝ φ x (bas E i) + c * (φ x * φ x)
  have hg0 : ∀ x, 0 ≤ g x := fun x => add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    (mul_nonneg hc.le (mul_self_nonneg _))
  have hgc : Continuous g := (continuous_finsetSum _ fun i _ =>
    (testSub_cD hφ _).mul (testSub_cD hφ _)).add
    (continuous_const.mul ((testSub_smooth hφ).continuous.mul (testSub_smooth hφ).continuous))
  have hae : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg0
    (aform_integrable μ c hφ (testSub_c1 hφ))).1 h
  have hall : g = 0 := (hgc.ae_eq_iff_eq μ continuous_const).1 hae
  funext x
  have hx := congrFun hall x
  have h1 : 0 ≤ ∑ i, fderiv ℝ φ x (bas E i) * fderiv ℝ φ x (bas E i) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h2 : c * (φ x * φ x) = 0 := by
    have : g x = 0 := hx
    simp only [g] at this
    linarith [mul_nonneg hc.le (mul_self_nonneg (φ x))]
  simpa [hc.ne'] using h2


/-! ## the Poincaré inequality -/

omit [MeasurableSpace E] [BorelSpace E] in
lemma divg_id (x : E) : divg (id : E → E) x = finrank ℝ E := by
  simp only [divg, fderiv_id, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    (bas E).orthonormal.1 _, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

omit [MeasurableSpace E] [BorelSpace E] in
lemma gradv_norm_sq (φ : E → ℝ) (x : E) :
    ⟪gradv φ x, gradv φ x⟫_ℝ = ∑ i, fderiv ℝ φ x (bas E i) ^ 2 := by
  rw [gradv_inner]
  simp only [gradv, map_sum, map_smul, smul_eq_mul, sq]

/-- **Poincaré inequality**: for `φ ∈ C_c^∞(Ω)`, `Ω ⊆ B_R`, `d² ∫ φ² ≤ 4R² ∫ |∇φ|²` -/
theorem poincare {R : ℝ} (hR : Ω ⊆ ball (0 : E) R) {φ : E → ℝ} (hφ : φ ∈ testSub Ω) :
    (finrank ℝ E : ℝ) ^ 2 * ∫ x, φ x ^ 2 ∂μ ≤
      4 * R ^ 2 * ∫ x, ∑ i, fderiv ℝ φ x (bas E i) ^ 2 ∂μ := by
  set d : ℝ := (finrank ℝ E : ℝ) with hddef
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  by_cases hdz : d = 0
  · rw [hdz]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact mul_nonneg (by positivity) (integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hd : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hdz)
  have hφ1 := testSub_c1 hφ
  have hφd := testSub_diff hφ
  have hχ : ContDiff ℝ 1 fun x => φ x * φ x := hφ1.mul hφ1
  have hχc : HasCompactSupport fun x => φ x * φ x := (testSub_hc hφ).mul_left
  have hib := ibp_div μ hχ hχc (contDiff_id (𝕜 := ℝ) (E := E))
  have hDχ : ∀ x, fderiv ℝ (fun x => φ x * φ x) x (id x) = 2 * (φ x * ⟪gradv φ x, x⟫_ℝ) := by
    intro x
    rw [show fderiv ℝ (fun x => φ x * φ x) x = _ from
      ((hφd x).hasFDerivAt.mul (hφd x).hasFDerivAt).fderiv, gradv_inner]
    simp; ring
  simp only [divg_id, hDχ] at hib
  -- integrabilities
  have cφ := (testSub_smooth hφ).continuous
  have cS : Continuous fun x => ∑ i, fderiv ℝ φ x (bas E i) ^ 2 :=
    continuous_finsetSum _ fun i _ => (testSub_cD hφ _).pow 2
  have hS : HasCompactSupport fun x => ∑ i, fderiv ℝ φ x (bas E i) ^ 2 := by
    refine HasCompactSupport.intro (testSub_hc hφ) fun x hx => ?_
    have h0 : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hx
    simp [h0]
  have iA : Integrable (fun x => φ x ^ 2) μ :=
    (cφ.pow 2).integrable_of_hasCompactSupport
      (by have h := (testSub_hc hφ).comp_left (g := fun y : ℝ => y ^ 2) (by norm_num); exact h)
  have iS : Integrable (fun x => ∑ i, fderiv ℝ φ x (bas E i) ^ 2) μ :=
    cS.integrable_of_hasCompactSupport hS
  have cG : Continuous fun x => φ x * ⟪gradv φ x, x⟫_ℝ := by
    have : (fun x => φ x * ⟪gradv φ x, x⟫_ℝ) = fun x => φ x * fderiv ℝ φ x x :=
      funext fun x => by rw [gradv_inner]
    rw [this]
    exact cφ.mul (((testSub_c1 hφ).continuous_fderiv (by norm_num)).clm_apply continuous_id)
  have iG : Integrable (fun x => 2 * (φ x * ⟪gradv φ x, x⟫_ℝ)) μ :=
    (continuous_const.mul cG).integrable_of_hasCompactSupport (testSub_hc hφ).mul_right.mul_left
  -- pointwise bound
  have hpt : ∀ x, -(2 * (φ x * ⟪gradv φ x, x⟫_ℝ)) ≤
      d / 2 * φ x ^ 2 + 2 * R ^ 2 / d * ∑ i, fderiv ℝ φ x (bas E i) ^ 2 := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hxR : ‖x‖ < R := by simpa using hR (testSub_supp hφ hx)
      have hcs : ⟪gradv φ x, x⟫_ℝ ^ 2 ≤ R ^ 2 * ∑ i, fderiv ℝ φ x (bas E i) ^ 2 := by
        rw [← gradv_norm_sq, real_inner_self_eq_norm_sq]
        calc ⟪gradv φ x, x⟫_ℝ ^ 2 ≤ (‖gradv φ x‖ * ‖x‖) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
          _ ≤ R ^ 2 * ‖gradv φ x‖ ^ 2 := by
              rw [mul_pow, mul_comm]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hxR.le 2)
                (sq_nonneg _)
      have amgm : -(2 * (φ x * ⟪gradv φ x, x⟫_ℝ)) ≤
          d / 2 * φ x ^ 2 + 2 / d * ⟪gradv φ x, x⟫_ℝ ^ 2 := by
        have : 0 ≤ (d / 2 * φ x + ⟪gradv φ x, x⟫_ℝ) ^ 2 := sq_nonneg _
        have e : d / 2 * φ x ^ 2 + 2 / d * ⟪gradv φ x, x⟫_ℝ ^ 2 + 2 * (φ x * ⟪gradv φ x, x⟫_ℝ)
            = 2 / d * (d / 2 * φ x + ⟪gradv φ x, x⟫_ℝ) ^ 2 := by field_simp; ring
        nlinarith [mul_nonneg (div_nonneg zero_le_two hd.le) this]
      calc _ ≤ d / 2 * φ x ^ 2 + 2 / d * ⟪gradv φ x, x⟫_ℝ ^ 2 := amgm
        _ ≤ d / 2 * φ x ^ 2 + 2 / d * (R ^ 2 * ∑ i, fderiv ℝ φ x (bas E i) ^ 2) := by
            gcongr
        _ = _ := by ring
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [h0]; simp only [zero_mul, mul_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, zero_add]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have iGn : Integrable (fun x => -(2 * (φ x * ⟪gradv φ x, x⟫_ℝ))) μ := iG.neg
  have iR : Integrable (fun x => d / 2 * φ x ^ 2 + 2 * R ^ 2 / d *
      ∑ i, fderiv ℝ φ x (bas E i) ^ 2) μ := (iA.const_mul _).add (iS.const_mul _)
  have hmono := integral_mono iGn iR hpt
  try rw [← hddef] at hib
  rw [integral_neg, ← hib, integral_mul_const, integral_add (iA.const_mul _) (iS.const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  have : d / 2 * ∫ x, φ x ^ 2 ∂μ ≤ 2 * R ^ 2 / d * ∫ x, ∑ i, fderiv ℝ φ x (bas E i) ^ 2 ∂μ := by
    have e : (∫ x, φ x * φ x ∂μ) = ∫ x, φ x ^ 2 ∂μ := by
      congr 1; funext x; ring
    rw [e] at hmono; linarith
  have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * d)
  have e1 : 2 * d * (d / 2 * ∫ x, φ x ^ 2 ∂μ) = d ^ 2 * ∫ x, φ x ^ 2 ∂μ := by ring
  have e2 : 2 * d * (2 * R ^ 2 / d * ∫ x, ∑ i, fderiv ℝ φ x (bas E i) ^ 2 ∂μ) =
      4 * R ^ 2 * ∫ x, ∑ i, fderiv ℝ φ x (bas E i) ^ 2 ∂μ := by field_simp; ring
  rw [e1, e2] at h2; exact h2


/-! ## coercivity -/

/-- the coercivity needed for `H¹₀`: `c ≥ 0` and `∫ φ² ≤ K a(φ, φ)` on test functions -/
structure Coercive (μ : Measure E) (Ω : Set E) (c : ℝ) : Prop where
  c_nonneg : 0 ≤ c
  bound : ∃ K, 0 < K ∧ ∀ φ ∈ testSub Ω, ∫ x, φ x ^ 2 ∂μ ≤ K * aform μ c φ φ

lemma integrable_sq_test {φ : E → ℝ} (hφ : φ ∈ testSub Ω) : Integrable (fun x => φ x ^ 2) μ :=
  ((testSub_smooth hφ).continuous.pow 2).integrable_of_hasCompactSupport
    (by have h := (testSub_hc hφ).comp_left (g := fun y : ℝ => y ^ 2) (by norm_num); exact h)

lemma integrable_gradsq_test {φ : E → ℝ} (hφ : φ ∈ testSub Ω) :
    Integrable (fun x => ∑ i, fderiv ℝ φ x (bas E i) ^ 2) μ := by
  refine (continuous_finsetSum _ fun i _ => (testSub_cD hφ _).pow 2).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (testSub_hc hφ) fun x hx => ?_
  have h0 : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hx
  simp [h0]

lemma aform_self_eq (c : ℝ) {φ : E → ℝ} (hφ : φ ∈ testSub Ω) :
    aform μ c φ φ = (∫ x, ∑ i, fderiv ℝ φ x (bas E i) ^ 2 ∂μ) + c * ∫ x, φ x ^ 2 ∂μ := by
  unfold aform
  rw [← integral_const_mul, ← integral_add (integrable_gradsq_test μ hφ)
    ((integrable_sq_test μ hφ).const_mul c)]
  congr 1; funext x; simp only [sq]

lemma coercive_of_pos {c : ℝ} (hc : 0 < c) : Coercive μ Ω c := by
  refine ⟨hc.le, 1 / c, by positivity, fun φ hφ => ?_⟩
  rw [aform_self_eq μ c hφ]
  have h1 := integral_nonneg (μ := μ) fun x => Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    sq_nonneg (fderiv ℝ φ x (bas E i))
  rw [mul_add, ← mul_assoc, one_div, inv_mul_cancel₀ hc.ne', one_mul]
  linarith [mul_nonneg (inv_nonneg.2 hc.le) h1]

/-- bounded domains: coercivity also for `c = 0` (via the Poincaré inequality) -/
lemma coercive_of_bounded [Nontrivial E] {R : ℝ} (hR : Ω ⊆ ball (0 : E) R) {c : ℝ} (hc : 0 ≤ c) :
    Coercive μ Ω c := by
  set d : ℝ := (finrank ℝ E : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 finrank_pos
  refine ⟨hc, 4 * R ^ 2 / d ^ 2 + 1, by positivity, fun φ hφ => ?_⟩
  have hP := poincare μ hR hφ
  rw [aform_self_eq μ c hφ]
  set A := ∫ x, φ x ^ 2 ∂μ
  set G := ∫ x, ∑ i, fderiv ℝ φ x (bas E i) ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hG : 0 ≤ G := integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : A ≤ 4 * R ^ 2 / d ^ 2 * G := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have h2 : 0 ≤ 4 * R ^ 2 / d ^ 2 := by positivity
  nlinarith [mul_nonneg h2 (mul_nonneg hc hA), mul_nonneg hc hA]


lemma aform_definite_of {c : ℝ} (hC : Coercive μ Ω c) {φ : E → ℝ} (hφ : φ ∈ testSub Ω)
    (h : aform μ c φ φ = 0) : φ = 0 := by
  obtain ⟨K, _, hK⟩ := hC.bound
  have h1 := hK φ hφ
  rw [h, mul_zero] at h1
  have h2 : ∫ x, φ x ^ 2 ∂μ = 0 := le_antisymm h1 (integral_nonneg fun x => sq_nonneg _)
  have hae : (fun x => φ x ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (integrable_sq_test μ hφ)).1 h2
  have hall : (fun x => φ x ^ 2) = fun _ => (0 : ℝ) :=
    ((testSub_smooth hφ).continuous.pow 2 |>.ae_eq_iff_eq μ continuous_const).1 hae
  funext x
  have := congrFun hall x
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff] at this
  simpa using this

/-! ## the Hilbert space `H¹₀(Ω)` -/

variable (Ω) (c : ℝ)

/-- `C_c^∞(Ω)` with the inner product `a` (type synonym) -/
def H1Pre (_μ : Measure E) (Ω : Set E) (_c : ℝ) : Type _ := ↥(testSub Ω)

instance : AddCommGroup (H1Pre μ Ω c) := inferInstanceAs (AddCommGroup (testSub Ω))
instance : Module ℝ (H1Pre μ Ω c) := inferInstanceAs (Module ℝ (testSub Ω))

/-- the underlying function -/
def H1Pre.fn {μ : Measure E} {Ω : Set E} {c : ℝ} (φ : H1Pre μ Ω c) : E → ℝ := Subtype.val φ

lemma H1Pre.mem {μ : Measure E} {Ω : Set E} {c : ℝ} (φ : H1Pre μ Ω c) : φ.fn ∈ testSub Ω :=
  Subtype.property φ

/-- a test function as an element of `H1Pre` -/
def H1Pre.mk {μ : Measure E} {Ω : Set E} {c : ℝ} (u : E → ℝ) (hu : u ∈ testSub Ω) : H1Pre μ Ω c :=
  ⟨u, hu⟩

@[simp] lemma H1Pre.fn_mk {μ : Measure E} {Ω : Set E} {c : ℝ} (u : E → ℝ) (hu : u ∈ testSub Ω) :
    (H1Pre.mk (μ := μ) (c := c) u hu).fn = u := rfl

@[simp] lemma H1Pre.fn_add {μ : Measure E} {Ω : Set E} {c : ℝ} (φ ψ : H1Pre μ Ω c) :
    (φ + ψ).fn = φ.fn + ψ.fn := rfl
@[simp] lemma H1Pre.fn_smul {μ : Measure E} {Ω : Set E} {c : ℝ} (r : ℝ) (φ : H1Pre μ Ω c) :
    (r • φ).fn = r • φ.fn := rfl

variable [hc : Fact (Coercive μ Ω c)]

noncomputable instance H1core : InnerProductSpace.Core ℝ (H1Pre μ Ω c) where
  inner φ ψ := aform μ c φ.fn ψ.fn
  conj_inner_symm φ ψ := by simp only [conj_trivial]; exact aform_symm μ c _ _
  re_inner_nonneg φ := by simpa using aform_self_nonneg μ hc.out.c_nonneg φ.fn
  add_left φ ψ χ := by
    simp only [H1Pre.fn_add]
    exact aform_add_left μ c φ.mem ψ.mem (testSub_c1 χ.mem)
  smul_left φ ψ r := by
    simp only [H1Pre.fn_smul, conj_trivial]
    exact aform_smul_left μ c r φ.mem
  definite φ h := Subtype.ext (aform_definite_of μ hc.out φ.mem h)

noncomputable instance : NormedAddCommGroup (H1Pre μ Ω c) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
noncomputable instance : InnerProductSpace ℝ (H1Pre μ Ω c) := InnerProductSpace.ofCore _

lemma H1Pre.inner_def (φ ψ : H1Pre μ Ω c) : ⟪φ, ψ⟫_ℝ = aform μ c φ.fn ψ.fn := rfl

/-- **`H¹₀(Ω)`**: the completion of `C_c^∞(Ω)` in the `H¹` norm -/
abbrev H10 := UniformSpace.Completion (H1Pre μ Ω c)

lemma H10.inner_coe (φ ψ : H1Pre μ Ω c) :
    ⟪(φ : H10 μ Ω c), (ψ : H10 μ Ω c)⟫_ℝ = aform μ c φ.fn ψ.fn := by
  rw [UniformSpace.Completion.inner_coe]; rfl

/-! ## the load functional -/

lemma abs_mul_le_t (a b : ℝ) {t : ℝ} (ht : 0 < t) : |a * b| ≤ a ^ 2 / (2 * t) + t * b ^ 2 / 2 := by
  have key : 2 * t * (|a| * |b|) ≤ a ^ 2 + t ^ 2 * b ^ 2 := by
    nlinarith [sq_nonneg (|a| - t * |b|), sq_abs a, sq_abs b]
  rw [abs_mul, show a ^ 2 / (2 * t) + t * b ^ 2 / 2 = (a ^ 2 + t ^ 2 * b ^ 2) / (2 * t) by
    field_simp, le_div_iff₀ (by positivity)]
  linarith

variable {μ Ω c}

lemma integrable_mul_test {f : E → ℝ} (hfm : AEStronglyMeasurable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) {φ : E → ℝ} (hφ : φ ∈ testSub Ω) :
    Integrable (fun x => f x * φ x) μ := by
  have hφ2 : Integrable (fun x => φ x ^ 2) μ :=
    ((testSub_smooth hφ).continuous.pow 2).integrable_of_hasCompactSupport
      (by have h := (testSub_hc hφ).comp_left (g := fun y : ℝ => y ^ 2) (by norm_num); exact h)
  refine Integrable.mono' ((hf2.add hφ2).div_const 2) (hfm.mul
    (testSub_smooth hφ).continuous.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  have := abs_mul_le_t (f x) (φ x) one_pos
  rw [Real.norm_eq_abs]
  refine this.trans (le_of_eq ?_)
  simp only [Pi.add_apply]; ring

/-- the load `ℓ(φ) = ∫ f φ` -/
noncomputable def load (f : E → ℝ) (hfm : AEStronglyMeasurable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) : H1Pre μ Ω c →ₗ[ℝ] ℝ where
  toFun φ := ∫ x, f x * φ.fn x ∂μ
  map_add' φ ψ := by
    simp only [H1Pre.fn_add, Pi.add_apply, mul_add]
    exact integral_add (integrable_mul_test hfm hf2 φ.mem) (integrable_mul_test hfm hf2 ψ.mem)
  map_smul' r φ := by
    simp only [H1Pre.fn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]; congr 1; funext x; ring

lemma load_bound (f : E → ℝ) (hfm : AEStronglyMeasurable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) :
    ∃ C, ∀ φ : H1Pre μ Ω c, ‖load f hfm hf2 φ‖ ≤ C * ‖φ‖ := by
  obtain ⟨K, hK0, hK⟩ := hc.out.bound
  set A := ∫ x, f x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  refine ⟨(A + 1) * (1 + K) / 2, fun φ => ?_⟩
  by_cases h0 : ‖φ‖ = 0
  · have : φ = 0 := norm_eq_zero.1 h0
    rw [this, map_zero, norm_zero, norm_zero, mul_zero]
  have hpos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  set s := A + 1
  set t := s / ‖φ‖
  have ht : 0 < t := by positivity
  have hφ2 := integrable_sq_test μ φ.mem
  have hB : ∫ x, φ.fn x ^ 2 ∂μ ≤ K * ‖φ‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℝ, RCLike.re_to_real, H1Pre.inner_def]
    exact hK _ φ.mem
  have hint : ∫ x, |f x * φ.fn x| ∂μ ≤ A / (2 * t) + t * (∫ x, φ.fn x ^ 2 ∂μ) / 2 := by
    rw [← integral_div, ← integral_const_mul, ← integral_div, ← integral_add (hf2.div_const _)
      ((hφ2.const_mul t).div_const _)]
    exact integral_mono (integrable_mul_test hfm hf2 φ.mem).abs
      ((hf2.div_const _).add ((hφ2.const_mul t).div_const _)) fun x => abs_mul_le_t _ _ ht
  calc ‖load f hfm hf2 φ‖ = |∫ x, f x * φ.fn x ∂μ| := Real.norm_eq_abs _
    _ ≤ ∫ x, |f x * φ.fn x| ∂μ := abs_integral_le_integral_abs
    _ ≤ A / (2 * t) + t * (∫ x, φ.fn x ^ 2 ∂μ) / 2 := hint
    _ ≤ A / (2 * t) + t * (K * ‖φ‖ ^ 2) / 2 := by gcongr
    _ ≤ (A + 1) * (1 + K) / 2 * ‖φ‖ := by
        have e1 : A / (2 * t) = A * ‖φ‖ / (2 * s) := by simp only [t]; field_simp
        have e2 : t * (K * ‖φ‖ ^ 2) / 2 = s * K * ‖φ‖ / 2 := by simp only [t]; field_simp
        rw [e1, e2]
        have hs : 0 < s := by positivity
        have h3 : A * ‖φ‖ / (2 * s) ≤ s * ‖φ‖ / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [mul_nonneg hA hpos.le]
        have h4 : (A + 1) * (1 + K) / 2 * ‖φ‖ = s * ‖φ‖ / 2 + s * K * ‖φ‖ / 2 := by
          simp only [s]; ring
        rw [h4]; linarith

/-! ## existence and uniqueness of the weak solution -/

/-- **weak solutions of `-Δu + cu = f`** (Riesz / Lax–Milgram): for `f ∈ L²` there is a unique
`u ∈ H¹₀(Ω)` with `a(u, φ) = ∫ f φ` for every test function `φ`. -/
theorem weak_solution_exists_unique (f : E → ℝ) (hfm : AEStronglyMeasurable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) :
    ∃! u : H10 μ Ω c, ∀ φ : H1Pre μ Ω c, ⟪u, (φ : H10 μ Ω c)⟫_ℝ = ∫ x, f x * φ.fn x ∂μ := by
  set e : H1Pre μ Ω c →ₗ[ℝ] H10 μ Ω c :=
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := H1Pre μ Ω c)).toLinearMap
  have hdense : DenseRange e := UniformSpace.Completion.denseRange_coe
  obtain ⟨C, hC⟩ := load_bound (Ω := Ω) (c := c) f hfm hf2
  have hnorm : ∃ C, ∀ φ, ‖load f hfm hf2 φ‖ ≤ C * ‖e φ‖ :=
    ⟨C, fun φ => by
      simp only [e, LinearIsometry.coe_toLinearMap, UniformSpace.Completion.coe_toComplₗᵢ,
        UniformSpace.Completion.norm_coe]
      exact hC φ⟩
  set L := (load f hfm hf2).extendOfNorm e
  have hL : ∀ φ : H1Pre μ Ω c, L (φ : H10 μ Ω c) = ∫ x, f x * φ.fn x ∂μ := fun φ =>
    LinearMap.extendOfNorm_eq hdense hnorm φ
  refine ⟨(InnerProductSpace.toDual ℝ (H10 μ Ω c)).symm L, fun φ => ?_, fun w hw => ?_⟩
  · rw [InnerProductSpace.toDual_symm_apply, hL]
  · set u := (InnerProductSpace.toDual ℝ (H10 μ Ω c)).symm L
    have h0 : ∀ v : H10 μ Ω c, ⟪w - u, v⟫_ℝ = 0 := by
      intro v
      refine UniformSpace.Completion.induction_on v
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun φ => ?_
      rw [inner_sub_left, hw, InnerProductSpace.toDual_symm_apply, hL, sub_self]
    have := h0 (w - u)
    rw [inner_self_eq_zero, sub_eq_zero] at this
    exact this

/-! ## weak and classical solutions -/

omit hc in
/-- **the weak form**: for `u ∈ C²` and a test function `φ`, `a(φ, u) = ∫ (-Δu + cu) φ` -/
theorem weak_form {u φ : E → ℝ} (hu : ContDiff ℝ 2 u) (hφ : φ ∈ testSub Ω) :
    aform μ c φ u = ∫ x, (-Δ u x + c * u x) * φ x ∂μ := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hibp := ibp_div μ (testSub_c1 hφ) (testSub_hc hφ) (gradv_contDiff hu)
  have hdiv : ∀ x, divg (gradv u) x = Δ u x := by
    intro x
    have h := divg_smul_gradv hu (contDiff_const (c := (1 : ℝ))) x
    have e : (fun y => (1 : ℝ) • gradv u y) = gradv u := funext fun y => one_smul _ _
    have h0 : fderiv ℝ (fun _ : E => (1 : ℝ)) x = 0 := fderiv_const_apply _
    rw [e] at h
    simp only [h0, ContinuousLinearMap.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      one_mul] at h
    exact h
  have hD : ∀ x, fderiv ℝ φ x (gradv u x) =
      ∑ i, fderiv ℝ φ x (bas E i) * fderiv ℝ u x (bas E i) := by
    intro x
    simp only [gradv, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have cDu : ∀ v, Continuous fun x => fderiv ℝ u x v := fun v =>
    (hu1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have iS : Integrable (fun x => ∑ i, fderiv ℝ φ x (bas E i) * fderiv ℝ u x (bas E i)) μ :=
    integrable_finsetSum (f := fun i x => fderiv ℝ φ x (bas E i) * fderiv ℝ u x (bas E i))
      Finset.univ fun i _ => ((testSub_cD hφ _).mul (cDu _)).integrable_of_hasCompactSupport
        (testSub_hcD hφ _).mul_right
  have iP : Integrable (fun x => c * (φ x * u x)) μ :=
    (continuous_const.mul ((testSub_smooth hφ).continuous.mul hu.continuous)).integrable_of_hasCompactSupport
      (testSub_hc hφ).mul_right.mul_left
  have iL : Integrable (fun x => φ x * Δ u x) μ :=
    ((testSub_smooth hφ).continuous.mul (laplacian_continuous hu)).integrable_of_hasCompactSupport
      (testSub_hc hφ).mul_right
  have hS : ∫ x, ∑ i, fderiv ℝ φ x (bas E i) * fderiv ℝ u x (bas E i) ∂μ =
      -∫ x, φ x * Δ u x ∂μ := by
    simp only [← hD, ← hdiv]
    exact hibp.symm ▸ (neg_neg _).symm
  unfold aform
  rw [integral_add iS iP, hS]
  have : (fun x => (-Δ u x + c * u x) * φ x) = fun x => -(φ x * Δ u x) + c * (φ x * u x) := by
    funext x; ring
  have iLn : Integrable (fun x => -(φ x * Δ u x)) μ := iL.neg
  rw [this, integral_add iLn iP, integral_neg]

omit hc in
/-- **weak ⇒ classical**: a `C²` function satisfying the weak equation with continuous right-hand
side solves `-Δu + cu = f` pointwise in `Ω` -/
theorem classical_of_weak (hΩ : IsOpen Ω) {u f : E → ℝ} (hu : ContDiff ℝ 2 u) (hf : Continuous f)
    (h : ∀ φ ∈ testSub Ω, aform μ c φ u = ∫ x, f x * φ x ∂μ) :
    ∀ x ∈ Ω, -Δ u x + c * u x = f x := by
  set g := fun x => -Δ u x + c * u x - f x with hgdef
  have hg : Continuous g :=
    ((laplacian_continuous hu).neg.add (continuous_const.mul hu.continuous)).sub hf
  have hzero : ∀ g' : E → ℝ, ContDiff ℝ ∞ g' → HasCompactSupport g' → tsupport g' ⊆ Ω →
      ∫ x, g' x • g x ∂μ = 0 := by
    intro g' h1 h2 h3
    have hm : g' ∈ testSub Ω := ⟨h1, h2, h3⟩
    have i1 : Integrable (fun x => (-Δ u x + c * u x) * g' x) μ :=
      (((laplacian_continuous hu).neg.add (continuous_const.mul hu.continuous)).mul
        h1.continuous).integrable_of_hasCompactSupport h2.mul_left
    have i2 : Integrable (fun x => f x * g' x) μ :=
      (hf.mul h1.continuous).integrable_of_hasCompactSupport h2.mul_left
    have e : (fun x => g' x • g x) =
        fun x => (-Δ u x + c * u x) * g' x - f x * g' x := by
      funext x; simp only [g, smul_eq_mul]; ring
    rw [e, integral_sub i1 i2, ← weak_form hu hm, h g' hm, sub_self]
  have hae := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := μ)
    ((hg.locallyIntegrable (μ := μ)).locallyIntegrableOn Ω) hzero
  intro x0 hx0
  by_contra hne
  have hgx : g x0 ≠ 0 := by simp only [g]; intro h'; exact hne (by linarith)
  set S := Ω ∩ {x | g x ≠ 0}
  have hS : IsOpen S := hΩ.inter (isOpen_ne_fun hg continuous_const)
  have hpos : 0 < μ S := hS.measure_pos μ ⟨x0, hx0, hgx⟩
  have hnull : μ {x | ¬ (x ∈ Ω → g x = 0)} = 0 := ae_iff.1 hae
  have : {x | ¬ (x ∈ Ω → g x = 0)} = S := by
    ext x; simp [S, not_imp]
  rw [this] at hnull
  exact hpos.ne' hnull

/-- **classical ⇒ weak**: a classical solution `u ∈ C_c^∞(Ω)` of `-Δu + cu = f` in `Ω` is the weak
solution in `H¹₀(Ω)` -/
theorem weak_of_classical {u f : E → ℝ} (hu : u ∈ testSub Ω) (hfm : AEStronglyMeasurable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (heq : ∀ x ∈ Ω, -Δ u x + c * u x = f x) :
    (∀ φ : H1Pre μ Ω c, ⟪((H1Pre.mk (μ := μ) (c := c) u hu) : H10 μ Ω c), (φ : H10 μ Ω c)⟫_ℝ =
        ∫ x, f x * φ.fn x ∂μ) ∧
      ∀ w : H10 μ Ω c, (∀ φ : H1Pre μ Ω c, ⟪w, (φ : H10 μ Ω c)⟫_ℝ = ∫ x, f x * φ.fn x ∂μ) →
        w = ((H1Pre.mk (μ := μ) (c := c) u hu) : H10 μ Ω c) := by
  have hu2 : ContDiff ℝ 2 u := by exact_mod_cast contDiff_infty.1 (testSub_smooth hu) 2
  have hsol : ∀ φ : H1Pre μ Ω c, ⟪((H1Pre.mk (μ := μ) (c := c) u hu) : H10 μ Ω c),
      (φ : H10 μ Ω c)⟫_ℝ = ∫ x, f x * φ.fn x ∂μ := by
    intro φ
    rw [H10.inner_coe, H1Pre.fn_mk, aform_symm, weak_form hu2 φ.mem]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ω
    · simp only [heq x hx, mul_comm]
    · have : φ.fn x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (testSub_supp φ.mem h)
      simp [this]
  exact ⟨hsol, fun w hw =>
    (weak_solution_exists_unique (Ω := Ω) (c := c) f hfm hf2).unique hw hsol⟩

/-- **the Dirichlet problem for the Poisson equation** `-Δu = f` on a bounded open set: unique weak
solution in `H¹₀(Ω)` (coercivity from the Poincaré inequality) -/
theorem poisson_weak_exists_unique [Nontrivial E] {R : ℝ} (hR : Ω ⊆ ball (0 : E) R) (f : E → ℝ)
    (hfm : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) :
    haveI : Fact (Coercive μ Ω 0) := ⟨coercive_of_bounded μ hR le_rfl⟩
    ∃! u : H10 μ Ω 0, ∀ φ : H1Pre μ Ω 0, ⟪u, (φ : H10 μ Ω 0)⟫_ℝ = ∫ x, f x * φ.fn x ∂μ := by
  haveI : Fact (Coercive μ Ω 0) := ⟨coercive_of_bounded μ hR le_rfl⟩
  exact weak_solution_exists_unique f hfm hf2

end InverseProblemsLean.PDE
