import InverseProblemsLean.PDE.UCAbs

/-!
# Unique continuation across a pseudo-convex surface (Hörmander, Thm 28.3.4, second order)

`P u = div(a∇u) + β·∇u + γu` with `a` symmetric `C³`, `β, γ` continuous.  If at `q`
`p(q, ∇φ(q)) ≠ 0` and `{p,{p,φ}}(q, ζ) > 0` on `{ζ ≠ 0, p(q,ζ) = 0, {p,φ}(q,ζ) = 0}` (condition (PC)),
then every `C³` solution of `P u = 0` near `q` vanishing on `{φ > φ(q)}` vanishes near `q`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma pop_zero_fun {a : E → E →L[ℝ] E} {β : E → E} {γ : E → ℝ} (x : E) :
    Pop a β γ (fun _ => 0) x = 0 :=
  pop_zero_of_notMem (by simp)

/-- where `P(χu)` can be nonzero -/
lemma pv_vanish {a : E → E →L[ℝ] E} {β : E → E} {γ : E → ℝ} {φ u χ : E → ℝ} {q : E} {ρ s : ℝ}
    (hφc : Continuous φ) (hPu : ∀ x ∈ ball q ρ, Pop a β γ u x = 0)
    (hz : ∀ x ∈ ball q ρ, φ q < φ x → u x = 0) (hs : s ≤ ρ)
    (hχ1 : ∀ y ∈ ball q s, χ y = 1) (hsupp : tsupport (fun y => χ y * u y) ⊆ ball q ρ) :
    ∀ x, Pop a β γ (fun y => χ y * u y) x ≠ 0 → s ≤ ‖x - q‖ ∧ φ x ≤ φ q := by
  intro x hx
  have hxs : x ∈ tsupport (fun y => χ y * u y) := by
    by_contra h; exact hx (pop_zero_of_notMem h)
  have hxρ : x ∈ ball q ρ := hsupp hxs
  refine ⟨?_, ?_⟩
  · by_contra h
    push_neg at h
    have hxb : x ∈ ball q s := by rw [mem_ball, dist_eq_norm]; exact h
    have hev : (fun y => χ y * u y) =ᶠ[𝓝 x] u := by
      filter_upwards [isOpen_ball.mem_nhds hxb] with y hy
      rw [hχ1 y hy, one_mul]
    exact hx (by rw [pop_local hev]; exact hPu x hxρ)
  · by_contra h
    push_neg at h
    have hO : IsOpen (ball q ρ ∩ {y | φ q < φ y}) :=
      isOpen_ball.inter (isOpen_lt continuous_const hφc)
    have hev : (fun y => χ y * u y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hO.mem_nhds ⟨hxρ, h⟩] with y hy
      rw [hz y hy.1 hy.2, mul_zero]
    exact hx (by rw [pop_local hev]; exact pop_zero_fun x)

/-- `τ³ U ≤ K` for all large `τ` forces `U ≤ 0` -/
lemma le_zero_of_cube {U K τ₁ : ℝ} (h : ∀ τ, τ₁ ≤ τ → τ ^ 3 * U ≤ K) : U ≤ 0 := by
  by_contra hU
  push_neg at hU
  set τ := max (max τ₁ 1) (K / U + 1) with hτ
  have h1 : 1 ≤ τ := le_trans (le_max_right _ _) (le_max_left _ _)
  have h2 : K / U + 1 ≤ τ := le_max_right _ _
  have h3 : τ ≤ τ ^ 3 := by
    have : 1 ≤ τ ^ 2 := by nlinarith
    nlinarith
  have h4 : K < τ * U := by
    have : K / U * U = K := div_mul_cancel₀ K hU.ne'
    nlinarith
  have h5 := h τ (le_trans (le_max_left _ _) (le_max_left _ _))
  nlinarith

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

lemma u_zero_of_integral {u : E → ℝ} (hu : Continuous u) {q : E} {δ : ℝ}
    (h : ∫ x in ball q δ, u x ^ 2 ≤ 0) : ∀ x ∈ ball q δ, u x = 0 := by
  have hint : IntegrableOn (fun x => u x ^ 2) (ball q δ) :=
    (hu.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall q δ) |>.mono_set
      ball_subset_closedBall
  have h0 : ∫ x in ball q δ, u x ^ 2 = 0 :=
    le_antisymm h (setIntegral_nonneg measurableSet_ball fun x _ => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (u x)) hint).1 h0
  have heq := Measure.eqOn_open_of_ae_eq hae isOpen_ball (hu.pow 2).continuousOn
    continuousOn_const
  intro x hx
  have := heq hx
  simpa using this

lemma pop_continuous {a : E → E →L[ℝ] E} (ha : ContDiff ℝ 3 a) {β : E → E} {γ : E → ℝ}
    (hβ : Continuous β) (hγ : Continuous γ) {v : E → ℝ} (hv : ContDiff ℝ 3 v) :
    Continuous (Pop a β γ v) := by
  have hgv : ContDiff ℝ 2 (gradv v) := contDiff_gradv (n := 2) hv
  have hLc : Continuous (Lop a v) := by
    show Continuous fun x => divg (fun y => a y (gradv v y)) x
    exact (contDiff_divg (n := 1) ((ha.of_le (by norm_num)).clm_apply hgv)).continuous
  exact (hLc.add (hβ.inner hgv.continuous)).add (hγ.mul hv.continuous)

/-- the measure-theoretic core of the `τ → ∞` argument, for fixed `τ` -/
lemma uc_step {Ψ v u Pv : E → ℝ} (hΨc : Continuous Ψ) (hv : Continuous v) (hu : Continuous u)
    (hPc : Continuous Pv) {s0 : Set E} (hs0 : IsCompact s0) (hout : ∀ x, x ∉ s0 → v x = 0 ∧ Pv x = 0)
    {Ψ1 : ℝ} (hfar : ∀ x, Pv x ≠ 0 → Ψ x ≤ Ψ1) {q : E} {δ : ℝ}
    (hnear : ∀ x ∈ ball q δ, Ψ1 ≤ Ψ x ∧ v x = u x) {C τ : ℝ} (hC : 0 ≤ C) (hτ0 : 0 ≤ τ)
    (key : τ ^ 3 * ∫ x, (Real.exp (τ * Ψ x) * v x) ^ 2 ≤ C * ∫ x, (Real.exp (τ * Ψ x) * Pv x) ^ 2) :
    τ ^ 3 * ∫ x in ball q δ, u x ^ 2 ≤ C * ∫ x, Pv x ^ 2 := by
  have hEc : Continuous fun x => Real.exp (τ * Ψ x) := Real.continuous_exp.comp (continuous_const.mul hΨc)
  have iM : Integrable fun x => Pv x ^ 2 :=
    integrable_of_vanish (hPc.pow 2) hs0 (fun x hx => by simp [(hout x hx).2])
  have iw : Integrable fun x => (Real.exp (τ * Ψ x) * v x) ^ 2 :=
    integrable_of_vanish ((hEc.mul hv).pow 2) hs0 (fun x hx => by simp [(hout x hx).1])
  have hE1 : 0 < Real.exp (τ * Ψ1) ^ 2 := by positivity
  have hup : ∫ x, (Real.exp (τ * Ψ x) * Pv x) ^ 2 ≤ Real.exp (τ * Ψ1) ^ 2 * ∫ x, Pv x ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (iM.const_mul _)
      (ae_of_all _ fun x => ?_)
    dsimp only
    by_cases hx : Pv x = 0
    · simp [hx]
    · have h1 : Real.exp (τ * Ψ x) ≤ Real.exp (τ * Ψ1) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hfar x hx) hτ0)
      have h2 : Real.exp (τ * Ψ x) ^ 2 ≤ Real.exp (τ * Ψ1) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le h1 2
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hlow : Real.exp (τ * Ψ1) ^ 2 * ∫ x in ball q δ, u x ^ 2 ≤
      ∫ x, (Real.exp (τ * Ψ x) * v x) ^ 2 := by
    rw [← integral_const_mul]
    refine le_trans (setIntegral_mono_on ?_ iw.integrableOn measurableSet_ball fun x hx => ?_)
      (setIntegral_le_integral iw (ae_of_all _ fun x => sq_nonneg _))
    · exact ((continuous_const.mul (hu.pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall q δ)).mono_set ball_subset_closedBall
    · rw [(hnear x hx).2, mul_pow]
      have h1 : Real.exp (τ * Ψ1) ≤ Real.exp (τ * Ψ x) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hnear x hx).1 hτ0)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le h1 2) (sq_nonneg _)
  have hτ3 : 0 ≤ τ ^ 3 := by positivity
  have hchain : Real.exp (τ * Ψ1) ^ 2 * (τ ^ 3 * ∫ x in ball q δ, u x ^ 2) ≤
      Real.exp (τ * Ψ1) ^ 2 * (C * ∫ x, Pv x ^ 2) := by
    calc Real.exp (τ * Ψ1) ^ 2 * (τ ^ 3 * ∫ x in ball q δ, u x ^ 2)
        = τ ^ 3 * (Real.exp (τ * Ψ1) ^ 2 * ∫ x in ball q δ, u x ^ 2) := by ring
      _ ≤ τ ^ 3 * ∫ x, (Real.exp (τ * Ψ x) * v x) ^ 2 := mul_le_mul_of_nonneg_left hlow hτ3
      _ ≤ C * ∫ x, (Real.exp (τ * Ψ x) * Pv x) ^ 2 := key
      _ ≤ C * (Real.exp (τ * Ψ1) ^ 2 * ∫ x, Pv x ^ 2) := mul_le_mul_of_nonneg_left hup hC
      _ = Real.exp (τ * Ψ1) ^ 2 * (C * ∫ x, Pv x ^ 2) := by ring
  exact le_of_mul_le_mul_left hchain hE1

lemma cutoff_exists (q : E) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ χ : E → ℝ, ContDiff ℝ 3 χ ∧ (∀ y ∈ ball q s, χ y = 1) ∧ tsupport χ ⊆ closedBall q t := by
  let f : ContDiffBump q := ⟨s, t, hs, hst⟩
  exact ⟨f, f.contDiff, fun y hy => f.one_of_mem_closedBall (ball_subset_closedBall hy),
    by rw [f.tsupport_eq]⟩

end InverseProblemsLean.PDE
