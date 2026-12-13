import InverseProblemsLean.PDE.Pointwise

/-!
# Auxiliary facts for WKB error estimates

* `Outgoing.sub`, `Outgoing.congr`: the radiation condition is stable under differences and
  under changes inside a ball;
* `norm_fderiv_sq_le`: `|∇u|² ≤ |∇Re u|² + |∇Im u|²`;
* `nonstat_geo`: if `z = p + t e` with `|e| = 1`, `|p| ≤ 1`, `t ≥ 0`
  (the ray leaves `B̄₁` along a straight line) and `|z| > 1 + ρ`, then for `|x| ≤ 1`,
  `e·(x − z) ≤ (1 − c)|x − z|` with `c = ρ²/(2L²)`, `L` a bound for `1 + |z|`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Complex
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma gradv_sub {u v : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    gradv (fun y => u y - v y) x = gradv u x - gradv v x := by
  simp only [gradv, fderiv_fun_sub hu hv, ContinuousLinearMap.sub_apply, sub_smul,
    Finset.sum_sub_distrib]

lemma Outgoing.sub {k : ℝ} {a1 b1 a2 b2 : E → ℝ} (h1 : Outgoing k a1 b1) (h2 : Outgoing k a2 b2)
    (ha1 : Differentiable ℝ a1) (hb1 : Differentiable ℝ b1) (ha2 : Differentiable ℝ a2)
    (hb2 : Differentiable ℝ b2) :
    Outgoing k (fun x => a1 x - a2 x) (fun x => b1 x - b2 x) := by
  obtain ⟨R1, C1, hR1, H1⟩ := h1
  obtain ⟨R2, C2, hR2, H2⟩ := h2
  refine ⟨max R1 R2, 2 * (C1 + C2), lt_max_of_lt_left hR1, fun x hx => ?_⟩
  obtain ⟨v1, g1⟩ := H1 x ((le_max_left _ _).trans hx)
  obtain ⟨v2, g2⟩ := H2 x ((le_max_right _ _).trans hx)
  refine ⟨?_, ?_⟩
  · have e : 2 * (C1 + C2) / ‖x‖ ^ 2 = 2 * (C1 / ‖x‖ ^ 2) + 2 * (C2 / ‖x‖ ^ 2) := by ring
    rw [e]
    nlinarith [sq_nonneg (a1 x + a2 x), sq_nonneg (b1 x + b2 x)]
  · rw [gradv_sub (ha1 x) (ha2 x), gradv_sub (hb1 x) (hb2 x)]
    set P1 := gradv a1 x + (k * b1 x / ‖x‖) • x
    set P2 := gradv a2 x + (k * b2 x / ‖x‖) • x
    set Q1 := gradv b1 x - (k * a1 x / ‖x‖) • x
    set Q2 := gradv b2 x - (k * a2 x / ‖x‖) • x
    have eP : gradv a1 x - gradv a2 x + (k * (b1 x - b2 x) / ‖x‖) • x = P1 - P2 := by
      simp only [P1, P2, mul_sub, sub_div, sub_smul]; abel
    have eQ : gradv b1 x - gradv b2 x - (k * (a1 x - a2 x) / ‖x‖) • x = Q1 - Q2 := by
      simp only [Q1, Q2, mul_sub, sub_div, sub_smul]; abel
    rw [eP, eQ]
    have s1 : ‖P1 - P2‖ ^ 2 ≤ 2 * ‖P1‖ ^ 2 + 2 * ‖P2‖ ^ 2 := by
      have := norm_sub_le P1 P2
      nlinarith [norm_nonneg (P1 - P2), sq_nonneg (‖P1‖ - ‖P2‖)]
    have s2 : ‖Q1 - Q2‖ ^ 2 ≤ 2 * ‖Q1‖ ^ 2 + 2 * ‖Q2‖ ^ 2 := by
      have := norm_sub_le Q1 Q2
      nlinarith [norm_nonneg (Q1 - Q2), sq_nonneg (‖Q1‖ - ‖Q2‖)]
    have e : 2 * (C1 + C2) / ‖x‖ ^ 4 = 2 * (C1 / ‖x‖ ^ 4) + 2 * (C2 / ‖x‖ ^ 4) := by ring
    rw [e]
    linarith

lemma Outgoing.congr {k : ℝ} {a b a' b' : E → ℝ} (h : Outgoing k a b) {R1 : ℝ}
    (ha : ∀ x, R1 < ‖x‖ → a' x = a x) (hb : ∀ x, R1 < ‖x‖ → b' x = b x) : Outgoing k a' b' := by
  obtain ⟨R, C, hR, H⟩ := h
  refine ⟨max R (R1 + 1), C, lt_max_of_lt_left hR, fun x hx => ?_⟩
  have hxR : R ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hx1 : R1 < ‖x‖ := by linarith [le_max_right R (R1 + 1)]
  have hopen : IsOpen {y : E | R1 < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have ea : a' =ᶠ[𝓝 x] a := Filter.eventually_of_mem (hopen.mem_nhds hx1) fun y hy => ha y hy
  have eb : b' =ᶠ[𝓝 x] b := Filter.eventually_of_mem (hopen.mem_nhds hx1) fun y hy => hb y hy
  have ga : gradv a' x = gradv a x := by simp only [gradv, ea.fderiv_eq]
  have gb : gradv b' x = gradv b x := by simp only [gradv, eb.fderiv_eq]
  rw [ga, gb, ha x hx1, hb x hx1]
  exact H x hxR

/-- `|∇u|² ≤ |∇Re u|² + |∇Im u|²` -/
lemma norm_fderiv_sq_le {u : E → ℂ} {y : E} (hu : DifferentiableAt ℝ u y) :
    ‖fderiv ℝ u y‖ ^ 2 ≤ gradSq (fun z => (u z).re) y + gradSq (fun z => (u z).im) y := by
  set a : E → ℝ := fun z => (u z).re
  set b : E → ℝ := fun z => (u z).im
  have hS : 0 ≤ gradSq a y + gradSq b y := by
    rw [← norm_gradv_sq, ← norm_gradv_sq]; positivity
  have hre : ∀ v, fderiv ℝ a y v = (fderiv ℝ u y v).re := fun v => by
    have := (Complex.reCLM.hasFDerivAt.comp y hu.hasFDerivAt).fderiv
    rw [show a = Complex.reCLM ∘ u from rfl, this]; rfl
  have him : ∀ v, fderiv ℝ b y v = (fderiv ℝ u y v).im := fun v => by
    have := (Complex.imCLM.hasFDerivAt.comp y hu.hasFDerivAt).fderiv
    rw [show b = Complex.imCLM ∘ u from rfl, this]; rfl
  have hb : ‖fderiv ℝ u y‖ ≤ Real.sqrt (gradSq a y + gradSq b y) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    have h1 : ‖fderiv ℝ u y v‖ ^ 2 = (fderiv ℝ a y v) ^ 2 + (fderiv ℝ b y v) ^ 2 := by
      rw [hre, him, ← Complex.sq_norm_sub_sq_re, Complex.sq_norm]; ring_nf
    have h2 : (fderiv ℝ a y v) ^ 2 ≤ gradSq a y * ‖v‖ ^ 2 := by
      rw [← gradv_inner, ← norm_gradv_sq]
      have := abs_real_inner_le_norm (gradv a y) v
      rw [← mul_pow]; exact sq_le_sq' (by linarith [abs_le.1 this |>.1]) (abs_le.1 this).2
    have h3 : (fderiv ℝ b y v) ^ 2 ≤ gradSq b y * ‖v‖ ^ 2 := by
      rw [← gradv_inner, ← norm_gradv_sq]
      have := abs_real_inner_le_norm (gradv b y) v
      rw [← mul_pow]; exact sq_le_sq' (by linarith [abs_le.1 this |>.1]) (abs_le.1 this).2
    rw [← Real.sqrt_sq (norm_nonneg (fderiv ℝ u y v)), ← Real.sqrt_sq (norm_nonneg v),
      ← Real.sqrt_mul hS]
    exact Real.sqrt_le_sqrt (by rw [h1]; nlinarith)
  calc ‖fderiv ℝ u y‖ ^ 2 ≤ Real.sqrt (gradSq a y + gradSq b y) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = _ := Real.sq_sqrt hS

/-- **Non-stationarity of the phase**, quantitatively -/
lemma nonstat_geo {ρ L : ℝ} (hρ : 0 < ρ) {e z p x : E} {t : ℝ} (he : ‖e‖ = 1) (hp : ‖p‖ ≤ 1)
    (ht : 0 ≤ t) (hz : z = p + t • e) (hzρ : 1 + ρ < ‖z‖) (hx : ‖x‖ ≤ 1) (hL : 1 + ‖z‖ ≤ L) :
    ⟪e, x - z⟫_ℝ ≤ (1 - ρ ^ 2 / (2 * L ^ 2)) * ‖x - z‖ := by
  set s := ‖x - z‖ with hs
  have hs0 : 0 < s := by
    have := norm_sub_norm_le z x
    rw [norm_sub_rev] at this; linarith
  set x' := z + s • e with hx'
  -- `|x'| ≥ |z|` by convexity
  have hx'z : ‖z‖ ≤ ‖x'‖ := by
    by_contra hc
    push_neg at hc
    have e1 : (t + s) • z = s • p + t • x' := by
      rw [hx', hz]; simp only [smul_add, add_smul, smul_smul]; module
    have h1 : (t + s) * ‖z‖ ≤ s * ‖p‖ + t * ‖x'‖ := by
      have := norm_add_le (s • p) (t • x')
      rw [← e1, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg ht] at this
      exact this
    have h2 : t * ‖x'‖ ≤ t * ‖z‖ := mul_le_mul_of_nonneg_left hc.le ht
    have h3 : s * ‖p‖ ≤ s := by nlinarith
    nlinarith
  have hfar : ρ < ‖x' - x‖ := by
    have := norm_sub_norm_le x' x
    linarith
  have hsL : s ≤ L := by
    have := norm_sub_le x z
    linarith
  have hid : ‖x' - x‖ ^ 2 = 2 * s ^ 2 - 2 * s * ⟪e, x - z⟫_ℝ := by
    have e2 : x' - x = s • e - (x - z) := by rw [hx']; abel
    rw [e2, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs0.le, he, real_inner_smul_left]
    ring
  have hL0 : 0 < L := by linarith [norm_nonneg z]
  have hk : ρ ^ 2 < ‖x' - x‖ ^ 2 := by nlinarith
  -- `e·(x−z) < s − ρ²/(2s) ≤ s (1 − ρ²/(2L²))`
  have h4 : 2 * s * ⟪e, x - z⟫_ℝ < 2 * s ^ 2 - ρ ^ 2 := by linarith
  have h5 : ρ ^ 2 * s ^ 2 ≤ ρ ^ 2 * L ^ 2 := by
    have := pow_le_pow_left₀ hs0.le hsL 2
    nlinarith [sq_nonneg ρ]
  rw [sub_mul, one_mul, div_mul_eq_mul_div, le_sub_iff_add_le, ← le_sub_iff_add_le',
    div_le_iff₀ (by positivity)]
  nlinarith

end InverseProblemsLean.PDE
