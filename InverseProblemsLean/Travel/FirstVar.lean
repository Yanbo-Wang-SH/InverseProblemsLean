import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# The first variation of travel time: the linearization is the X-ray transform

`Γ_n = min_γ L_n(γ)`, `L_n(γ) = ∫₀¹ n(γ) |γ'|`.  For `n_t = n + t h` the cost is affine in `t`:
`L_{n_t}(γ) = L_n(γ) + t X_h(γ)`, `X_h(γ) = ∫₀¹ h(γ)|γ'|`.  If `γ_t` is a minimizer for `n_t`
(within any class of admissible curves containing all `γ_t`) and `γ_t → γ_0` pointwise with a
uniform bound, then `t ↦ Γ_{n_t}` is differentiable at `0` with derivative `X_h(γ_0)`, the
X-ray transform of `h` along the ray of `n` — the linearization of travel-time tomography.

The argument is the envelope (Danskin) argument: `t X_h(γ_t) ≤ Γ_t - Γ_0 ≤ t X_h(γ_0)`.
-/

open Set Filter Topology Asymptotics MeasureTheory intervalIntegral

namespace InverseProblemsLean.Travel

/-- **envelope lemma**: `t g(t) ≤ F t - F 0 ≤ t a` and `g → a` give `F'(0) = a` -/
theorem envelope {F g : ℝ → ℝ} {a : ℝ} (h : ∀ t, t * g t ≤ F t - F 0 ∧ F t - F 0 ≤ t * a)
    (hg : Tendsto g (𝓝 0) (𝓝 a)) : HasDerivAt F a 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, smul_eq_mul]
  have hb : ∀ t, ‖F t - F 0 - t * a‖ ≤ ‖g t - a‖ * ‖t‖ := by
    intro t
    obtain ⟨h1, h2⟩ := h t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    constructor
    · rcases le_total 0 t with ht | ht
      · nlinarith [neg_abs_le (g t - a), abs_nonneg (g t - a), abs_of_nonneg ht]
      · nlinarith [le_abs_self (g t - a), abs_nonneg (g t - a), abs_of_nonpos ht]
    · rcases le_total 0 t with ht | ht
      · nlinarith [abs_nonneg (g t - a), abs_of_nonneg ht]
      · nlinarith [abs_nonneg (g t - a), abs_of_nonpos ht]
  have hg0 : Tendsto (fun t => g t - a) (𝓝 0) (𝓝 0) := by
    simpa using hg.sub_const a
  refine IsLittleO.of_bound fun ε hε => ?_
  have := (hg0.eventually (Metric.ball_mem_nhds 0 hε))
  filter_upwards [this] with t ht
  have ht' : ‖g t - a‖ < ε := by simpa [dist_zero_right] using ht
  exact (hb t).trans (mul_le_mul_of_nonneg_right ht'.le (norm_nonneg _))

variable {E : Type*} [NormedAddCommGroup E]

/-- the length of a curve `(c, c')` in the medium `n` -/
noncomputable def len (n : E → ℝ) (c c' : ℝ → E) : ℝ := ∫ s in (0:ℝ)..1, n (c s) * ‖c' s‖

lemma len_add (n h : E → ℝ) (t : ℝ) {c c' : ℝ → E} (hn : Continuous n) (hh : Continuous h)
    (hc : Continuous c) (hc' : Continuous c') :
    len (fun x => n x + t * h x) c c' = len n c c' + t * len h c c' := by
  unfold len
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · congr 1; funext s; ring
  · exact ((hn.comp hc).mul (continuous_norm.comp hc')).intervalIntegrable _ _
  · exact (continuous_const.mul ((hh.comp hc).mul (continuous_norm.comp hc'))).intervalIntegrable _ _

/-- **first variation of travel time**.  `Γ t` is the travel time in `n + t h`, realized by the
admissible curve `(γ t, γ' t)` and minimal over the admissible class `A`; the curves converge
pointwise to `(γ 0, γ' 0)` as `t → 0` with a uniform bound on `|h(γ)||γ'|`. -/
theorem first_variation {n h : E → ℝ} (hn : Continuous n) (hh : Continuous h)
    {A : Set ((ℝ → E) × (ℝ → E))} (hA : ∀ c ∈ A, Continuous c.1 ∧ Continuous c.2)
    {Γ : ℝ → ℝ} {γ γ' : ℝ → ℝ → E} (hγA : ∀ t, (γ t, γ' t) ∈ A)
    (hreal : ∀ t, Γ t = len (fun x => n x + t * h x) (γ t) (γ' t))
    (hmin : ∀ t, ∀ c ∈ A, Γ t ≤ len (fun x => n x + t * h x) c.1 c.2)
    (hconv : ∀ s ∈ Icc (0:ℝ) 1, Tendsto (fun t => γ t s) (𝓝 0) (𝓝 (γ 0 s)) ∧
      Tendsto (fun t => γ' t s) (𝓝 0) (𝓝 (γ' 0 s)))
    {B : ℝ} (hB : ∀ᶠ t in 𝓝 0, ∀ s ∈ Icc (0:ℝ) 1, |h (γ t s)| * ‖γ' t s‖ ≤ B) :
    HasDerivAt Γ (len h (γ 0) (γ' 0)) 0 := by
  have hL : ∀ t c c', (c, c') ∈ A → len (fun x => n x + t * h x) c c' = len n c c' + t * len h c c' :=
    fun t c c' hc => len_add n h t hn hh (hA _ hc).1 (hA _ hc).2
  have hΓ0 : Γ 0 = len n (γ 0) (γ' 0) := by rw [hreal 0]; simp
  refine envelope (g := fun t => len h (γ t) (γ' t)) (fun t => ⟨?_, ?_⟩) ?_
  · -- `Γ 0 ≤ L_n(γ t) = Γ t - t X(γ t)`
    have h1 := hmin 0 _ (hγA t)
    have h2 := hL t _ _ (hγA t)
    simp only [zero_mul, add_zero] at h1
    rw [hreal t, h2, hΓ0]
    have : len n (γ 0) (γ' 0) ≤ len n (γ t) (γ' t) := by rw [← hΓ0]; exact h1
    linarith
  · -- `Γ t ≤ L_{n_t}(γ 0) = Γ 0 + t X(γ 0)`
    have h1 := hmin t _ (hγA 0)
    rw [hL t _ _ (hγA 0)] at h1
    rw [hΓ0]; linarith
  · -- dominated convergence
    unfold len
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
      intervalIntegrable_const ?_
    · exact Eventually.of_forall fun t =>
        ((hh.comp (hA _ (hγA t)).1).mul (continuous_norm.comp (hA _ (hγA t)).2)).aestronglyMeasurable
    · filter_upwards [hB] with t ht
      refine ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le zero_le_one] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_norm]
      exact ht s ⟨hs.1.le, hs.2⟩
    · refine ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le zero_le_one] at hs
      obtain ⟨c1, c2⟩ := hconv s ⟨hs.1.le, hs.2⟩
      exact ((hh.tendsto _).comp c1).mul ((continuous_norm.tendsto _).comp c2)

end InverseProblemsLean.Travel
