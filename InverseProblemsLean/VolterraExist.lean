import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Existence for Volterra equations of the second kind (backward form)

For a continuous kernel `K` with `‖K‖ ≤ κ` and `K x t = 0` for `t > b`, and continuous bounded `f`,
the Neumann series `φ = Σ δₙ`, `δ₀ = f`, `δₙ₊₁(x) = ∫_x^b K(x,t) δₙ(t) dt`, converges
(`‖δₙ(x)‖ ≤ M (κ|b-x|)ⁿ/n!`) to a continuous solution of `φ(x) = f(x) + ∫_x^b K(x,t) φ(t) dt`
for all `x`. -/

open MeasureTheory Set Filter Topology intervalIntegral

namespace InverseProblemsLean.Volterra

variable {K : ℝ → ℝ → ℂ} {f : ℝ → ℂ} {b κ M : ℝ}

/-- the Volterra operator `g ↦ ∫_x^b K(x,t) g(t) dt` -/
noncomputable def Vop (K : ℝ → ℝ → ℂ) (b : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in x..b, K x t * g t

/-- the Neumann terms -/
noncomputable def delta (K : ℝ → ℝ → ℂ) (b : ℝ) (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => f
  | n + 1 => Vop K b (delta K b f n)

/-- the solution `Σ δₙ` -/
noncomputable def sol (K : ℝ → ℝ → ℂ) (b : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' n, delta K b f n x

lemma continuous_Vop (hK : Continuous (Function.uncurry K)) {g : ℝ → ℂ} (hg : Continuous g) :
    Continuous (Vop K b g) := by
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (f := fun x t => K x t * g t) (a₀ := b)
    (hK.mul (hg.comp continuous_snd)) continuous_id
  have e : Vop K b g = fun x => -∫ t in b..x, K x t * g t := by
    funext x; simp only [Vop]; rw [integral_symm]
  rw [e]; exact h.neg

lemma Vop_of_ge (hK0 : ∀ x t, b < t → K x t = 0) (g : ℝ → ℂ) {x : ℝ} (hx : b ≤ x) :
    Vop K b g x = 0 := by
  simp only [Vop]
  rw [integral_symm, neg_eq_zero]
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℂ)) ?_]
  · simp
  · refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le hx] at ht
    simp [hK0 x t ht.1]

lemma continuous_delta (hK : Continuous (Function.uncurry K)) (hf : Continuous f) :
    ∀ n, Continuous (delta K b f n)
  | 0 => hf
  | n + 1 => continuous_Vop hK (continuous_delta hK hf n)

lemma integral_pow_bound (n : ℕ) {x : ℝ} (hx : x ≤ b) (C : ℝ) :
    ∫ t in x..b, C * (b - t) ^ n = C * (b - x) ^ (n + 1) / (n + 1) := by
  rw [intervalIntegral.integral_const_mul]
  have := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ n) (a := x) (b := b) b
  rw [this, sub_self, integral_pow]
  simp; ring

lemma norm_delta_le (hκ : 0 ≤ κ) (hKb : ∀ x t, ‖K x t‖ ≤ κ) (hK0 : ∀ x t, b < t → K x t = 0)
    (hK : Continuous (Function.uncurry K)) (hf : Continuous f) (hfM : ∀ x, ‖f x‖ ≤ M) :
    ∀ n x, ‖delta K b f n x‖ ≤ M * (κ * |b - x|) ^ n / n.factorial := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hfM 0)
  intro n
  induction n with
  | zero =>
    intro x
    simp only [delta, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    exact hfM x
  | succ n ih =>
    intro x
    rcases le_or_gt b x with hx | hx
    · simp only [delta]; rw [Vop_of_ge hK0 _ hx, norm_zero]; positivity
    · simp only [delta, Vop]
      have hb : ∀ t ∈ Ioc x b, ‖K x t * delta K b f n t‖ ≤ M * κ ^ (n + 1) / n.factorial * (b - t) ^ n := by
        intro t ht
        rw [norm_mul]
        have h1 := ih t
        rw [abs_of_nonneg (by linarith [ht.2])] at h1
        calc ‖K x t‖ * ‖delta K b f n t‖ ≤ κ * (M * (κ * (b - t)) ^ n / n.factorial) :=
              mul_le_mul (hKb x t) h1 (norm_nonneg _) hκ
          _ = M * κ ^ (n + 1) / n.factorial * (b - t) ^ n := by rw [mul_pow]; ring
      refine (intervalIntegral.norm_integral_le_of_norm_le hx.le
        (Eventually.of_forall fun t ht => hb t ht) ?_).trans ?_
      · exact (by fun_prop : Continuous fun t : ℝ => M * κ ^ (n + 1) / n.factorial * (b - t) ^ n).intervalIntegrable _ _
      · rw [integral_pow_bound n hx.le, abs_of_pos (by linarith), Nat.factorial_succ]
        push_cast
        rw [mul_pow]
        have : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
        field_simp
        ring_nf
        exact le_rfl

lemma summable_bound (κ M r : ℝ) :
    Summable fun n : ℕ => M * (κ * r) ^ n / n.factorial := by
  have := (Real.summable_pow_div_factorial (κ * r)).mul_left M
  refine this.congr fun n => ?_
  ring

section main

variable (hκ : 0 ≤ κ) (hKb : ∀ x t, ‖K x t‖ ≤ κ) (hK0 : ∀ x t, b < t → K x t = 0)
  (hK : Continuous (Function.uncurry K)) (hf : Continuous f) (hfM : ∀ x, ‖f x‖ ≤ M)
include hκ hKb hK0 hK hf hfM

lemma summable_delta (x : ℝ) : Summable fun n => delta K b f n x :=
  Summable.of_norm_bounded (summable_bound κ M |b - x|)
    fun n => norm_delta_le hκ hKb hK0 hK hf hfM n x

lemma continuous_sol : Continuous (sol K b f) := by
  rw [continuous_iff_continuousAt]
  intro x0
  set R := |b - x0| + 1
  have hc : ContinuousOn (sol K b f) (Icc (x0 - 1) (x0 + 1)) := by
    refine continuousOn_tsum (fun n => (continuous_delta hK hf n).continuousOn)
      (summable_bound κ M R) fun n x hx => ?_
    refine (norm_delta_le hκ hKb hK0 hK hf hfM n x).trans ?_
    have hM : 0 ≤ M := (norm_nonneg _).trans (hfM 0)
    have hxr : |b - x| ≤ R := by
      have : |b - x| ≤ |b - x0| + |x0 - x| := by
        calc |b - x| = |(b - x0) + (x0 - x)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have h2 : |x0 - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      simp only [R]; linarith
    gcongr
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- **existence**: `φ = Σ δₙ` solves `φ(x) = f(x) + ∫_x^b K(x,t) φ(t) dt` for every `x`. -/
theorem sol_eq (x : ℝ) : sol K b f x = f x + ∫ t in x..b, K x t * sol K b f t := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hfM 0)
  have hs := summable_delta hκ hKb hK0 hK hf hfM x
  rw [sol, hs.tsum_eq_zero_add]
  congr 1
  have hbd : ∀ n, ∀ t ∈ uIoc x b, ‖K x t * delta K b f n t‖ ≤ κ * (M * (κ * |b - x|) ^ n / n.factorial) := by
    intro n t ht
    rw [norm_mul]
    refine mul_le_mul (hKb x t) ((norm_delta_le hκ hKb hK0 hK hf hfM n t).trans ?_) (norm_nonneg _) hκ
    have : |b - t| ≤ |b - x| := by
      rcases le_total x b with h | h
      · rw [uIoc_of_le h] at ht
        rw [abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg (by linarith)]; linarith [ht.1]
      · rw [uIoc_of_ge h] at ht
        rw [abs_of_nonpos (by linarith [ht.1]), abs_of_nonpos (by linarith)]; linarith [ht.2]
    gcongr
  have hH := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := x) (b := b)
    (F := fun n t => K x t * delta K b f n t) (f := fun t => K x t * sol K b f t)
    (fun n _ => κ * (M * (κ * |b - x|) ^ n / n.factorial))
    (fun n => by
      have h : Continuous fun t => K x t * delta K b f n t :=
        (hK.comp (continuous_const.prodMk continuous_id)).mul (continuous_delta hK hf n)
      exact h.aestronglyMeasurable)
    (fun n => Eventually.of_forall fun t ht => hbd n t ht)
    (Eventually.of_forall fun t _ => (summable_bound κ M |b - x|).mul_left κ)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ => (summable_delta hκ hKb hK0 hK hf hfM t).hasSum.mul_left (K x t))
  rw [← hH.tsum_eq]
  rfl

end main

end InverseProblemsLean.Volterra
