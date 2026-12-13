import InverseProblemsLean.PDE.UniqueCont

/-!
# Unique continuation: the main theorem

`unique_cont` (Hörmander, Thm 28.3.4, for `P = div(a∇·) + β·∇ + γ` with real coefficients).
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Unique continuation** across a pseudo-convex level set of `φ` -/
theorem unique_cont {a : E → E →L[ℝ] E} (hsym : ∀ x u v, ⟪a x u, v⟫_ℝ = ⟪u, a x v⟫_ℝ)
    (ha : ContDiff ℝ 3 a) {β : E → E} {γ : E → ℝ} (hβ : Continuous β) (hγ : Continuous γ)
    {φ : E → ℝ} (hφ : ContDiff ℝ 4 φ) (q : E)
    (hP : ⟪a q (gradv φ q), gradv φ q⟫_ℝ ≠ 0)
    (hPC : ∀ ζ : E, ζ ≠ 0 → ⟪a q ζ, ζ⟫_ℝ = 0 → ⟪a q (gradv φ q), ζ⟫_ℝ = 0 → 0 < Gf a φ q ζ)
    {u : E → ℝ} (hu : ContDiff ℝ 3 u) {ρ : ℝ} (hρ : 0 < ρ)
    (hPu : ∀ x ∈ ball q ρ, Pop a β γ u x = 0) (hz : ∀ x ∈ ball q ρ, φ q < φ x → u x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ ball q δ, u x = 0 := by
  obtain ⟨ε, L0, hε, hL0, hpc⟩ := hpc_of_PC hsym (hφ.of_le (by norm_num)) q hP hPC
  have hΨc : ContDiff ℝ 4 fun y => Real.exp (L0 * (φ y - ε * ‖y - q‖ ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (hφ.sub (contDiff_const.mul (contDiff_nsq q))))
  have hpc' := hpc L0 le_rfl
  generalize hΨdef : (fun y => Real.exp (L0 * (φ y - ε * ‖y - q‖ ^ 2))) = Ψ at hΨc hpc'
  obtain ⟨r, C, τ₁, hr, hC, hτ₁, hcar⟩ := carleman_P hsym ha hΨc q hpc' hβ hγ
  have hΨcont := hΨc.continuous
  have hΨx : ∀ x, Ψ x = Real.exp (L0 * (φ x - ε * ‖x - q‖ ^ 2)) := fun x => by rw [← hΨdef]
  obtain ⟨r', hr'⟩ : ∃ r', r' = min r ρ := ⟨_, rfl⟩
  have hr'0 : 0 < r' := by rw [hr']; exact lt_min hr hρ
  have hr'r : r' ≤ r := by rw [hr']; exact min_le_left _ _
  have hr'ρ : r' ≤ ρ := by rw [hr']; exact min_le_right _ _
  obtain ⟨χ, hχc, hχ1, hχs⟩ := cutoff_exists q (by positivity : 0 < r' / 3)
    (by linarith : r' / 3 < r' / 2)
  have hv : ContDiff ℝ 3 fun y => χ y * u y := hχc.mul hu
  have hvs : tsupport (fun y => χ y * u y) ⊆ ball q r' :=
    tsupport_mul_subset_left.trans (hχs.trans (closedBall_subset_ball (by linarith)))
  have hvr : tsupport (fun y => χ y * u y) ⊆ ball q r := hvs.trans (ball_subset_ball hr'r)
  have hvρ : tsupport (fun y => χ y * u y) ⊆ ball q ρ := hvs.trans (ball_subset_ball hr'ρ)
  have hPv := pv_vanish hφ.continuous hPu hz (by linarith : r' / 3 ≤ ρ) hχ1 hvρ
  obtain ⟨m, hm⟩ : ∃ m, m = ε * (r' / 3) ^ 2 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hφ1c : Continuous fun y => φ y - ε * ‖y - q‖ ^ 2 :=
    hφ.continuous.sub (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  obtain ⟨δ0, hδ0, hδ0'⟩ := Metric.continuousAt_iff.1 (hφ1c.continuousAt (x := q)) (m / 2) (by positivity)
  obtain ⟨Ψ1, hΨ1⟩ : ∃ Ψ1, Ψ1 = Real.exp (L0 * (φ q - m)) := ⟨_, rfl⟩
  have hfar : ∀ x, Pop a β γ (fun y => χ y * u y) x ≠ 0 → Ψ x ≤ Ψ1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hPv x hx
    rw [hΨx, hΨ1, Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_left _ hL0.le
    have : (r' / 3) ^ 2 ≤ ‖x - q‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [hm]; nlinarith
  have hnear : ∀ x ∈ ball q (min δ0 (r' / 3)), Ψ1 ≤ Ψ x ∧ χ x * u x = u x := by
    intro x hx
    refine ⟨?_, by rw [hχ1 x (ball_subset_ball (min_le_right _ _) hx), one_mul]⟩
    have hx0 : dist x q < δ0 := lt_of_lt_of_le hx (min_le_left _ _)
    have := hδ0' hx0
    simp only [sub_self, norm_zero] at this
    rw [Real.dist_eq, abs_lt] at this
    rw [hΨx, hΨ1, Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_left _ hL0.le
    nlinarith [this.1]
  have hout : ∀ x, x ∉ closedBall q r →
      χ x * u x = 0 ∧ Pop a β γ (fun y => χ y * u y) x = 0 := by
    intro x hx
    have hn : x ∉ tsupport (fun y => χ y * u y) := fun h => hx (ball_subset_closedBall (hvr h))
    exact ⟨image_eq_zero_of_notMem_tsupport (f := fun y => χ y * u y) hn, pop_zero_of_notMem hn⟩
  refine ⟨min δ0 (r' / 3), lt_min hδ0 (by positivity), ?_⟩
  apply u_zero_of_integral hu.continuous
  apply le_zero_of_cube (τ₁ := τ₁) (K := C * ∫ x, Pop a β γ (fun y => χ y * u y) x ^ 2)
  intro τ hτ
  have hτ0 : 0 ≤ τ := by linarith
  have key := hcar τ hτ _ hv hvr
  exact uc_step (v := fun y => χ y * u y) (Pv := Pop a β γ (fun y => χ y * u y)) (τ := τ) (C := C)
    hΨcont hv.continuous hu.continuous (pop_continuous ha hβ hγ hv)
    (isCompact_closedBall q r) hout hfar hnear hC hτ0 key

end InverseProblemsLean.PDE
