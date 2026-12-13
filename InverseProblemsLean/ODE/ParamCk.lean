import InverseProblemsLean.ODE.Ck

/-!
# Joint regularity of flows in a parameter and the initial point

A family `V τ` of fields, jointly `C^{k+1}` in `(τ, z)` for `|τ| < r` and supported in a fixed
compact set in `z`.  Freezing the parameter as an extra coordinate, `(τ̇, ż) = (0, χ(τ) V τ z)`
with a bump `χ = 1` near `0` gives a compactly supported `C^{k+1}` field on `ℝ × E`; its flow
is `(τ, φ^τ_s a)` for small `τ`, so `(τ, a) ↦ φ^τ_s a` is `C^k` near `τ = 0`.
-/

open Set Filter Topology Real
open scoped NNReal

namespace InverseProblemsLean.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- the frozen-parameter field -/
noncomputable def frozV (V : ℝ → E → E) (χ : ℝ → ℝ) (q : ℝ × E) : ℝ × E :=
  (0, χ q.1 • V q.1 q.2)

theorem flow_param_contDiff (k : ℕ) {V : ℝ → E → E} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) (fun q : ℝ × E => V q.1 q.2)
      (Ioo (-r) r ×ˢ univ))
    {Kz : Set E} (hKz : IsCompact Kz) (hsupp : ∀ τ, ∀ z ∉ Kz, V τ z = 0)
    {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → ℝ → E → E} (hφ0 : ∀ τ a, φ τ 0 a = a)
    (hφc : ∀ τ a, Continuous fun s => φ τ s a)
    (hφd : ∀ τ a, ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun s => φ τ s a) (V τ (φ τ s a)) (Ici s) s) :
    ∀ s ∈ Icc 0 T, ContDiffOn ℝ k (fun q : ℝ × E => φ q.1 s q.2) (Ioo (-(r / 3)) (r / 3) ×ˢ univ) := by
  -- the bump in the parameter
  let χ : ContDiffBump (0 : ℝ) := ⟨r / 3, r / 2, by positivity, by linarith⟩
  set W := frozV V χ with hW
  have hSo : IsOpen (Ioo (-r) r ×ˢ (univ : Set E)) := isOpen_Ioo.prod isOpen_univ
  have hWc : ContDiff ℝ ((k : WithTop ℕ∞) + 1) W := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : |q.1| < r
    · have hqS : q ∈ Ioo (-r) r ×ˢ (univ : Set E) := ⟨abs_lt.mp hq, mem_univ _⟩
      have h1 := (hV.contDiffAt (hSo.mem_nhds hqS))
      have h2 : ContDiffAt ℝ ((k : WithTop ℕ∞) + 1) (fun q : ℝ × E => χ q.1) q :=
        (χ.contDiff.comp contDiff_fst).contDiffAt
      exact contDiffAt_const.prodMk (h2.smul h1)
    · have hzero : W =ᶠ[𝓝 q] fun _ => 0 := by
        have hopen : IsOpen {p : ℝ × E | r / 2 < |p.1|} :=
          isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
        have hmem : q ∈ {p : ℝ × E | r / 2 < |p.1|} := by
          simp only [mem_setOf_eq]; push_neg at hq; linarith
        filter_upwards [hopen.mem_nhds hmem] with p hp
        have : χ p.1 = 0 := χ.zero_of_le_dist (by
          simp only [Real.dist_eq, sub_zero]; exact hp.le)
        simp [hW, frozV, this]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hWs : HasCompactSupport W := by
    refine HasCompactSupport.intro ((isCompact_closedBall (0:ℝ) (r / 2)).prod hKz)
      fun q hq => ?_
    simp only [hW, frozV]
    by_cases h1 : q.1 ∈ Metric.closedBall (0:ℝ) (r / 2)
    · have h2 : q.2 ∉ Kz := fun h2 => hq ⟨h1, h2⟩
      simp [hsupp q.1 q.2 h2]
    · have : χ q.1 = 0 := χ.zero_of_le_dist (by
        simp only [Metric.mem_closedBall, not_le] at h1; exact h1.le)
      simp [this]
  -- the flow of the frozen system
  have hW1 : ContDiff ℝ 1 W := hWc.of_le le_add_self
  obtain ⟨LW, hLW⟩ := (hW1.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hWs.fderiv (𝕜 := ℝ))
  have hLW0 : 0 ≤ LW := (norm_nonneg _).trans (hLW 0)
  obtain ⟨KW, hKW⟩ := hW1.lipschitzWith_of_hasCompactSupport hWs (by norm_num)
  obtain ⟨ψ, hψ0, hψc, hψd⟩ := flow_exists (V := W) (DV := fderiv ℝ W) (L := ⟨LW, hLW0⟩)
    (fun x => ((hW1.differentiable (by norm_num)) x).hasFDerivAt) (fun x => hLW x) hT
  intro s hs
  have hψk := flow_contDiff k hWc hWs hT hψ0 hψc hψd s hs
  -- identification for small parameter
  have hid : ∀ q ∈ Ioo (-(r / 3)) (r / 3) ×ˢ (univ : Set E), ψ s q = (q.1, φ q.1 s q.2) := by
    rintro ⟨τ, a⟩ ⟨hτ, -⟩
    have hχ : χ τ = 1 := χ.one_of_mem_closedBall (by
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (abs_lt.mpr hτ).le)
    have hsol : ∀ u ∈ Ico 0 T, HasDerivWithinAt (fun u => ((τ, φ τ u a) : ℝ × E))
        (W (τ, φ τ u a)) (Ici u) u := by
      intro u hu
      have := (hasDerivWithinAt_const u (Ici u) τ).prodMk (hφd τ a u hu)
      convert this using 1
      simp [hW, frozV, hχ]
    exact sol_unique hKW (hψc (τ, a)).continuousOn (hψd (τ, a))
      (continuous_const.prodMk (hφc τ a)).continuousOn hsol (by rw [hψ0, hφ0]) s hs
  have : ContDiffOn ℝ k (fun q => (ψ s q).2) (Ioo (-(r / 3)) (r / 3) ×ˢ univ) :=
    (contDiff_snd.comp hψk).contDiffOn
  exact this.congr fun q hq => by rw [hid q hq]

end InverseProblemsLean.ODE
