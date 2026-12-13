import InverseProblemsLean.Travel.Eikonal
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Non-trapping: `x · p` increases along rays

On the energy surface `|p| = n`, `d/dt (x · p) = (2n² + x · ∇(n²)) / (2n²)`.  Under (NT)
`2n² + x · ∇(n²) ≥ μ > 0` and `n ≤ N` this is `≥ μ/(2N²)`, so `x · p` grows linearly and the
ray leaves every ball in finite time.
-/

open Set Filter Topology InnerProductSpace Real
open scoped NNReal Gradient

namespace InverseProblemsLean.Travel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {n : F → ℝ} (hn : ContDiff ℝ 3 n) (hpos : ∀ x, 0 < n x)
include hn hpos

/-- the derivative of `x · p` on the energy surface -/
lemma xp_rate (z : F × F) (hz : ‖z.2‖ ^ 2 = n z.1 ^ 2) :
    ⟪(rayV n z).1, z.2⟫_ℝ + ⟪z.1, (rayV n z).2⟫_ℝ =
      (2 * n z.1 ^ 2 + 2 * n z.1 * ⟪z.1, ∇ n z.1⟫_ℝ) / (2 * n z.1 ^ 2) := by
  have h0 := (hpos z.1).ne'
  simp only [rayV, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
    RCLike.conj_to_real, hz]
  field_simp

/-- `x · p` grows at least linearly along a ray on the energy surface -/
theorem xp_increase {c : F × F → ℝ} (hc : Continuous c) {γ : ℝ → F × F} (hγ : Continuous γ)
    {T : ℝ} (hT : 0 ≤ T)
    (hγd : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (rayVc n c (γ t)) (Ici t) t)
    (hc1 : ∀ t ∈ Icc 0 T, c (γ t) = 1) (hH : ‖(γ 0).2‖ ^ 2 = n (γ 0).1 ^ 2)
    {μ N : ℝ} (hμ : 0 < μ) (hNT : ∀ x, μ ≤ 2 * n x ^ 2 + 2 * n x * ⟪x, ∇ n x⟫_ℝ)
    (hN : ∀ x, n x ≤ N) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ⟪(γ s).1, (γ s).2⟫_ℝ + μ / (2 * N ^ 2) * (t - s) ≤ ⟪(γ t).1, (γ t).2⟫_ℝ := by
  set f : ℝ → ℝ := fun t => ⟪(γ t).1, (γ t).2⟫_ℝ
  set f' : ℝ → ℝ := fun t =>
    ⟪(γ t).1, (rayVc n c (γ t)).2⟫_ℝ + ⟪(rayVc n c (γ t)).1, (γ t).2⟫_ℝ
  have hV : Continuous (rayVc n c) := hc.smul (contDiff_rayV hn hpos).continuous
  have hf'c : Continuous f' := by
    have h1 := (hV.comp hγ)
    exact ((continuous_fst.comp hγ).inner (continuous_snd.comp h1)).add
      ((continuous_fst.comp h1).inner (continuous_snd.comp hγ))
  have hfc : ContinuousOn f (Icc 0 T) :=
    ((continuous_fst.comp hγ).inner (continuous_snd.comp hγ)).continuousOn
  have hfd : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ici t) t := by
    intro t ht
    have hx := (hasFDerivAt_fst (𝕜 := ℝ) (E := F) (F := F)).comp_hasDerivWithinAt t (hγd t ht)
    have hp := (hasFDerivAt_snd (𝕜 := ℝ) (E := F) (F := F)).comp_hasDerivWithinAt t (hγd t ht)
    have := HasDerivWithinAt.inner ℝ hx hp
    exact this
  have hfD := hasDerivAt_of_right hfc hf'c hfd
  -- the rate on the interior
  have hham : ∀ t ∈ Icc 0 T, ‖(γ t).2‖ ^ 2 = n (γ t).1 ^ 2 := by
    intro t ht
    have h := ham_const hn hpos c (γ := γ) hγ.continuousOn hγd t ht
    unfold ham at h
    have h1 := hpos (γ t).1
    have h2 := hpos (γ 0).1
    rw [hH] at h
    field_simp at h
    nlinarith [h]
  have hN0 : 0 < N := (hpos 0).trans_le (hN 0)
  have hrate : ∀ t ∈ interior (Icc 0 T), μ / (2 * N ^ 2) ≤ deriv f t := by
    intro t ht
    rw [interior_Icc] at ht
    rw [(hfD t ht).deriv]
    have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    simp only [f', rayVc, hc1 t htI, one_smul]
    rw [add_comm, xp_rate hn hpos (γ t) (hham t htI)]
    have hnt := hpos (γ t).1
    have hnN := hN (γ t).1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : n (γ t).1 ^ 2 ≤ N ^ 2 := by gcongr
    nlinarith [hNT (γ t).1]
  have hdiff : DifferentiableOn ℝ f (interior (Icc 0 T)) := by
    rw [interior_Icc]; exact fun t ht => (hfD t ht).differentiableAt.differentiableWithinAt
  intro s hs t ht hst
  have := (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv hfc hdiff hrate s hs t ht hst
  simp only [f] at this
  linarith

/-- consequence: `|x(t)| ≥ (x₀ · p₀ + μ t/(2N²)) / N`, so the ray leaves every ball -/
theorem ray_escapes {c : F × F → ℝ} (hc : Continuous c) {γ : ℝ → F × F} (hγ : Continuous γ)
    {T : ℝ} (hT : 0 ≤ T)
    (hγd : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (rayVc n c (γ t)) (Ici t) t)
    (hc1 : ∀ t ∈ Icc 0 T, c (γ t) = 1) (hH : ‖(γ 0).2‖ ^ 2 = n (γ 0).1 ^ 2)
    {μ N : ℝ} (hμ : 0 < μ) (hNT : ∀ x, μ ≤ 2 * n x ^ 2 + 2 * n x * ⟪x, ∇ n x⟫_ℝ)
    (hN : ∀ x, n x ≤ N) :
    ∀ t ∈ Icc 0 T, (⟪(γ 0).1, (γ 0).2⟫_ℝ + μ / (2 * N ^ 2) * t) / N ≤ ‖(γ t).1‖ := by
  intro t ht
  have h1 := xp_increase hn hpos hc hγ hT hγd hc1 hH hμ hNT hN 0 ⟨le_rfl, hT⟩ t ht ht.1
  rw [sub_zero] at h1
  have hN0 : 0 < N := (hpos 0).trans_le (hN 0)
  have hp : ‖(γ t).2‖ ≤ N := by
    have h := ham_const hn hpos c (γ := γ) hγ.continuousOn hγd t ht
    unfold ham at h
    have h1 := hpos (γ t).1
    have h2 := hpos (γ 0).1
    rw [hH] at h
    field_simp at h
    have hsq : ‖(γ t).2‖ ^ 2 = n (γ t).1 ^ 2 := by nlinarith [h]
    have := (pow_left_inj₀ (norm_nonneg _) h1.le two_ne_zero).mp hsq
    rw [this]; exact hN _
  have hcs := real_inner_le_norm (γ t).1 (γ t).2
  rw [div_le_iff₀ hN0]
  calc _ ≤ ⟪(γ t).1, (γ t).2⟫_ℝ := h1
    _ ≤ ‖(γ t).1‖ * ‖(γ t).2‖ := hcs
    _ ≤ ‖(γ t).1‖ * N := by gcongr

/-- **The times spent in a ball**: they form an interval, of length at most
`4 R N³ / μ` -/
theorem ball_times {c : F × F → ℝ} (hc : Continuous c) {γ : ℝ → F × F} (hγ : Continuous γ)
    {T : ℝ} (hT : 0 ≤ T)
    (hγd : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (rayVc n c (γ t)) (Ici t) t)
    (hc1 : ∀ t ∈ Icc 0 T, c (γ t) = 1) (hH : ‖(γ 0).2‖ ^ 2 = n (γ 0).1 ^ 2)
    {μ N : ℝ} (hμ : 0 < μ) (hNT : ∀ x, μ ≤ 2 * n x ^ 2 + 2 * n x * ⟪x, ∇ n x⟫_ℝ)
    (hN : ∀ x, n x ≤ N) {R : ℝ} :
    (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ‖(γ s).1‖ ≤ R → ‖(γ t).1‖ ≤ R →
      t - s ≤ 4 * R * N ^ 3 / μ) ∧
    (∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ t₃ ∈ Icc 0 T, t₁ ≤ t₂ → t₂ ≤ t₃ →
      ‖(γ t₁).1‖ ≤ R → ‖(γ t₃).1‖ ≤ R → ‖(γ t₂).1‖ ≤ R) := by
  have hinc := xp_increase hn hpos hc hγ hT hγd hc1 hH hμ hNT hN
  have hN0 : 0 < N := (hpos 0).trans_le (hN 0)
  have hham : ∀ t ∈ Icc 0 T, ‖(γ t).2‖ = n (γ t).1 := by
    intro t ht
    have h := ham_const hn hpos c (γ := γ) hγ.continuousOn hγd t ht
    unfold ham at h
    have h1 := hpos (γ t).1
    have h2 := hpos (γ 0).1
    rw [hH] at h
    field_simp at h
    exact (pow_left_inj₀ (norm_nonneg _) h1.le two_ne_zero).mp (by nlinarith [h])
  have hxp : ∀ t ∈ Icc 0 T, ‖(γ t).1‖ ≤ R → |⟪(γ t).1, (γ t).2⟫_ℝ| ≤ R * N := by
    intro t ht hR
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hham t ht]
    exact mul_le_mul hR (hN _) (hpos _).le ((norm_nonneg _).trans hR)
  constructor
  · intro s hs t ht hst hRs hRt
    have h1 := hinc s hs t ht hst
    have h2 := hxp s hs hRs
    have h3 := hxp t ht hRt
    have hR0 : 0 ≤ R := (norm_nonneg _).trans hRs
    rw [abs_le] at h2 h3
    have hk : μ / (2 * N ^ 2) * (t - s) ≤ 2 * (R * N) := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hk
    rw [le_div_iff₀ hμ]
    nlinarith
  · intro t₁ h₁ t₂ h₂ t₃ h₃ h12 h23 hR1 hR3
    -- `‖x‖²` has derivative `2 ⟨x, p⟩ / n²`
    set g : ℝ → ℝ := fun t => ‖(γ t).1‖ ^ 2
    set g' : ℝ → ℝ := fun t => 2 * ⟪(γ t).1, (rayVc n c (γ t)).1⟫_ℝ
    have hV : Continuous (rayVc n c) := hc.smul (contDiff_rayV hn hpos).continuous
    have hg'c : Continuous g' :=
      continuous_const.mul ((continuous_fst.comp hγ).inner (continuous_fst.comp (hV.comp hγ)))
    have hgc : Continuous g := (continuous_fst.comp hγ).norm.pow 2
    have hgd : ∀ t ∈ Ico 0 T, HasDerivWithinAt g (g' t) (Ici t) t := by
      intro t ht
      have hx := (hasFDerivAt_fst (𝕜 := ℝ) (E := F) (F := F)).comp_hasDerivWithinAt t (hγd t ht)
      exact HasDerivWithinAt.norm_sq hx
    have hgD := hasDerivAt_of_right hgc.continuousOn hg'c hgd
    have hval : ∀ t ∈ Icc 0 T, g' t = 2 * ⟪(γ t).1, (γ t).2⟫_ℝ / n (γ t).1 ^ 2 := by
      intro t ht
      simp only [g', rayVc, hc1 t ht, one_smul, rayV, inner_smul_right]
      have := (hpos (γ t).1).ne'
      field_simp
    -- monotonicity of `f = ⟨x, p⟩`
    rcases le_total ⟪(γ t₂).1, (γ t₂).2⟫_ℝ 0 with hf | hf
    · -- `g` is antitone on `[t₁, t₂]`
      have hsub : Icc t₁ t₂ ⊆ Icc 0 T := Icc_subset_Icc h₁.1 h₂.2
      have hanti : AntitoneOn g (Icc t₁ t₂) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hgc.continuousOn ?_ ?_
        · rw [interior_Icc]; intro t ht
          exact (hgD t ⟨h₁.1.trans_lt ht.1, ht.2.trans_le h₂.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro t ht
          have htI := hsub (Ioo_subset_Icc_self ht)
          rw [(hgD t ⟨(h₁.1.trans_lt ht.1), ht.2.trans_le h₂.2⟩).deriv, hval t htI]
          have hft : ⟪(γ t).1, (γ t).2⟫_ℝ ≤ 0 := by
            have := hinc t htI t₂ h₂ ht.2.le
            nlinarith [mul_nonneg (div_nonneg hμ.le (by positivity : (0:ℝ) ≤ 2 * N ^ 2))
              (sub_nonneg.mpr ht.2.le)]
          have := hpos (γ t).1
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have := hanti ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
      have hg1 : g t₁ ≤ R ^ 2 := by
        simp only [g]; exact pow_le_pow_left₀ (norm_nonneg _) hR1 2
      have hR0 : 0 ≤ R := (norm_nonneg _).trans hR1
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR0 two_ne_zero).mp (this.trans hg1)
    · -- `g` is monotone on `[t₂, t₃]`
      have hsub : Icc t₂ t₃ ⊆ Icc 0 T := Icc_subset_Icc h₂.1 h₃.2
      have hmono : MonotoneOn g (Icc t₂ t₃) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hgc.continuousOn ?_ ?_
        · rw [interior_Icc]; intro t ht
          exact (hgD t ⟨h₂.1.trans_lt ht.1, ht.2.trans_le h₃.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro t ht
          have htI := hsub (Ioo_subset_Icc_self ht)
          rw [(hgD t ⟨h₂.1.trans_lt ht.1, ht.2.trans_le h₃.2⟩).deriv, hval t htI]
          have hft : 0 ≤ ⟪(γ t).1, (γ t).2⟫_ℝ := by
            have := hinc t₂ h₂ t htI ht.1.le
            nlinarith [mul_nonneg (div_nonneg hμ.le (by positivity : (0:ℝ) ≤ 2 * N ^ 2))
              (sub_nonneg.mpr ht.1.le)]
          have := hpos (γ t).1
          positivity
      have := hmono ⟨le_rfl, h23⟩ ⟨h23, le_rfl⟩ h23
      have hg3 : g t₃ ≤ R ^ 2 := by
        simp only [g]; exact pow_le_pow_left₀ (norm_nonneg _) hR3 2
      have hR0 : 0 ≤ R := (norm_nonneg _).trans hR3
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR0 two_ne_zero).mp (this.trans hg3)

end InverseProblemsLean.Travel
