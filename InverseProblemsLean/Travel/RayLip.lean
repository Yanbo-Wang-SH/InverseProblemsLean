import InverseProblemsLean.Travel.RayConv

/-!
# The cut-off ray field depends Lipschitz-continuously on the medium

For `n_t = n + t h` positive for `|t| < r`, `‖V_{n_t} - V_n‖_∞ ≤ C |t|` for `|t| ≤ r/2`.
-/

open Set Filter Topology InnerProductSpace Real
open scoped NNReal Gradient

namespace InverseProblemsLean.Travel

/-- a `C¹` function of `(t, z)` is Lipschitz in `t`, uniformly for `z` in a compact set -/
lemma lip_param {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {Ψ : ℝ × X → Y} {S : Set (ℝ × X)} (hSo : IsOpen S)
    (hΨ : ContDiffOn ℝ 1 Ψ S) {a : ℝ} {Kt : Set X} (hK : IsCompact Kt)
    (hKS : Icc (-a) a ×ˢ Kt ⊆ S) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (-a) a, ∀ z ∈ Kt, ‖Ψ (t, z) - Ψ (0, z)‖ ≤ C * |t| := by
  have hK2 : IsCompact (Icc (-a) a ×ˢ Kt) := isCompact_Icc.prod hK
  have hfc : ContinuousOn (fderiv ℝ Ψ) S := hΨ.continuousOn_fderiv_of_isOpen hSo (by norm_num)
  obtain ⟨M, hM⟩ := hK2.exists_bound_of_continuousOn (hfc.mono hKS)
  refine ⟨max M 0, le_max_right _ _, fun t ht z hz => ?_⟩
  set s : Set (ℝ × X) := Icc (-a) a ×ˢ {z}
  have hsK : s ⊆ Icc (-a) a ×ˢ Kt := prod_mono le_rfl (by simpa using hz)
  have hder : ∀ q ∈ s, HasFDerivWithinAt Ψ (fderiv ℝ Ψ q) s q := by
    intro q hq
    have hqS := hKS (hsK hq)
    exact ((hΨ.differentiableOn (by norm_num) q hqS).differentiableAt
      (hSo.mem_nhds hqS)).hasFDerivAt.hasFDerivWithinAt
  have hb : ∀ q ∈ s, ‖fderiv ℝ Ψ q‖ ≤ max M 0 := fun q hq =>
    (hM q (hsK hq)).trans (le_max_left _ _)
  have hconv : Convex ℝ s := (convex_Icc _ _).prod (convex_singleton z)
  have ha : 0 ≤ a := by linarith [ht.1, ht.2]
  have h0s : ((0:ℝ), z) ∈ s := ⟨⟨by linarith, ha⟩, rfl⟩
  have hts : (t, z) ∈ s := ⟨ht, rfl⟩
  have := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hb h0s hts
  convert this using 2
  simp [Prod.norm_def]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

lemma contDiff_grad' {h : F → ℝ} (hh : ContDiff ℝ 2 h) : ContDiff ℝ 1 (∇ h) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (by norm_num)
  have : ∇ h = (toDual ℝ F).symm ∘ fderiv ℝ h := by funext x; rfl
  rw [this]
  exact (toDual ℝ F).symm.toContinuousLinearEquiv.contDiff.comp h1

theorem rayVc_lin {n h : F → ℝ} (hn : ContDiff ℝ 2 n) (hh : ContDiff ℝ 2 h) {r : ℝ}
    (hr : 0 < r) (hposr : ∀ t ∈ Ioo (-r) r, ∀ x, 0 < n x + t * h x)
    {c : F × F → ℝ} (hc : ContDiff ℝ 1 c) (hcs : HasCompactSupport c) :
    ∃ C, ∀ t ∈ Icc (-(r / 2)) (r / 2), ∀ z,
      dist (rayVc (fun x => n x + t * h x) c z) (rayVc n c z) ≤ C * |t| := by
  set S : Set (ℝ × (F × F)) := Ioo (-r) r ×ˢ univ with hS
  have hSo : IsOpen S := isOpen_Ioo.prod isOpen_univ
  set N : ℝ × (F × F) → ℝ := fun q => n q.2.1 + q.1 * h q.2.1 with hN
  set Ψ : ℝ × (F × F) → F × F := fun q => c q.2 • ((N q)⁻¹ ^ 2 • q.2.2,
    (‖q.2.2‖ ^ 2 * (N q)⁻¹ ^ 3) • (∇ n q.2.1 + q.1 • ∇ h q.2.1)) with hΨ
  have hx : ContDiff ℝ 1 fun q : ℝ × (F × F) => q.2.1 := contDiff_fst.comp contDiff_snd
  have hp : ContDiff ℝ 1 fun q : ℝ × (F × F) => q.2.2 := contDiff_snd.comp contDiff_snd
  have hNc : ContDiff ℝ 1 N :=
    ((hn.of_le (by norm_num)).comp hx).add (contDiff_fst.mul ((hh.of_le (by norm_num)).comp hx))
  have hNi : ContDiffOn ℝ 1 (fun q => (N q)⁻¹) S :=
    hNc.contDiffOn.inv fun q hq => (hposr q.1 hq.1 q.2.1).ne'
  have hG : ContDiff ℝ 1 fun q : ℝ × (F × F) => ∇ n q.2.1 + q.1 • ∇ h q.2.1 :=
    ((contDiff_grad' hn).comp hx).add (contDiff_fst.smul ((contDiff_grad' hh).comp hx))
  have hΨc : ContDiffOn ℝ 1 Ψ S := by
    refine (hc.comp contDiff_snd).contDiffOn.smul (ContDiffOn.prodMk ?_ ?_)
    · exact (hNi.pow 2).smul hp.contDiffOn
    · exact (((hp.norm_sq ℝ).contDiffOn).mul (hNi.pow 3)).smul hG.contDiffOn
  have hdn : Differentiable ℝ n := hn.differentiable (by norm_num)
  have hdh : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hΨeq : ∀ t z, Ψ (t, z) = rayVc (fun x => n x + t * h x) c z := by
    intro t z
    simp only [hΨ, hN, rayVc, rayV, grad_add hdn hdh]
  have hΨ0 : ∀ z, Ψ (0, z) = rayVc n c z := by
    intro z; rw [hΨeq]; simp
  have hKS : Icc (-(r / 2)) (r / 2) ×ˢ tsupport c ⊆ S := by
    rintro ⟨t, z⟩ ⟨ht, -⟩
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩
  obtain ⟨C, hC0, hC⟩ := lip_param hSo hΨc hcs hKS
  refine ⟨C, fun t ht z => ?_⟩
  by_cases hz : z ∈ tsupport c
  · have := hC t ht z hz
    rw [hΨeq, hΨ0] at this
    rw [dist_eq_norm]; exact this
  · have h0 : c z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp only [rayVc, h0, zero_smul, dist_self]
    exact mul_nonneg hC0 (abs_nonneg _)

end InverseProblemsLean.Travel
