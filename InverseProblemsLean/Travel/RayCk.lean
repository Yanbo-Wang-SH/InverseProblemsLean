import InverseProblemsLean.Travel.RayLip
import InverseProblemsLean.ODE.ParamCk

/-!
# Joint smoothness of the ray flow in the medium parameter and the initial point

For `n_τ = n + τ h` positive for `|τ| < r`, the cut-off ray field is jointly `C^m` in
`(τ, z)` there; hence the ray flow `(τ, a) ↦ φ^τ_s a` is `C^k` for `|τ| < r/3` when
`n, h ∈ C^{k+2}`, `c ∈ C^{k+1}` with compact support.
-/

open Set Filter Topology InnerProductSpace Real
open scoped NNReal Gradient

namespace InverseProblemsLean.Travel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

lemma contDiff_grad_of {h : F → ℝ} {m : WithTop ℕ∞} (hh : ContDiff ℝ (m + 1) h) :
    ContDiff ℝ m (∇ h) := by
  have h1 : ContDiff ℝ m (fderiv ℝ h) := hh.fderiv_right le_rfl
  have : ∇ h = (toDual ℝ F).symm ∘ fderiv ℝ h := by funext x; rfl
  rw [this]
  exact (toDual ℝ F).symm.toContinuousLinearEquiv.contDiff.comp h1

theorem contDiffOn_rayVc_param {n h : F → ℝ} {m : WithTop ℕ∞} (hn : ContDiff ℝ (m + 1) n)
    (hh : ContDiff ℝ (m + 1) h) {r : ℝ} (hposr : ∀ t ∈ Ioo (-r) r, ∀ x, 0 < n x + t * h x)
    {c : F × F → ℝ} (hc : ContDiff ℝ m c) :
    ContDiffOn ℝ m (fun q : ℝ × (F × F) => rayVc (fun x => n x + q.1 * h x) c q.2)
      (Ioo (-r) r ×ˢ univ) := by
  set S : Set (ℝ × (F × F)) := Ioo (-r) r ×ˢ univ
  set N : ℝ × (F × F) → ℝ := fun q => n q.2.1 + q.1 * h q.2.1 with hN
  have hx : ContDiff ℝ m fun q : ℝ × (F × F) => q.2.1 := contDiff_fst.comp contDiff_snd
  have hp : ContDiff ℝ m fun q : ℝ × (F × F) => q.2.2 := contDiff_snd.comp contDiff_snd
  have hNc : ContDiff ℝ m N :=
    ((hn.of_le le_self_add).comp hx).add (contDiff_fst.mul ((hh.of_le le_self_add).comp hx))
  have hNi : ContDiffOn ℝ m (fun q => (N q)⁻¹) S :=
    hNc.contDiffOn.inv fun q hq => (hposr q.1 hq.1 q.2.1).ne'
  have hG : ContDiff ℝ m fun q : ℝ × (F × F) => ∇ n q.2.1 + q.1 • ∇ h q.2.1 :=
    ((contDiff_grad_of hn).comp hx).add (contDiff_fst.smul ((contDiff_grad_of hh).comp hx))
  have hdn : Differentiable ℝ n := hn.differentiable (by simp)
  have hdh : Differentiable ℝ h := hh.differentiable (by simp)
  have heq : (fun q : ℝ × (F × F) => rayVc (fun x => n x + q.1 * h x) c q.2) =
      fun q => c q.2 • ((N q)⁻¹ ^ 2 • q.2.2,
        (‖q.2.2‖ ^ 2 * (N q)⁻¹ ^ 3) • (∇ n q.2.1 + q.1 • ∇ h q.2.1)) := by
    funext q
    simp only [hN, rayVc, rayV, grad_add hdn hdh]
  rw [heq]
  refine (hc.comp contDiff_snd).contDiffOn.smul (ContDiffOn.prodMk ?_ ?_)
  · exact (hNi.pow 2).smul hp.contDiffOn
  · exact (((hp.norm_sq ℝ).contDiffOn).mul (hNi.pow 3)).smul hG.contDiffOn

/-- `ODE.flow_param_contDiff` with the flows required only for parameters in the strip -/
theorem flow_param_contDiff_loc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) {V : ℝ → E → E} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) (fun q : ℝ × E => V q.1 q.2)
      (Ioo (-r) r ×ˢ univ))
    {Kz : Set E} (hKz : IsCompact Kz) (hsupp : ∀ τ, ∀ z ∉ Kz, V τ z = 0)
    {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → ℝ → E → E} (hφ0 : ∀ τ a, φ τ 0 a = a)
    (hφc : ∀ τ a, Continuous fun s => φ τ s a)
    (hφd : ∀ τ ∈ Ioo (-r) r, ∀ a, ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun s => φ τ s a) (V τ (φ τ s a)) (Ici s) s) :
    ∀ s ∈ Icc 0 T, ContDiffOn ℝ k (fun q : ℝ × E => φ q.1 s q.2)
      (Ioo (-(r / 3)) (r / 3) ×ˢ univ) := by
  classical
  set V' : ℝ → E → E := fun τ z => if τ ∈ Ioo (-r) r then V τ z else 0 with hV'd
  set φ' : ℝ → ℝ → E → E := fun τ => if τ ∈ Ioo (-r) r then φ τ else fun _ a => a with hφ'd
  have hV' : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) (fun q : ℝ × E => V' q.1 q.2)
      (Ioo (-r) r ×ˢ univ) := hV.congr fun q hq => by simp only [hV'd, if_pos hq.1]
  have key := ODE.flow_param_contDiff k hr hV' hKz
    (fun τ z hz => by
      by_cases hτ : τ ∈ Ioo (-r) r
      · simp only [hV'd, if_pos hτ]; exact hsupp τ z hz
      · simp only [hV'd, if_neg hτ]) hT (φ := φ')
    (fun τ a => by
      by_cases hτ : τ ∈ Ioo (-r) r
      · simp only [hφ'd, if_pos hτ]; exact hφ0 τ a
      · simp only [hφ'd, if_neg hτ])
    (fun τ a => by
      by_cases hτ : τ ∈ Ioo (-r) r
      · simp only [hφ'd, if_pos hτ]; exact hφc τ a
      · simp only [hφ'd, if_neg hτ]; exact continuous_const)
    (fun τ a s hs => by
      by_cases hτ : τ ∈ Ioo (-r) r
      · simp only [hφ'd, hV'd, if_pos hτ]; exact hφd τ hτ a s hs
      · simp only [hφ'd, hV'd, if_neg hτ]; exact hasDerivWithinAt_const _ _ _)
  intro s hs
  refine (key s hs).congr fun q hq => ?_
  have : q.1 ∈ Ioo (-r) r := ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  simp only [hφ'd, if_pos this]

/-- **the ray flow is jointly `C^k` in the medium parameter and the initial point** -/
theorem ray_flow_contDiff (k : ℕ) {n h : F → ℝ} (hn : ContDiff ℝ ((k : WithTop ℕ∞) + 2) n)
    (hh : ContDiff ℝ ((k : WithTop ℕ∞) + 2) h) {r : ℝ} (hr : 0 < r)
    (hposr : ∀ t ∈ Ioo (-r) r, ∀ x, 0 < n x + t * h x)
    {c : F × F → ℝ} (hc : ContDiff ℝ ((k : WithTop ℕ∞) + 1) c) (hcs : HasCompactSupport c)
    {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → ℝ → F × F → F × F} (hφ0 : ∀ τ a, φ τ 0 a = a)
    (hφc : ∀ τ a, Continuous fun s => φ τ s a)
    (hφd : ∀ τ ∈ Ioo (-r) r, ∀ a, ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun s => φ τ s a)
      (rayVc (fun x => n x + τ * h x) c (φ τ s a)) (Ici s) s) :
    ∀ s ∈ Icc 0 T, ContDiffOn ℝ k (fun q : ℝ × (F × F) => φ q.1 s q.2)
      (Ioo (-(r / 3)) (r / 3) ×ˢ univ) := by
  have h2 : ((k : WithTop ℕ∞) + 2) = (k : WithTop ℕ∞) + 1 + 1 := by
    rw [add_assoc]; norm_num
  rw [h2] at hn hh
  refine flow_param_contDiff_loc k hr (contDiffOn_rayVc_param hn hh hposr hc) hcs
    (fun τ z hz => ?_) hT hφ0 hφc hφd
  have : c z = 0 := image_eq_zero_of_notMem_tsupport hz
  simp [rayVc, this]

end InverseProblemsLean.Travel
