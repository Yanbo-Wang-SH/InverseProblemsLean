import InverseProblemsLean.Travel.RayCk
import InverseProblemsLean.ODE.IFT
import InverseProblemsLean.LinAlg.MixedT
import InverseProblemsLean.LinAlg.Taylor2

/-!
# The two-point travel time is jointly `C³` in (medium parameter, source, receiver)

`Γ(τ, y, x) = ‖G(τ, y, x)‖ / n_τ(y)` with `G` a continuous local inverse of
`(τ, y, v) ↦ (τ, y, x(1; τ, y, v))`; for `n, h ∈ C⁵` the ray flow is jointly `C³`, the inverse
function theorem makes `G` jointly `C³`, hence `Γ` is `C³`.
-/

open Set Filter Topology InnerProductSpace Real
open scoped NNReal Gradient

namespace InverseProblemsLean.Travel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem two_point_C3 {n h : F → ℝ} (hn : ContDiff ℝ 5 n) (hh : ContDiff ℝ 5 h) {r : ℝ}
    (hr : 0 < r) (hposr : ∀ t ∈ Ioo (-r) r, ∀ x, 0 < n x + t * h x)
    {c : F × F → ℝ} (hc : ContDiff ℝ 4 c) (hcs : HasCompactSupport c)
    {φ : ℝ → ℝ → F × F → F × F} (hφ0 : ∀ τ a, φ τ 0 a = a)
    (hφc : ∀ τ a, Continuous fun s => φ τ s a)
    (hφd : ∀ τ ∈ Ioo (-r) r, ∀ a, ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt (fun s => φ τ s a)
      (rayVc (fun x => n x + τ * h x) c (φ τ s a)) (Ici s) s)
    {G : ℝ → F → F → F} {O : Set (ℝ × (F × F))} (hO : IsOpen O) {y₀ x₀ : F}
    (hq : ((0:ℝ), (y₀, x₀)) ∈ O)
    (hEG : ∀ p ∈ O, (φ p.1 1 (p.2.1, G p.1 p.2.1 p.2.2)).1 = p.2.2)
    (hGc : ContinuousAt (fun p : ℝ × (F × F) => G p.1 p.2.1 p.2.2) ((0:ℝ), (y₀, x₀)))
    (hv0 : G 0 y₀ x₀ ≠ 0)
    (hinj : Function.Injective
      (fderiv ℝ (fun w => (φ 0 1 (y₀, w)).1) (G 0 y₀ x₀))) :
    ContDiffAt ℝ 3 (fun p : ℝ × (F × F) => ‖G p.1 p.2.1 p.2.2‖ / (n p.2.1 + p.1 * h p.2.1))
      ((0:ℝ), (y₀, x₀)) := by
  set v₀ := G 0 y₀ x₀ with hv₀
  set p₀ : ℝ × (F × F) := (0, (y₀, v₀))
  -- joint `C³` of the flow
  have hflow := ray_flow_contDiff 3 (n := n) (h := h) (hn.of_le (by norm_num)) (hh.of_le (by norm_num))
    hr hposr (hc.of_le (by norm_num)) hcs zero_le_one hφ0 hφc hφd 1 ⟨zero_le_one, le_rfl⟩
  have hS : Ioo (-(r / 3)) (r / 3) ×ˢ (univ : Set (F × F)) ∈ 𝓝 p₀ :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  have hΦ : ContDiffAt ℝ 3 (fun q : ℝ × (F × F) => φ q.1 1 q.2) p₀ := hflow.contDiffAt hS
  set Et : ℝ × (F × F) → ℝ × (F × F) := fun q => (q.1, (q.2.1, (φ q.1 1 q.2).1)) with hEt
  have hE3 : ContDiffAt ℝ 3 Et p₀ :=
    contDiffAt_fst.prodMk ((contDiffAt_fst.comp _ contDiffAt_snd).prodMk
      (contDiffAt_fst.comp _ hΦ))
  -- its derivative is invertible
  set L3 := fderiv ℝ (fun q : ℝ × (F × F) => (φ q.1 1 q.2).1) p₀
  have hL3 : HasFDerivAt (fun q : ℝ × (F × F) => (φ q.1 1 q.2).1) L3 p₀ :=
    ((contDiffAt_fst.comp _ hΦ).differentiableAt (by norm_num)).hasFDerivAt
  set D : (ℝ × (F × F)) →L[ℝ] (ℝ × (F × F)) := (ContinuousLinearMap.fst ℝ ℝ (F × F)).prod
    (((ContinuousLinearMap.fst ℝ F F).comp (ContinuousLinearMap.snd ℝ ℝ (F × F))).prod L3)
  have hED : HasFDerivAt Et D p₀ :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp p₀ hasFDerivAt_snd).prodMk hL3)
  have hLd : ∀ η, L3 (0, (0, η)) = fderiv ℝ (fun w => (φ 0 1 (y₀, w)).1) v₀ η := by
    intro η
    have hι := (hasFDerivAt_const (0:ℝ) v₀).prodMk (hasFDerivAt_prodMk_right (𝕜 := ℝ) y₀ v₀)
    have := (HasFDerivAt.comp (x := v₀) (hg := hL3) (hf := hι)).fderiv
    rw [show (fun w => (φ 0 1 (y₀, w)).1) = (fun q : ℝ × (F × F) => (φ q.1 1 q.2).1) ∘
      (fun w : F => (((0:ℝ), (y₀, w)) : ℝ × (F × F))) from rfl, this]
    rfl
  have hDinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).mpr ?_
    rintro ⟨σ, ξ, η⟩ hz
    simp only [D, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at hz
    obtain ⟨rfl, rfl, h3⟩ := hz
    have : η = 0 := hinj (by rw [map_zero, ← hLd, h3])
    simp [this]
  set De : (ℝ × (F × F)) ≃L[ℝ] (ℝ × (F × F)) :=
    (LinearEquiv.ofInjectiveEndo (D : _ →ₗ[ℝ] _) hDinj).toContinuousLinearEquiv
  have hDeD : (De : (ℝ × (F × F)) →L[ℝ] (ℝ × (F × F))) = D := by ext <;> rfl
  have hEp : Et p₀ = ((0:ℝ), (y₀, x₀)) := by
    simp only [hEt, p₀]; rw [hEG _ hq]
  -- the joint inverse is `C³`
  set Gt : ℝ × (F × F) → ℝ × (F × F) := fun p => (p.1, (p.2.1, G p.1 p.2.1 p.2.2)) with hGt
  have hGt3 : ContDiffAt ℝ 3 Gt (Et p₀) := by
    refine ODE.contDiffAt_local_inverse hE3 (by rw [hDeD]; exact hED) (by norm_num) ?_ ?_ ?_
    · rw [hEp]
      exact continuousAt_fst.prodMk ((continuousAt_fst.comp continuousAt_snd).prodMk hGc)
    · rw [hEp]
    · rw [hEp]
      filter_upwards [hO.mem_nhds hq] with p hp
      simp only [hGt, hEt]
      rw [hEG p hp]
  rw [hEp] at hGt3
  have hG3 : ContDiffAt ℝ 3 (fun p : ℝ × (F × F) => G p.1 p.2.1 p.2.2) ((0:ℝ), (y₀, x₀)) :=
    (contDiffAt_snd.comp _ (contDiffAt_snd.comp _ hGt3))
  -- the travel time
  have hnorm : ContDiffAt ℝ 3 (fun p : ℝ × (F × F) => ‖G p.1 p.2.1 p.2.2‖) ((0:ℝ), (y₀, x₀)) :=
    (contDiffAt_norm ℝ hv0).comp ((0:ℝ), (y₀, x₀)) hG3
  have hN : ContDiffAt ℝ 3 (fun p : ℝ × (F × F) => n p.2.1 + p.1 * h p.2.1) ((0:ℝ), (y₀, x₀)) :=
    ((hn.of_le (by norm_num)).contDiffAt.comp _ (contDiffAt_fst.comp _ contDiffAt_snd)).add
      (contDiffAt_fst.mul ((hh.of_le (by norm_num)).contDiffAt.comp _
        (contDiffAt_fst.comp _ contDiffAt_snd)))
  exact hnorm.div hN (by have := hposr 0 ⟨by linarith, hr⟩ y₀; simpa using this.ne')

/-- **Derivative of the log-amplitude along rays (`S`-form).**  Under the hypotheses of `two_point_C3`, with
`∂_τ Γ(0, q) = u(q)` near `(y₀, x₀)` (`u = X_n h`, by `travel_time_deriv`) and the amplitude
`A₀(τ) = κ |det S(τ)|^{1/2} / Γ(τ, y₀, x₀)` (`S` the mixed Hessian of `Γ²/2` along
`(a_i)`, `(c_j)`), the log-amplitude is differentiable at `τ = 0` with
`(log A₀)'(0) = ½ tr(S(0)⁻¹ ∂∂(Γ₀ u)) - u/Γ₀`. -/
theorem log_amplitude_deriv_rays {n h : F → ℝ} (hn : ContDiff ℝ 5 n) (hh : ContDiff ℝ 5 h) {r : ℝ}
    (hr : 0 < r) (hposr : ∀ t ∈ Ioo (-r) r, ∀ x, 0 < n x + t * h x)
    {c : F × F → ℝ} (hc : ContDiff ℝ 4 c) (hcs : HasCompactSupport c)
    {φ : ℝ → ℝ → F × F → F × F} (hφ0 : ∀ τ a, φ τ 0 a = a)
    (hφc : ∀ τ a, Continuous fun s => φ τ s a)
    (hφd : ∀ τ ∈ Ioo (-r) r, ∀ a, ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt (fun s => φ τ s a)
      (rayVc (fun x => n x + τ * h x) c (φ τ s a)) (Ici s) s)
    {G : ℝ → F → F → F} {O : Set (ℝ × (F × F))} (hO : IsOpen O) {y₀ x₀ : F}
    (hq : ((0:ℝ), (y₀, x₀)) ∈ O)
    (hEG : ∀ p ∈ O, (φ p.1 1 (p.2.1, G p.1 p.2.1 p.2.2)).1 = p.2.2)
    (hGc : ContinuousAt (fun p : ℝ × (F × F) => G p.1 p.2.1 p.2.2) ((0:ℝ), (y₀, x₀)))
    (hv0 : G 0 y₀ x₀ ≠ 0)
    (hinj : Function.Injective (fderiv ℝ (fun w => (φ 0 1 (y₀, w)).1) (G 0 y₀ x₀)))
    {u : F × F → ℝ}
    (hu : ∀ᶠ q in 𝓝 (y₀, x₀), HasDerivAt
      (fun t => ‖G t q.1 q.2‖ / (n q.1 + t * h q.1)) (u q) 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a c' : ι → F × F)
    (h0 : (Matrix.of fun i j => fderiv ℝ (fderiv ℝ fun p : ℝ × (F × F) =>
      (‖G p.1 p.2.1 p.2.2‖ / (n p.2.1 + p.1 * h p.2.1)) ^ 2 / 2) ((0:ℝ), (y₀, x₀))
        (0, a i) (0, c' j)).det ≠ 0)
    {A₀ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hA : ∀ᶠ t in 𝓝 (0:ℝ), A₀ t = κ * √|(Matrix.of fun i j => fderiv ℝ (fderiv ℝ
      fun p : ℝ × (F × F) => (‖G p.1 p.2.1 p.2.2‖ / (n p.2.1 + p.1 * h p.2.1)) ^ 2 / 2)
        (t, (y₀, x₀)) (0, a i) (0, c' j)).det| /
          (‖G t y₀ x₀‖ / (n y₀ + t * h y₀))) :
    HasDerivAt (fun t => Real.log (A₀ t))
      ((1 / 2) * Matrix.trace ((Matrix.of fun i j => fderiv ℝ (fderiv ℝ
        fun p : ℝ × (F × F) => (‖G p.1 p.2.1 p.2.2‖ / (n p.2.1 + p.1 * h p.2.1)) ^ 2 / 2)
          ((0:ℝ), (y₀, x₀)) (0, a i) (0, c' j))⁻¹ *
          Matrix.of fun i j => fderiv ℝ (fderiv ℝ fun q : F × F =>
            (‖G 0 q.1 q.2‖ / (n q.1 + 0 * h q.1)) * u q) (y₀, x₀) (a i) (c' j))
        - u (y₀, x₀) / (‖G 0 y₀ x₀‖ / (n y₀ + 0 * h y₀))) 0 := by
  have hΓ := two_point_C3 hn hh hr hposr hc hcs hφ0 hφc hφd hO hq hEG hGc hv0 hinj
  have hp0 : 0 < ‖G 0 y₀ x₀‖ / (n y₀ + 0 * h y₀) := by
    have := hposr 0 ⟨by linarith, hr⟩ y₀
    exact div_pos (norm_pos_iff.mpr hv0) this
  exact LinAlg.hasDerivAt_log_amp (Γ := fun p : ℝ × (F × F) =>
    ‖G p.1 p.2.1 p.2.2‖ / (n p.2.1 + p.1 * h p.2.1)) hΓ hp0 hu a c' h0 hκ hA

/-- **Second-order remainder of the travel time, `C¹(D)` form.**  On a compact set `D` of (source, receiver) pairs where the
hypotheses of `two_point_C3` hold and `∂_τ Γ(0, ·) = u` (`u = X_n h`, by `travel_time_deriv`):
`|Γ(τ,q) - Γ(0,q) - τ u(q)| ≤ C τ²` and `|∂_w Γ(τ,q) - ∂_w Γ(0,q) - τ ∂_w u(q)| ≤ C ‖w‖ τ²`
uniformly for `q ∈ D`. -/
theorem travel_time_second_C1 {n h : F → ℝ} (hn : ContDiff ℝ 5 n) (hh : ContDiff ℝ 5 h)
    {r : ℝ} (hr : 0 < r) (hposr : ∀ t ∈ Ioo (-r) r, ∀ x, 0 < n x + t * h x)
    {c : F × F → ℝ} (hc : ContDiff ℝ 4 c) (hcs : HasCompactSupport c)
    {φ : ℝ → ℝ → F × F → F × F} (hφ0 : ∀ τ a, φ τ 0 a = a)
    (hφc : ∀ τ a, Continuous fun s => φ τ s a)
    (hφd : ∀ τ ∈ Ioo (-r) r, ∀ a, ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt (fun s => φ τ s a)
      (rayVc (fun x => n x + τ * h x) c (φ τ s a)) (Ici s) s)
    {G : ℝ → F → F → F} {O : Set (ℝ × (F × F))} (hO : IsOpen O)
    (hEG : ∀ p ∈ O, (φ p.1 1 (p.2.1, G p.1 p.2.1 p.2.2)).1 = p.2.2)
    {D : Set (F × F)} (hD : IsCompact D) (hDO : ∀ q ∈ D, ((0:ℝ), q) ∈ O)
    (hGc : ∀ q ∈ D, ContinuousAt (fun p : ℝ × (F × F) => G p.1 p.2.1 p.2.2) ((0:ℝ), q))
    (hv0 : ∀ q ∈ D, G 0 q.1 q.2 ≠ 0)
    (hinj : ∀ q ∈ D, Function.Injective
      (fderiv ℝ (fun w => (φ 0 1 (q.1, w)).1) (G 0 q.1 q.2)))
    {u : F × F → ℝ}
    (hu : ∀ q ∈ D, ∀ᶠ q' in 𝓝 q, HasDerivAt
      (fun t => ‖G t q'.1 q'.2‖ / (n q'.1 + t * h q'.1)) (u q') 0) :
    ∃ δ > 0, ∃ C, ∀ t ∈ Icc (-δ) δ, ∀ q ∈ D,
      |‖G t q.1 q.2‖ / (n q.1 + t * h q.1) - ‖G 0 q.1 q.2‖ / (n q.1 + 0 * h q.1) - t * u q|
        ≤ C * t ^ 2 ∧
      ∀ w : F × F, |fderiv ℝ (fun p : ℝ × (F × F) =>
          ‖G p.1 p.2.1 p.2.2‖ / (n p.2.1 + p.1 * h p.2.1)) (t, q) (0, w) -
        fderiv ℝ (fun p : ℝ × (F × F) =>
          ‖G p.1 p.2.1 p.2.2‖ / (n p.2.1 + p.1 * h p.2.1)) (0, q) (0, w) -
        t * fderiv ℝ u q w| ≤ C * ‖w‖ * t ^ 2 := by
  have hC3 : ∀ q ∈ D, ContDiffAt ℝ 3 (fun p : ℝ × (F × F) =>
      ‖G p.1 p.2.1 p.2.2‖ / (n p.2.1 + p.1 * h p.2.1)) ((0:ℝ), q) := fun q hq =>
    two_point_C3 (y₀ := q.1) (x₀ := q.2) hn hh hr hposr hc hcs hφ0 hφc hφd hO (hDO q hq) hEG
      (hGc q hq) (hv0 q hq) (hinj q hq)
  exact LinAlg.taylor2_uniform_u hD hC3 hu

/-- **Lipschitz dependence of the travel time on the medium (fixed direction)**: `Γ` and its first derivatives in the
end points depend Lipschitz-continuously on the medium parameter, uniformly on `D`. -/
theorem travel_time_lip_C1 {n h : F → ℝ} (hn : ContDiff ℝ 5 n) (hh : ContDiff ℝ 5 h)
    {r : ℝ} (hr : 0 < r) (hposr : ∀ t ∈ Ioo (-r) r, ∀ x, 0 < n x + t * h x)
    {c : F × F → ℝ} (hc : ContDiff ℝ 4 c) (hcs : HasCompactSupport c)
    {φ : ℝ → ℝ → F × F → F × F} (hφ0 : ∀ τ a, φ τ 0 a = a)
    (hφc : ∀ τ a, Continuous fun s => φ τ s a)
    (hφd : ∀ τ ∈ Ioo (-r) r, ∀ a, ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt (fun s => φ τ s a)
      (rayVc (fun x => n x + τ * h x) c (φ τ s a)) (Ici s) s)
    {G : ℝ → F → F → F} {O : Set (ℝ × (F × F))} (hO : IsOpen O)
    (hEG : ∀ p ∈ O, (φ p.1 1 (p.2.1, G p.1 p.2.1 p.2.2)).1 = p.2.2)
    {D : Set (F × F)} (hD : IsCompact D) (hDO : ∀ q ∈ D, ((0:ℝ), q) ∈ O)
    (hGc : ∀ q ∈ D, ContinuousAt (fun p : ℝ × (F × F) => G p.1 p.2.1 p.2.2) ((0:ℝ), q))
    (hv0 : ∀ q ∈ D, G 0 q.1 q.2 ≠ 0)
    (hinj : ∀ q ∈ D, Function.Injective
      (fderiv ℝ (fun w => (φ 0 1 (q.1, w)).1) (G 0 q.1 q.2))) :
    ∃ δ > 0, ∃ C, ∀ t ∈ Icc (-δ) δ, ∀ q ∈ D,
      |‖G t q.1 q.2‖ / (n q.1 + t * h q.1) - ‖G 0 q.1 q.2‖ / (n q.1 + 0 * h q.1)| ≤ C * |t| ∧
      ∀ w : F × F, |fderiv ℝ (fun p : ℝ × (F × F) =>
          ‖G p.1 p.2.1 p.2.2‖ / (n p.2.1 + p.1 * h p.2.1)) (t, q) (0, w) -
        fderiv ℝ (fun p : ℝ × (F × F) =>
          ‖G p.1 p.2.1 p.2.2‖ / (n p.2.1 + p.1 * h p.2.1)) (0, q) (0, w)| ≤ C * ‖w‖ * |t| := by
  have hC3 : ∀ q ∈ D, ContDiffAt ℝ 3 (fun p : ℝ × (F × F) =>
      ‖G p.1 p.2.1 p.2.2‖ / (n p.2.1 + p.1 * h p.2.1)) ((0:ℝ), q) := fun q hq =>
    two_point_C3 (y₀ := q.1) (x₀ := q.2) hn hh hr hposr hc hcs hφ0 hφc hφd hO (hDO q hq) hEG
      (hGc q hq) (hv0 q hq) (hinj q hq)
  exact LinAlg.lip_t_uniform hD hC3

end InverseProblemsLean.Travel
