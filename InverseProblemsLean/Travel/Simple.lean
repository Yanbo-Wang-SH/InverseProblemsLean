import InverseProblemsLean.Travel.SimpleAux
import InverseProblemsLean.Travel.TravelDeriv
import InverseProblemsLean.Travel.TravelSecond
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Simplicity of the unperturbed medium suffices for `Γ'(0) = X h`

`travel_time_deriv` assumes, for every medium `n_t = n + t h` with `t` near `0`, a continuous
inverse of the exponential map on a neighbourhood of the ray, a shooting solution `v_t`, and
uniqueness of the shooting problem.  Here all of this is derived from the corresponding
properties of `n` alone (the medium is simple along the ray: the exponential map at `x₀` has a
continuous inverse on a neighbourhood of the ray with injective differential, i.e. no conjugate
points): `travel_time_deriv_simple`.  The proof applies the inverse function theorem to
`Ψ(t, w) = (t, x(1; t, x₀, w))` near the compact set `{0} × G₀(ray)`, makes `Ψ` injective on a
neighbourhood (Mathlib's `Set.InjOn.exists_isOpen_superset`), and controls the perturbed rays
by the joint continuity of the flow.
-/

open Set Filter Topology InnerProductSpace Real Metric
open scoped NNReal Gradient

namespace InverseProblemsLean.Travel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- a `C¹` map with invertible derivative has a continuous local inverse with values in a given
neighbourhood -/
lemma local_inverse_in {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Ψ : X → X} {q : X} (hC : ContDiffAt ℝ 1 Ψ q) {L : X ≃L[ℝ] X}
    (hD : HasFDerivAt Ψ (L : X →L[ℝ] X) q) {V : Set X} (hV : IsOpen V) (hq : q ∈ V) :
    ∃ T, IsOpen T ∧ Ψ q ∈ T ∧ ∃ g : X → X, ContinuousOn g T ∧ ∀ p ∈ T, g p ∈ V ∧ Ψ (g p) = p := by
  set PH := hC.toOpenPartialHomeomorph Ψ hD (by norm_num)
  have hcoe : (PH : X → X) = Ψ := hC.toOpenPartialHomeomorph_coe hD (by norm_num)
  set e := PH.restrOpen V hV
  have hcoe' : (e : X → X) = Ψ := by rw [OpenPartialHomeomorph.coe_restrOpen, hcoe]
  have hqs : q ∈ e.source := ⟨hC.mem_toOpenPartialHomeomorph_source hD (by norm_num), hq⟩
  refine ⟨e.target, e.open_target, ?_, e.symm, e.continuousOn_symm, fun p hp => ⟨?_, ?_⟩⟩
  · rw [← hcoe']; exact e.map_source hqs
  · exact (e.map_target hp).2
  · rw [← hcoe']; exact e.right_inv hp

/-- `L ∈ range (≃L → →L)` for an injective endomorphism of a finite-dimensional space -/
lemma mem_range_equiv_of_injective {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {L : X →L[ℝ] X} (hL : Function.Injective L) :
    ∃ e : X ≃L[ℝ] X, (e : X →L[ℝ] X) = L :=
  ⟨(LinearEquiv.ofInjectiveEndo (L : X →ₗ[ℝ] X) hL).toContinuousLinearEquiv, by ext; rfl⟩

/-- the derivative of `(t, w) ↦ (t, f(t, w))` is injective iff its `w`-part is -/
lemma inj_block {L : (ℝ × F) →L[ℝ] (ℝ × F)} (h1 : ∀ v, (L v).1 = v.1) :
    Function.Injective L ↔ Function.Injective fun b : F => (L (0, b)).2 := by
  constructor
  · intro hL b b' hbb
    have : L (0, b) = L (0, b') := Prod.ext (by rw [h1, h1]) hbb
    exact congrArg Prod.snd (hL this)
  · intro hb
    refine (injective_iff_map_eq_zero L).2 fun ⟨a, b⟩ hab => ?_
    have ha : a = 0 := by have := h1 (a, b); rw [hab] at this; simpa using this.symm
    subst ha
    have : b = 0 := hb (by
      show (L (0, b)).2 = (L (0, 0)).2
      rw [hab, Prod.mk_zero_zero, map_zero])
    simp [this]

/-- **the geometric set-up for the media `n + t h` from simplicity of `n` alone.**  If the
exponential map of `n` at `x₀` has a continuous inverse `G₀` on an open set `U₀` containing the
ray to `x₁` (with `G₀(x₀) = 0`), injective differential and the rays in the region where the
cut-off is `1`, then for `t` near `0` the media `n + t h` have inverses `G t` on a common
neighbourhood `U` of the ray, shooting solutions `v t → G₀(x₁)`, local uniqueness of the shooting
problem, and `G 0` is Lipschitz near `x₁`: exactly the hypotheses of `travel_time_deriv` and
`travel_time_second`. -/
theorem simple_setup {n h : F → ℝ} (hn : ContDiff ℝ 3 n) (hh : ContDiff ℝ 3 h)
    {r : ℝ} (hr : 0 < r) (hposr : ∀ t ∈ Ioo (-r) r, ∀ x, 0 < n x + t * h x)
    {c : F × F → ℝ} (hc : ContDiff ℝ 2 c) (hcs : HasCompactSupport c)
    {φ : ℝ → ℝ → F × F → F × F} (hφ0 : ∀ t a, φ t 0 a = a)
    (hφc : ∀ t a, Continuous fun s => φ t s a)
    (hφd : ∀ t ∈ Ioo (-r) r, ∀ a, ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt (fun s => φ t s a)
      (rayVc (fun x => n x + t * h x) c (φ t s a)) (Ici s) s)
    (x₀ x₁ : F) {U₀ W₀ : Set F} {G₀ : F → F} (hU₀ : IsOpen U₀) (hx₁ : x₁ ∈ U₀)
    (hW₀ : ∀ v ∈ W₀, v ≠ 0)
    (hc₀ : ∀ v ∈ insert 0 W₀, ∀ s ∈ Icc (0:ℝ) 1, c =ᶠ[𝓝 (φ 0 s (x₀, v))] fun _ => 1)
    (hinj₀ : ∀ v ∈ insert 0 W₀, Function.Injective (fderiv ℝ (fun w => (φ 0 1 (x₀, w)).1) v))
    (hGW : ∀ x ∈ U₀, G₀ x ∈ W₀) (hEG : ∀ x ∈ U₀, (φ 0 1 (x₀, G₀ x)).1 = x)
    (hGc : ContinuousOn G₀ (insert x₀ U₀)) (hG0 : G₀ x₀ = 0)
    (hray : ∀ s ∈ Ioo (0:ℝ) 1, (φ 0 s (x₀, G₀ x₁)).1 ∈ U₀) :
    ∃ (U : Set F) (W : ℝ → Set F) (G : ℝ → F → F) (v : ℝ → F) (Kc : Set F),
      IsOpen U ∧ x₁ ∈ U ∧
      (∀ᶠ t in 𝓝 (0:ℝ), (∀ w ∈ W t, w ≠ 0) ∧
        (∀ w ∈ W t, ∀ s ∈ Icc (0:ℝ) 1, c =ᶠ[𝓝 (φ t s (x₀, w))] fun _ => 1) ∧
        (∀ w ∈ W t, Function.Injective (fderiv ℝ (fun w => (φ t 1 (x₀, w)).1) w)) ∧
        (∀ x ∈ U, G t x ∈ W t) ∧ (∀ x ∈ U, (φ t 1 (x₀, G t x)).1 = x) ∧
        ContinuousOn (G t) (insert x₀ U) ∧ G t x₀ = 0) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), v t ∈ W t ∧ (φ t 1 (x₀, v t)).1 = x₁ ∧ G t x₁ = v t ∧
        ∀ s ∈ Ioo (0:ℝ) 1, (φ t s (x₀, v t)).1 ∈ U) ∧
      IsCompact Kc ∧ (∀ᶠ t in 𝓝 (0:ℝ), v t ∈ Kc) ∧
      (∀ w ∈ Kc, (φ 0 1 (x₀, w)).1 = x₁ → w = v 0) ∧
      v 0 = G₀ x₁ ∧ Tendsto v (𝓝 0) (𝓝 (G₀ x₁)) ∧
      ∃ ρ LG : ℝ, 0 < ρ ∧ 0 ≤ LG ∧
        (∀ x ∈ Metric.ball x₁ ρ, ∀ x' ∈ Metric.ball x₁ ρ,
          dist (G 0 x) (G 0 x') ≤ LG * dist x x') ∧
        (∀ w ∈ Kc, (φ 0 1 (x₀, w)).1 ∈ Metric.ball x₁ ρ → G 0 (φ 0 1 (x₀, w)).1 = w) := by
  -- basic objects
  set E : ℝ → F → F := fun t w => (φ t 1 (x₀, w)).1 with hEdef
  set Ψ : ℝ × F → ℝ × F := fun q => (q.1, E q.1 q.2) with hΨdef
  set D0 : Set (ℝ × F) := Ioo (-(r / 3)) (r / 3) ×ˢ univ with hD0
  have hD0o : IsOpen D0 := isOpen_Ioo.prod isOpen_univ
  set v₀ := G₀ x₁ with hv₀
  have hv₀W : v₀ ∈ W₀ := hGW x₁ hx₁
  have hstat : ∀ t ∈ Ioo (-r) r, E t 0 = x₀ := fun t ht => by
    simp only [hEdef]
    rw [flow_zero_momentum hn hh hposr hc hcs hφ0 hφc hφd ht x₀ 1 ⟨zero_le_one, le_rfl⟩]
  have hx₀U : x₀ ∉ U₀ := fun h => hW₀ _ (hGW x₀ h) hG0
  have hx₁₀ : x₁ ≠ x₀ := fun h => hx₀U (h ▸ hx₁)
  set γ₀ : ℝ → F := fun s => (φ 0 s (x₀, v₀)).1 with hγ₀
  have hγ₀c : Continuous γ₀ := continuous_fst.comp (hφc 0 _)
  set R := γ₀ '' Icc 0 1 with hRdef
  have hRc : IsCompact R := isCompact_Icc.image hγ₀c
  have hγ₀0 : γ₀ 0 = x₀ := by simp [hγ₀, hφ0]
  have hγ₀1 : γ₀ 1 = x₁ := hEG x₁ hx₁
  have hRsub : R ⊆ insert x₀ U₀ := by
    rintro _ ⟨s, hs, rfl⟩
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · left; rw [← h0, hγ₀0]
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · right; rw [h1, hγ₀1]; exact hx₁
    · right; exact hray s ⟨h0, h1⟩
  have hx₀R : x₀ ∈ R := ⟨0, ⟨le_rfl, zero_le_one⟩, hγ₀0⟩
  have hx₁R : x₁ ∈ R := ⟨1, ⟨zero_le_one, le_rfl⟩, hγ₀1⟩
  have hEK : ∀ x ∈ R, E 0 (G₀ x) = x := by
    intro x hx
    rcases hRsub hx with h | h
    · subst h; rw [hG0]; exact hstat 0 ⟨by linarith, hr⟩
    · exact hEG x h
  set K₀ := G₀ '' R with hK₀
  have hK₀c : IsCompact K₀ := hRc.image_of_continuousOn (hGc.mono hRsub)
  have hK₀sub : K₀ ⊆ insert 0 W₀ := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hRsub hx with h | h
    · left; rw [h, hG0]
    · right; exact hGW x h
  set S : Set (ℝ × F) := (fun w => ((0:ℝ), w)) '' K₀ with hS
  have hSc : IsCompact S := hK₀c.image (continuous_const.prodMk continuous_id)
  -- `Ψ` is `C¹` near `t = 0`, with block-triangular derivative
  have hflow1 := ray_flow_contDiff 1 (n := n) (h := h) (hn.of_le (by norm_num))
    (hh.of_le (by norm_num)) hr hposr (hc.of_le (by norm_num)) hcs zero_le_one hφ0 hφc hφd 1
    ⟨zero_le_one, le_rfl⟩
  have hΦ1 : ContDiffOn ℝ 1 (fun q : ℝ × F => φ q.1 1 (x₀, q.2)) D0 :=
    hflow1.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
      fun q hq => ⟨hq.1, mem_univ _⟩
  have hΨC : ContDiffOn ℝ 1 Ψ D0 := contDiffOn_fst.prodMk (contDiff_fst.comp_contDiffOn hΦ1)
  have hΨA : ∀ q ∈ D0, ContDiffAt ℝ 1 Ψ q := fun q hq => hΨC.contDiffAt (hD0o.mem_nhds hq)
  have hΨd : ∀ q ∈ D0, HasFDerivAt Ψ (fderiv ℝ Ψ q) q := fun q hq =>
    ((hΨA q hq).differentiableAt (by norm_num)).hasFDerivAt
  have hfst : ∀ q ∈ D0, ∀ v, (fderiv ℝ Ψ q v).1 = v.1 := by
    intro q hq v
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := F)).comp q (hΨd q hq)
    have h2 : (Prod.fst ∘ Ψ) = Prod.fst := funext fun _ => rfl
    rw [h2] at h1
    have := congrArg (fun L : (ℝ × F) →L[ℝ] ℝ => L v)
      (h1.unique (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := F)))
    simpa using this
  have hpart : ∀ t w, (t, w) ∈ D0 → ∀ b, fderiv ℝ (E t) w b = (fderiv ℝ Ψ (t, w) (0, b)).2 := by
    intro t w hq b
    have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := F)).comp w
      ((hΨd (t, w) hq).comp w (hasFDerivAt_prodMk_right t w))
    have h2 : (Prod.snd ∘ Ψ ∘ fun w' => (t, w')) = E t := funext fun _ => rfl
    rw [h2] at h1
    rw [h1.fderiv]; simp
  have hinjΨ : ∀ t w, (t, w) ∈ D0 →
      (Function.Injective (fderiv ℝ Ψ (t, w)) ↔ Function.Injective (fderiv ℝ (E t) w)) := by
    intro t w hq
    rw [inj_block (hfst (t, w) hq)]
    have : (fun b => (fderiv ℝ Ψ (t, w) (0, b)).2) = fderiv ℝ (E t) w :=
      funext fun b => (hpart t w hq b).symm
    rw [this]
  -- the good set: invertible derivative, rays inside `{c = 1}`
  set G1 : Set (ℝ × F) := D0 ∩ (fderiv ℝ Ψ) ⁻¹' range ((↑) : ((ℝ × F) ≃L[ℝ] (ℝ × F)) →
    (ℝ × F) →L[ℝ] (ℝ × F)) with hG1
  have hG1o : IsOpen G1 := (hΨC.continuousOn_fderiv_of_isOpen hD0o (by norm_num)).isOpen_inter_preimage
    hD0o ContinuousLinearEquiv.isOpen
  set Oc : Set (F × F) := {z | c =ᶠ[𝓝 z] fun _ => 1} with hOc
  have hOco : IsOpen Oc := isOpen_setOf_eventually_nhds
  set G2 : Set (ℝ × F) := {q | q ∈ D0 ∧ ∀ s ∈ Icc (0:ℝ) 1, φ q.1 s (x₀, q.2) ∈ Oc} with hG2
  have hG2o : IsOpen G2 := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have hev : ∀ σ ∈ Icc (0:ℝ) 1, ∀ᶠ z : (ℝ × F) × ℝ in 𝓝 (q, σ),
        φ z.1.1 (projIcc 0 1 zero_le_one z.2) (x₀, z.1.2) ∈ Oc := by
      intro σ hσ
      have hca := flow_joint_continuous hn hh hr hposr hc hcs hφ0 hφc hφd x₀ hq.1.1 q.2 σ
      refine hca.preimage_mem_nhds (hOco.mem_nhds ?_)
      simp only [projIcc_of_mem _ hσ]
      exact hq.2 σ hσ
    have hall := isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun (q' : ℝ × F) (σ : ℝ) => φ q'.1 (projIcc 0 1 zero_le_one σ) (x₀, q'.2) ∈ Oc) hev
    filter_upwards [hall, hD0o.mem_nhds hq.1] with q' h1 h2
    refine ⟨h2, fun s hs => ?_⟩
    have := h1 s hs
    simpa [projIcc_of_mem _ hs] using this
  -- `S` lies in the good set; `Ψ` is injective near `S`
  have hSD : ∀ q ∈ S, q ∈ D0 := by
    rintro _ ⟨w, -, rfl⟩; exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  have hSinj : ∀ q ∈ S, Function.Injective (fderiv ℝ Ψ q) := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hinjΨ 0 w (hSD _ ⟨w, hw, rfl⟩)).2 (hinj₀ w (hK₀sub hw))
  have hSG1 : S ⊆ G1 := fun q hq => ⟨hSD q hq, mem_range_equiv_of_injective (hSinj q hq)⟩
  have hSG2 : S ⊆ G2 := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨hSD _ ⟨w, hw, rfl⟩, fun s hs => hc₀ w (hK₀sub hw) s hs⟩
  have hinjS : InjOn Ψ S := by
    rintro _ ⟨w, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨w', ⟨x', hx', rfl⟩, rfl⟩ hΨ
    have h2 : E 0 (G₀ x) = E 0 (G₀ x') := congrArg Prod.snd hΨ
    rw [hEK x hx, hEK x' hx'] at h2
    rw [h2]
  have hloc : ∀ q ∈ S, ∃ u ∈ 𝓝 q, InjOn Ψ u := by
    intro q hq
    obtain ⟨e, he⟩ := mem_range_equiv_of_injective (hSinj q hq)
    have hd : HasFDerivAt Ψ (e : (ℝ × F) →L[ℝ] (ℝ × F)) q := by rw [he]; exact hΨd q (hSD q hq)
    set PH := (hΨA q (hSD q hq)).toOpenPartialHomeomorph Ψ hd (by norm_num)
    have hcoe : (PH : ℝ × F → ℝ × F) = Ψ :=
      (hΨA q (hSD q hq)).toOpenPartialHomeomorph_coe hd (by norm_num)
    refine ⟨PH.source, PH.open_source.mem_nhds
      ((hΨA q (hSD q hq)).mem_toOpenPartialHomeomorph_source hd (by norm_num)), ?_⟩
    rw [← hcoe]; exact PH.injOn
  obtain ⟨V3, hV3o, hSV3, hinjV3⟩ := hinjS.exists_isOpen_superset hSc
    (fun q hq => (hΨA q (hSD q hq)).continuousAt) hloc
  set V := G1 ∩ G2 ∩ V3 with hVdef
  have hVo : IsOpen V := (hG1o.inter hG2o).inter hV3o
  have hSV : S ⊆ V := fun q hq => ⟨⟨hSG1 hq, hSG2 hq⟩, hSV3 hq⟩
  have hinjV : InjOn Ψ V := hinjV3.mono fun q hq => hq.2
  have hVD : ∀ q ∈ V, q ∈ D0 := fun q hq => hq.1.1.1
  have hVinj : ∀ t w, (t, w) ∈ V → Function.Injective (fderiv ℝ (E t) w) := by
    intro t w hq
    obtain ⟨e, he⟩ := hq.1.1.2
    exact (hinjΨ t w (hVD _ hq)).1 (by rw [← he]; exact e.injective)
  have hVc : ∀ t w, (t, w) ∈ V → ∀ s ∈ Icc (0:ℝ) 1, c =ᶠ[𝓝 (φ t s (x₀, w))] fun _ => 1 :=
    fun t w hq => hq.1.2.2
  have hVr : ∀ t w, (t, w) ∈ V → t ∈ Ioo (-r) r := by
    intro t w hq
    have := (hVD _ hq).1
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  -- local inverses with values in `V`
  set LI : ℝ × F → Prop := fun p => ∃ T, IsOpen T ∧ p ∈ T ∧ ∃ g : ℝ × F → ℝ × F,
    ContinuousOn g T ∧ ∀ p' ∈ T, g p' ∈ V ∧ Ψ (g p') = p' with hLIdef
  have hLIS : ∀ q ∈ S, LI (Ψ q) := by
    intro q hq
    obtain ⟨e, he⟩ := mem_range_equiv_of_injective (hSinj q hq)
    have hd : HasFDerivAt Ψ (e : (ℝ × F) →L[ℝ] (ℝ × F)) q := by rw [he]; exact hΨd q (hSD q hq)
    obtain ⟨T, hTo, hqT, g, hgc, hg⟩ := local_inverse_in (hΨA q (hSD q hq)) hd hVo (hSV hq)
    exact ⟨T, hTo, hqT, g, hgc, hg⟩
  set Tset := {p | LI p} with hTsetdef
  have hTo : IsOpen Tset := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨T, hTo, hpT, g, hgc, hg⟩
    exact Filter.mem_of_superset (hTo.mem_nhds hpT) fun p' hp' => ⟨T, hTo, hp', g, hgc, hg⟩
  -- the inverse on the whole region
  classical
  set Gt : ℝ → F → F := fun t x => if hx : ∃ w, (t, w) ∈ V ∧ E t w = x then hx.choose else 0
    with hGtdef
  have hGt_spec : ∀ t x, (∃ w, (t, w) ∈ V ∧ E t w = x) → (t, Gt t x) ∈ V ∧ E t (Gt t x) = x := by
    intro t x hx
    simp only [hGtdef, dif_pos hx]
    exact hx.choose_spec
  have hGt_uniq : ∀ t x w, (t, w) ∈ V → E t w = x → Gt t x = w := by
    intro t x w hw hE
    have hs := hGt_spec t x ⟨w, hw, hE⟩
    have := hinjV hs.1 hw (by simp only [hΨdef]; rw [hs.2, hE])
    exact congrArg Prod.snd this
  have hGt_loc : ∀ p, LI p → ∃ T, IsOpen T ∧ p ∈ T ∧ ∃ g : ℝ × F → ℝ × F, ContinuousOn g T ∧
      ∀ p' ∈ T, Gt p'.1 p'.2 = (g p').2 := by
    rintro p ⟨T, hTo, hpT, g, hgc, hg⟩
    refine ⟨T, hTo, hpT, g, hgc, fun p' hp' => ?_⟩
    obtain ⟨h1, h2⟩ := hg p' hp'
    have hfst : (g p').1 = p'.1 := by
      have := congrArg Prod.fst h2; simpa [hΨdef] using this
    have h3 : E p'.1 (g p').2 = p'.2 := by
      have := congrArg Prod.snd h2; simp only [hΨdef] at this; rw [← hfst]; exact this
    have hgp : g p' = (p'.1, (g p').2) := Prod.ext hfst rfl
    exact hGt_uniq _ _ _ (hgp ▸ h1) h3
  have hGt_cont : ∀ t x, LI (t, x) → ContinuousAt (Gt t) x := by
    intro t x hp
    obtain ⟨T, hTo, hpT, g, hgc, hg⟩ := hGt_loc _ hp
    have hι : Continuous fun x' : F => ((t, x') : ℝ × F) := continuous_const.prodMk continuous_id
    have hev : Gt t =ᶠ[𝓝 x] fun x' => (g (t, x')).2 := by
      filter_upwards [hι.continuousAt.preimage_mem_nhds (hTo.mem_nhds hpT)] with x' hx'
      exact hg (t, x') hx'
    refine ContinuousAt.congr ?_ hev.symm
    exact continuous_snd.continuousAt.comp
      (ContinuousAt.comp_of_eq ((hgc.continuousAt (hTo.mem_nhds hpT))) hι.continuousAt rfl)
  -- a tube around `{0} × R` where the inverse exists
  set S' : Set (ℝ × F) := (fun x => ((0:ℝ), x)) '' R with hS'
  have hS'c : IsCompact S' := hRc.image (continuous_const.prodMk continuous_id)
  have hS'T : S' ⊆ Tset := by
    rintro _ ⟨x, hx, rfl⟩
    show LI ((0:ℝ), x)
    have e : Ψ ((0:ℝ), G₀ x) = ((0:ℝ), x) := by simp only [hΨdef]; rw [hEK x hx]
    rw [← e]; exact hLIS ((0:ℝ), G₀ x) ⟨G₀ x, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨δ₁, hδ₁, hδ₁T⟩ := hS'c.exists_thickening_subset_open hTo hS'T
  have hT : ∀ t, |t| < δ₁ → ∀ x ∈ thickening δ₁ R, (t, x) ∈ Tset := by
    intro t ht x hx
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hx
    refine hδ₁T (mem_thickening_iff.2 ⟨((0:ℝ), y), ⟨y, hy, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt ht hxy
  have h00 : ((0:ℝ), (0:F)) ∈ V := hSV ⟨0, ⟨x₀, hx₀R, hG0⟩, rfl⟩
  obtain ⟨δ₂, hδ₂, hδ₂V⟩ := Metric.isOpen_iff.1 hVo _ h00
  have h0v : ((0:ℝ), v₀) ∈ V := hSV ⟨v₀, ⟨x₁, hx₁R, rfl⟩, rfl⟩
  obtain ⟨ε₃, hε₃, hε₃V⟩ := Metric.isOpen_iff.1 hVo _ h0v
  have hLIpre : ∀ t x, LI (t, x) → ∃ w, (t, w) ∈ V ∧ E t w = x := by
    rintro t x ⟨T, -, hpT, g, -, hg⟩
    obtain ⟨h1, h2⟩ := hg _ hpT
    have hfst : (g (t, x)).1 = t := by
      have := congrArg Prod.fst h2; simpa [hΨdef] using this
    have h3 : E t (g (t, x)).2 = x := by
      have := congrArg Prod.snd h2; simp only [hΨdef] at this
      calc E t (g (t, x)).2 = E (g (t, x)).1 (g (t, x)).2 := by rw [hfst]
        _ = x := this
    refine ⟨(g (t, x)).2, ?_, h3⟩
    have hgp : g (t, x) = (t, (g (t, x)).2) := Prod.ext hfst rfl
    rw [← hgp]; exact h1
  -- the shooting solutions and their continuity
  set v : ℝ → F := fun t => Gt t x₁ with hvdef
  have hv0 : v 0 = v₀ := hGt_uniq 0 x₁ v₀ h0v (hEG x₁ hx₁)
  have hx₁T : LI ((0:ℝ), x₁) := hT 0 (by simpa using hδ₁) x₁ (self_subset_thickening hδ₁ R hx₁R)
  have hvc : ContinuousAt v 0 := by
    obtain ⟨T, hTo', hpT, g, hgc, hg⟩ := hGt_loc _ hx₁T
    have hι : Continuous fun t : ℝ => ((t, x₁) : ℝ × F) := continuous_id.prodMk continuous_const
    have hev : v =ᶠ[𝓝 0] fun t => (g (t, x₁)).2 := by
      filter_upwards [hι.continuousAt.preimage_mem_nhds (hTo'.mem_nhds hpT)] with t ht
      exact hg (t, x₁) ht
    refine ContinuousAt.congr ?_ hev.symm
    exact continuous_snd.continuousAt.comp
      (ContinuousAt.comp_of_eq (hgc.continuousAt (hTo'.mem_nhds hpT)) hι.continuousAt rfl)
  have hvt : Tendsto v (𝓝 0) (𝓝 v₀) := by rw [← hv0]; exact hvc.tendsto
  -- uniform closeness of the perturbed rays
  have h0D : (0:ℝ) ∈ Ioo (-(r / 3)) (r / 3) := ⟨by linarith, by linarith⟩
  have hclose : ∀ η > 0, ∀ᶠ t in 𝓝 (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      dist (φ t s (x₀, v t)) (φ 0 s (x₀, v₀)) < η := by
    intro η hη
    have hev : ∀ σ ∈ Icc (0:ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 ((0:ℝ), σ),
        dist (φ z.1 (projIcc 0 1 zero_le_one z.2) (x₀, v z.1))
          (φ 0 (projIcc 0 1 zero_le_one z.2) (x₀, v₀)) < η := by
      intro σ hσ
      have hj := flow_joint_continuous hn hh hr hposr hc hcs hφ0 hφc hφd x₀ h0D v₀ σ
      have hm : ContinuousAt (fun z : ℝ × ℝ => ((z.1, v z.1), z.2)) ((0:ℝ), σ) :=
        (continuous_fst.continuousAt.prodMk (ContinuousAt.comp (f := fun z : ℝ × ℝ => z.1)
          (x := ((0:ℝ), σ)) hvc continuous_fst.continuousAt)).prodMk continuous_snd.continuousAt
      have h1 : ContinuousAt (fun z : ℝ × ℝ => φ z.1 (projIcc 0 1 zero_le_one z.2) (x₀, v z.1))
          ((0:ℝ), σ) := ContinuousAt.comp_of_eq hj hm (by simp [hv0])
      have hm2 : ContinuousAt (fun z : ℝ × ℝ => (((0:ℝ), v₀), z.2)) ((0:ℝ), σ) :=
        continuousAt_const.prodMk continuous_snd.continuousAt
      have h2 : ContinuousAt (fun z : ℝ × ℝ => φ 0 (projIcc 0 1 zero_le_one z.2) (x₀, v₀))
          ((0:ℝ), σ) := ContinuousAt.comp_of_eq hj hm2 rfl
      have hd := (h1.dist h2).eventually (gt_mem_nhds (show dist _ _ < η by simp [hv0, hη]))
      exact hd
    have hall := isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun (t : ℝ) (σ : ℝ) => dist (φ t (projIcc 0 1 zero_le_one σ) (x₀, v t))
          (φ 0 (projIcc 0 1 zero_le_one σ) (x₀, v₀)) < η) hev
    filter_upwards [hall] with t ht s hs
    have := ht s hs
    simpa [projIcc_of_mem _ hs] using this
  -- the perturbed rays leave `x₀` immediately (velocity near `a₀ ≠ 0`)
  set Vq : ℝ × (F × F) → F × F := fun q => rayVc (fun x => n x + q.1 * h x) c q.2 with hVq
  have hVqc : ContinuousOn Vq (Ioo (-r) r ×ˢ univ) :=
    (contDiffOn_rayVc_param (m := 0) (by simpa using hn.of_le (by norm_num))
      (by simpa using hh.of_le (by norm_num)) hposr (hc.of_le (by norm_num))).continuousOn
  set a₀ : F := (Vq ((0:ℝ), (x₀, v₀))).1 with ha₀
  have hc1 : c (x₀, v₀) = 1 := by
    have := (hc₀ v₀ (Or.inr hv₀W) 0 ⟨le_rfl, zero_le_one⟩).self_of_nhds
    simpa [hφ0] using this
  have ha₀ne : a₀ ≠ 0 := by
    have hn0 : 0 < n x₀ := by simpa using hposr 0 ⟨by linarith, hr⟩ x₀
    simp only [ha₀, hVq, rayVc, rayV, hc1, one_smul, zero_mul, add_zero]
    exact smul_ne_zero (by positivity) (hW₀ v₀ hv₀W)
  have ha₀pos : 0 < ‖a₀‖ := norm_pos_iff.2 ha₀ne
  set xd : ℝ × ℝ → F := fun z => (Vq (z.1, φ z.1 (projIcc 0 1 zero_le_one z.2) (x₀, v z.1))).1
    with hxd
  have hxdc : ContinuousAt xd ((0:ℝ), (0:ℝ)) := by
    have hj := flow_joint_continuous hn hh hr hposr hc hcs hφ0 hφc hφd x₀ h0D v₀ 0
    have hm : ContinuousAt (fun z : ℝ × ℝ => ((z.1, v z.1), z.2)) ((0:ℝ), (0:ℝ)) :=
      (continuous_fst.continuousAt.prodMk (ContinuousAt.comp (f := fun z : ℝ × ℝ => z.1)
        (x := ((0:ℝ), (0:ℝ))) hvc continuous_fst.continuousAt)).prodMk continuous_snd.continuousAt
    have h1 : ContinuousAt (fun z : ℝ × ℝ => φ z.1 (projIcc 0 1 zero_le_one z.2) (x₀, v z.1))
        ((0:ℝ), (0:ℝ)) := ContinuousAt.comp_of_eq hj hm (by simp [hv0])
    have hV0 : ContinuousAt Vq ((0:ℝ), φ 0 (projIcc 0 1 zero_le_one 0) (x₀, v 0)) :=
      hVqc.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, hr⟩, mem_univ _⟩)
    exact continuous_fst.continuousAt.comp
      (ContinuousAt.comp_of_eq hV0 (continuous_fst.continuousAt.prodMk h1) rfl)
  have hxd0 : xd ((0:ℝ), (0:ℝ)) = a₀ := by simp [hxd, ha₀, hv0, hφ0]
  obtain ⟨δv, hδv, hδv'⟩ := Metric.continuousAt_iff.1 hxdc (‖a₀‖ / 2) (by positivity)
  have hnear : ∀ t, |t| < δv → t ∈ Ioo (-r) r → ∀ s ∈ Ioo (0:ℝ) 1, s < δv →
      (φ t s (x₀, v t)).1 ≠ x₀ := by
    intro t ht htr s hs hsδ hEq
    set f : ℝ → F := fun σ => (φ t σ (x₀, v t)).1 - σ • a₀ with hf
    have hfc : ContinuousOn f (Icc 0 s) :=
      ((continuous_fst.comp (hφc t _)).sub (continuous_id.smul continuous_const)).continuousOn
    have hfd : ∀ σ ∈ Ico 0 s, HasDerivWithinAt f (xd (t, σ) - a₀) (Ici σ) σ := by
      intro σ hσ
      have hσ1 : σ ∈ Ico (0:ℝ) 1 := ⟨hσ.1, hσ.2.trans hs.2⟩
      have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := F) (F := F)).comp_hasDerivWithinAt σ
        (hφd t htr (x₀, v t) σ hσ1)
      have h2 := h1.sub ((hasDerivWithinAt_id σ (Ici σ)).smul_const a₀)
      convert h2 using 1
      all_goals first | rfl | simp [hxd, hVq, projIcc_of_mem _ (Ico_subset_Icc_self hσ1)]
    have hbd : ∀ σ ∈ Ico 0 s, ‖xd (t, σ) - a₀‖ ≤ ‖a₀‖ / 2 := by
      intro σ hσ
      have hd : dist ((t, σ) : ℝ × ℝ) (0, 0) < δv := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg hσ.1]
        exact max_lt ht (lt_of_lt_of_le hσ.2 hsδ.le)
      have := hδv' hd
      rw [hxd0, dist_eq_norm] at this
      exact this.le
    have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment hfc hfd hbd s
      ⟨hs.1.le, le_rfl⟩
    simp only [hf, hEq, zero_smul, sub_zero, hφ0, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hs.1.le] at hmv
    nlinarith [mul_pos hs.1 ha₀pos]
  -- away from `s = 0` the unperturbed ray stays away from `x₀`
  set s₁ : ℝ := min (δv / 2) (1 / 2) with hs₁
  have hs₁0 : 0 < s₁ := by positivity
  have hs₁1 : s₁ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hcm : Continuous fun s => ‖γ₀ s - x₀‖ := (hγ₀c.sub continuous_const).norm
  obtain ⟨s₂, hs₂, hmin⟩ := (isCompact_Icc (a := s₁) (b := 1)).exists_isMinOn
    (f := fun s => ‖γ₀ s - x₀‖) ⟨1, hs₁1.le, le_rfl⟩ hcm.continuousOn
  set m₁ := ‖γ₀ s₂ - x₀‖ with hm₁
  have hm₁pos : 0 < m₁ := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h' => ?_)
    rcases eq_or_lt_of_le hs₂.2 with h1 | h1
    · rw [h1, hγ₀1] at h'; exact hx₁₀ h'
    · exact hx₀U (h' ▸ hray s₂ ⟨hs₁0.trans_le hs₂.1, h1⟩)
  -- assembling the hypotheses of `travel_time_deriv`
  set U := thickening δ₁ R \ {x₀} with hUdef
  have hUo : IsOpen U := isOpen_thickening.sdiff isClosed_singleton
  have hx₁U : x₁ ∈ U := ⟨self_subset_thickening hδ₁ R hx₁R, hx₁₀⟩
  set W : ℝ → Set F := fun t => {w | (t, w) ∈ V ∧ w ≠ 0} with hWdef
  set δ := min (min δ₁ δ₂) δv with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hδv
  have hball : ∀ᶠ t in 𝓝 (0:ℝ), |t| < δ := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with t ht
    simpa [Real.dist_eq] using ht
  have hsmall : ∀ t, |t| < δ → |t| < δ₁ ∧ (t, (0:F)) ∈ V ∧ t ∈ Ioo (-r) r ∧ |t| < δv := by
    intro t ht
    have h1 : |t| < δ₁ := lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : |t| < δ₂ := lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : |t| < δv := lt_of_lt_of_le ht (min_le_right _ _)
    have hV0 : (t, (0:F)) ∈ V := hδ₂V (by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_self, sub_zero]
      exact max_lt h2 hδ₂)
    exact ⟨h1, hV0, hVr t 0 hV0, h3⟩
  have hU_W : ∀ t, |t| < δ → ∀ x ∈ U, Gt t x ∈ W t ∧ E t (Gt t x) = x := by
    intro t ht x hx
    obtain ⟨h1, hV0, htr, -⟩ := hsmall t ht
    obtain ⟨hs1, hs2⟩ := hGt_spec t x (hLIpre t x (hT t h1 x hx.1))
    refine ⟨⟨hs1, fun h0 => hx.2 (mem_singleton_iff.2 ?_)⟩, hs2⟩
    rw [← hs2, h0, hstat t htr]
  have hgeo : ∀ᶠ t in 𝓝 (0:ℝ), (∀ w ∈ W t, w ≠ 0) ∧
      (∀ w ∈ W t, ∀ s ∈ Icc (0:ℝ) 1, c =ᶠ[𝓝 (φ t s (x₀, w))] fun _ => 1) ∧
      (∀ w ∈ W t, Function.Injective (fderiv ℝ (fun w => (φ t 1 (x₀, w)).1) w)) ∧
      (∀ x ∈ U, Gt t x ∈ W t) ∧ (∀ x ∈ U, (φ t 1 (x₀, Gt t x)).1 = x) ∧
      ContinuousOn (Gt t) (insert x₀ U) ∧ Gt t x₀ = 0 := by
    filter_upwards [hball] with t ht
    obtain ⟨h1, hV0, htr, -⟩ := hsmall t ht
    refine ⟨fun w hw => hw.2, fun w hw => hVc t w hw.1, fun w hw => hVinj t w hw.1,
      fun x hx => (hU_W t ht x hx).1, fun x hx => (hU_W t ht x hx).2, ?_, ?_⟩
    · intro x hx
      have hxT : x ∈ thickening δ₁ R := by
        rcases hx with rfl | hx
        · exact self_subset_thickening hδ₁ R hx₀R
        · exact hx.1
      exact (hGt_cont t x (hT t h1 x hxT)).continuousWithinAt
    · exact hGt_uniq t x₀ 0 hV0 (hstat t htr)
  have hshoot : ∀ᶠ t in 𝓝 (0:ℝ), v t ∈ W t ∧ (φ t 1 (x₀, v t)).1 = x₁ ∧ Gt t x₁ = v t ∧
      ∀ s ∈ Ioo (0:ℝ) 1, (φ t s (x₀, v t)).1 ∈ U := by
    filter_upwards [hball, hclose (min δ₁ m₁) (lt_min hδ₁ hm₁pos)] with t ht hcl
    obtain ⟨h1, hV0, htr, h3⟩ := hsmall t ht
    refine ⟨(hU_W t ht x₁ hx₁U).1, (hU_W t ht x₁ hx₁U).2, rfl, fun s hs => ?_⟩
    have hd : dist (φ t s (x₀, v t)).1 (γ₀ s) < min δ₁ m₁ := by
      refine lt_of_le_of_lt ?_ (hcl s (Ioo_subset_Icc_self hs))
      rw [Prod.dist_eq]; exact le_max_left _ _
    refine ⟨mem_thickening_iff.2 ⟨γ₀ s, ⟨s, Ioo_subset_Icc_self hs, rfl⟩,
      lt_of_lt_of_le hd (min_le_left _ _)⟩, fun hx => ?_⟩
    rw [mem_singleton_iff] at hx
    by_cases hss : s < s₁
    · exact hnear t h3 htr s hs (lt_of_lt_of_le hss ((min_le_left _ _).trans (by linarith)))
        hx
    · have hmin' : m₁ ≤ ‖γ₀ s - x₀‖ := hmin ⟨not_lt.1 hss, hs.2.le⟩
      rw [hx, dist_comm, dist_eq_norm] at hd
      linarith [min_le_right δ₁ m₁]
  have hpos : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, 0 < n x + t * h x := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hr) hr] with t ht using hposr t ht
  have hvK : ∀ᶠ t in 𝓝 (0:ℝ), v t ∈ closedBall v₀ (ε₃ / 2) :=
    hvt.eventually (closedBall_mem_nhds v₀ (half_pos hε₃))
  have huniq : ∀ w ∈ closedBall v₀ (ε₃ / 2), (φ 0 1 (x₀, w)).1 = x₁ → w = v₀ := by
    intro w hw hE
    have hwV : ((0:ℝ), w) ∈ V := hε₃V (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self]
      exact max_lt hε₃ (lt_of_le_of_lt (mem_closedBall.1 hw) (half_lt_self hε₃)))
    have := hinjV hwV h0v (by simp only [hΨdef]; rw [show E 0 w = x₁ from hE, show E 0 v₀ = x₁ from hEG x₁ hx₁])
    exact congrArg Prod.snd this
  -- `G 0` is Lipschitz near `x₁` (the local inverse at `(0, v₀)` is `C¹`)
  have hq1 : ((0:ℝ), v₀) ∈ S := ⟨v₀, ⟨x₁, hx₁R, rfl⟩, rfl⟩
  obtain ⟨e1, he1⟩ := mem_range_equiv_of_injective (hSinj _ hq1)
  have hd1 : HasFDerivAt Ψ (e1 : (ℝ × F) →L[ℝ] (ℝ × F)) ((0:ℝ), v₀) := by
    rw [he1]; exact hΨd _ (hSD _ hq1)
  have hCq1 := hΨA _ (hSD _ hq1)
  have hLiC := hCq1.to_localInverse hd1 one_ne_zero
  set Li := hCq1.localInverse hd1 one_ne_zero with hLi
  have hright : ∀ᶠ y in 𝓝 (Ψ ((0:ℝ), v₀)), Ψ (Li y) = y :=
    (hCq1.hasStrictFDerivAt hd1 one_ne_zero).eventually_right_inverse
  have hLi0 : Li (Ψ ((0:ℝ), v₀)) = ((0:ℝ), v₀) := hCq1.localInverse_apply_image hd1 one_ne_zero
  have hLiV : ∀ᶠ y in 𝓝 (Ψ ((0:ℝ), v₀)), Li y ∈ V :=
    hLiC.continuousAt.preimage_mem_nhds (by rw [hLi0]; exact hVo.mem_nhds h0v)
  obtain ⟨K, tL, htL, hLip⟩ := hLiC.exists_lipschitzOnWith
  have hΨq1 : Ψ ((0:ℝ), v₀) = ((0:ℝ), x₁) := by
    simp only [hΨdef]; rw [show E 0 v₀ = x₁ from hEG x₁ hx₁]
  rw [hΨq1] at hright hLiV htL
  have htL' : ∀ᶠ y in 𝓝 ((0:ℝ), x₁), y ∈ tL := htL
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 ((htL'.and hright).and hLiV)
  have hGLi : ∀ x ∈ Metric.ball x₁ ρ, Gt 0 x = (Li ((0:ℝ), x)).2 := by
    intro x hx
    have hmem : dist ((0:ℝ), x) ((0:ℝ), x₁) < ρ := by
      rw [Prod.dist_eq, dist_self]; exact max_lt hρ hx
    obtain ⟨⟨-, h2⟩, h3⟩ := hρs hmem
    have hfst : (Li ((0:ℝ), x)).1 = 0 := by
      have := congrArg Prod.fst h2; simpa [hΨdef] using this
    have hgp : Li ((0:ℝ), x) = ((0:ℝ), (Li ((0:ℝ), x)).2) := Prod.ext hfst rfl
    have hE2 : E 0 (Li ((0:ℝ), x)).2 = x := by
      have := congrArg Prod.snd h2; simp only [hΨdef] at this
      calc E 0 (Li ((0:ℝ), x)).2 = E (Li ((0:ℝ), x)).1 (Li ((0:ℝ), x)).2 := by rw [hfst]
        _ = x := this
    exact hGt_uniq 0 x _ (hgp ▸ h3) hE2
  refine ⟨U, W, Gt, v, closedBall v₀ (ε₃ / 2), hUo, hx₁U, hgeo, hshoot,
    isCompact_closedBall v₀ (ε₃ / 2), hvK, by rw [hv0]; exact huniq, hv0, hvt,
    ρ, K, hρ, K.coe_nonneg, fun x hx x' hx' => ?_, fun w hw _ => ?_⟩
  · rw [hGLi x hx, hGLi x' hx']
    have hm : ∀ y ∈ Metric.ball x₁ ρ, ((0:ℝ), y) ∈ tL := fun y hy => by
      have hmem : dist ((0:ℝ), y) ((0:ℝ), x₁) < ρ := by
        rw [Prod.dist_eq, dist_self]; exact max_lt hρ hy
      exact (hρs hmem).1.1
    have := hLip.dist_le_mul _ (hm x hx) _ (hm x' hx')
    calc dist (Li ((0:ℝ), x)).2 (Li ((0:ℝ), x')).2 ≤ dist (Li ((0:ℝ), x)) (Li ((0:ℝ), x')) := by
          rw [Prod.dist_eq]; exact le_max_right _ _
      _ ≤ K * dist ((0:ℝ), x) ((0:ℝ), x') := this
      _ = K * dist x x' := by rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  · have hwV : ((0:ℝ), w) ∈ V := hε₃V (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self]
      exact max_lt hε₃ (lt_of_le_of_lt (mem_closedBall.1 hw) (half_lt_self hε₃)))
    exact hGt_uniq 0 _ w hwV rfl

/-- **First variation of the travel time from simplicity of `n` alone**: `Γ'(0) = ∫ h(γ₀)|γ₀'|`. -/
theorem travel_time_deriv_simple {n h : F → ℝ} (hn : ContDiff ℝ 3 n) (hh : ContDiff ℝ 3 h)
    {r : ℝ} (hr : 0 < r) (hposr : ∀ t ∈ Ioo (-r) r, ∀ x, 0 < n x + t * h x)
    {c : F × F → ℝ} (hc : ContDiff ℝ 2 c) (hcs : HasCompactSupport c)
    {φ : ℝ → ℝ → F × F → F × F} (hφ0 : ∀ t a, φ t 0 a = a)
    (hφc : ∀ t a, Continuous fun s => φ t s a)
    (hφd : ∀ t ∈ Ioo (-r) r, ∀ a, ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt (fun s => φ t s a)
      (rayVc (fun x => n x + t * h x) c (φ t s a)) (Ici s) s)
    (hφJ : ∀ t ∈ Ioo (-r) r, ∀ b, ∃ J : ℝ → (F × F) →L[ℝ] (F × F), J 0 = ContinuousLinearMap.id ℝ _ ∧
      Continuous J ∧ (∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt J
        ((fderiv ℝ (rayVc (fun x => n x + t * h x) c) (φ t s b)).comp (J s)) (Ici s) s) ∧
      ∀ s ∈ Icc (0:ℝ) 1, HasFDerivAt (φ t s) (J s) b)
    (x₀ x₁ : F) {U₀ W₀ : Set F} {G₀ : F → F} (hU₀ : IsOpen U₀) (hx₁ : x₁ ∈ U₀)
    (hW₀ : ∀ v ∈ W₀, v ≠ 0)
    (hc₀ : ∀ v ∈ insert 0 W₀, ∀ s ∈ Icc (0:ℝ) 1, c =ᶠ[𝓝 (φ 0 s (x₀, v))] fun _ => 1)
    (hinj₀ : ∀ v ∈ insert 0 W₀, Function.Injective (fderiv ℝ (fun w => (φ 0 1 (x₀, w)).1) v))
    (hGW : ∀ x ∈ U₀, G₀ x ∈ W₀) (hEG : ∀ x ∈ U₀, (φ 0 1 (x₀, G₀ x)).1 = x)
    (hGc : ContinuousOn G₀ (insert x₀ U₀)) (hG0 : G₀ x₀ = 0)
    (hray : ∀ s ∈ Ioo (0:ℝ) 1, (φ 0 s (x₀, G₀ x₁)).1 ∈ U₀) :
    ∃ v : ℝ → F, v 0 = G₀ x₁ ∧ Tendsto v (𝓝 0) (𝓝 (G₀ x₁)) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), (φ t 1 (x₀, v t)).1 = x₁) ∧
      HasDerivAt (fun t => ‖v t‖ / (n x₀ + t * h x₀))
        (len h (fun s => (φ 0 s (x₀, G₀ x₁)).1)
          (fun s => (rayV n (φ 0 s (x₀, G₀ x₁))).1)) 0 := by
  obtain ⟨U, W, G, v, Kc, hUo, hx₁U, hgeo, hshoot, hK, hvK, huniq, hv0, hvt, -⟩ :=
    simple_setup hn hh hr hposr hc hcs hφ0 hφc hφd x₀ x₁ hU₀ hx₁ hW₀ hc₀ hinj₀ hGW hEG hGc hG0
      hray
  have hpos : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, 0 < n x + t * h x := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hr) hr] with t ht using hposr t ht
  have hTD := travel_time_deriv hn hh hpos hc hcs hφ0 hφc (Filter.eventually_of_mem (Ioo_mem_nhds (neg_neg_of_pos hr) hr) hφd) (Filter.eventually_of_mem (Ioo_mem_nhds (neg_neg_of_pos hr) hr) hφJ) x₀ x₁ hUo hx₁U hgeo hshoot
    hK hvK huniq
  rw [hv0] at hTD
  refine ⟨v, hv0, hvt, ?_, hTD⟩
  filter_upwards [hshoot] with t ht using ht.2.1

/-- **Pointwise second-order remainder of the travel time, from simplicity of `n` alone**:
`|Γ(t) - Γ(0) - t ∫ h(γ₀)|γ₀'|| ≤ C t²`. -/
theorem travel_time_second_simple {n h : F → ℝ} (hn : ContDiff ℝ 3 n) (hh : ContDiff ℝ 3 h)
    (hhs : HasCompactSupport h)
    {r : ℝ} (hr : 0 < r) (hposr : ∀ t ∈ Ioo (-r) r, ∀ x, 0 < n x + t * h x)
    {c : F × F → ℝ} (hc : ContDiff ℝ 2 c) (hcs : HasCompactSupport c)
    {φ : ℝ → ℝ → F × F → F × F} (hφ0 : ∀ t a, φ t 0 a = a)
    (hφc : ∀ t a, Continuous fun s => φ t s a)
    (hφd : ∀ t ∈ Ioo (-r) r, ∀ a, ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt (fun s => φ t s a)
      (rayVc (fun x => n x + t * h x) c (φ t s a)) (Ici s) s)
    (hφJ : ∀ t ∈ Ioo (-r) r, ∀ b, ∃ J : ℝ → (F × F) →L[ℝ] (F × F), J 0 = ContinuousLinearMap.id ℝ _ ∧
      Continuous J ∧ (∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt J
        ((fderiv ℝ (rayVc (fun x => n x + t * h x) c) (φ t s b)).comp (J s)) (Ici s) s) ∧
      ∀ s ∈ Icc (0:ℝ) 1, HasFDerivAt (φ t s) (J s) b)
    (x₀ x₁ : F) {U₀ W₀ : Set F} {G₀ : F → F} (hU₀ : IsOpen U₀) (hx₁ : x₁ ∈ U₀)
    (hW₀ : ∀ v ∈ W₀, v ≠ 0)
    (hc₀ : ∀ v ∈ insert 0 W₀, ∀ s ∈ Icc (0:ℝ) 1, c =ᶠ[𝓝 (φ 0 s (x₀, v))] fun _ => 1)
    (hinj₀ : ∀ v ∈ insert 0 W₀, Function.Injective (fderiv ℝ (fun w => (φ 0 1 (x₀, w)).1) v))
    (hGW : ∀ x ∈ U₀, G₀ x ∈ W₀) (hEG : ∀ x ∈ U₀, (φ 0 1 (x₀, G₀ x)).1 = x)
    (hGc : ContinuousOn G₀ (insert x₀ U₀)) (hG0 : G₀ x₀ = 0)
    (hray : ∀ s ∈ Ioo (0:ℝ) 1, (φ 0 s (x₀, G₀ x₁)).1 ∈ U₀) :
    ∃ v : ℝ → F, v 0 = G₀ x₁ ∧ (∀ᶠ t in 𝓝 (0:ℝ), (φ t 1 (x₀, v t)).1 = x₁) ∧
      ∃ C, ∀ᶠ t in 𝓝 (0:ℝ), |‖v t‖ / (n x₀ + t * h x₀) - ‖G₀ x₁‖ / (n x₀ + 0 * h x₀) -
        t * len h (fun s => (φ 0 s (x₀, G₀ x₁)).1) (fun s => (rayV n (φ 0 s (x₀, G₀ x₁))).1)|
          ≤ C * t ^ 2 := by
  obtain ⟨U, W, G, v, Kc, hUo, hx₁U, hgeo, hshoot, hK, hvK, huniq, hv0, -, ρ, LG, hρ, hLG,
    hGl, hGE⟩ :=
    simple_setup hn hh hr hposr hc hcs hφ0 hφc hφd x₀ x₁ hU₀ hx₁ hW₀ hc₀ hinj₀ hGW hEG hGc hG0
      hray
  have hpos : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, 0 < n x + t * h x := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hr) hr] with t ht using hposr t ht
  obtain ⟨C, hC⟩ := travel_time_second hn hh hhs hpos hc hcs hφ0 hφc (Filter.eventually_of_mem (Ioo_mem_nhds (neg_neg_of_pos hr) hr) hφd) (Filter.eventually_of_mem (Ioo_mem_nhds (neg_neg_of_pos hr) hr) hφJ) x₀ x₁ hUo hx₁U hgeo
    hshoot hK hvK huniq hρ hLG hGl hGE
  rw [hv0] at hC
  refine ⟨v, hv0, ?_, C, hC⟩
  filter_upwards [hshoot] with t ht using ht.2.1

end InverseProblemsLean.Travel
