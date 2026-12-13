import InverseProblemsLean.Travel.RayFlow

/-!
# The Gauss lemma for the ray flow

For a variation `δz(t) = J(t) δ` of a ray `z(t) = (x(t), p(t))`,
`d/dt ⟨p, δx⟩ = dH(z)(δz)`, and `dH(z(t))(δz(t)) = dH(z(0))(δ)` by conservation of `H`;
hence `⟨p(T), δx(T)⟩ = ⟨p(0), δx(0)⟩ + T dH(z(0))(δ)`.
-/

open Set Filter Topology InnerProductSpace
open scoped NNReal Gradient

namespace InverseProblemsLean.Travel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {n : F → ℝ} (hn : ContDiff ℝ 3 n) (hpos : ∀ x, 0 < n x)
include hn hpos

/-- the `x`-component of the linearised ray field -/
noncomputable def rayV1D (n : F → ℝ) (z δ : F × F) : F :=
  (n z.1)⁻¹ ^ 2 • δ.2 + (-2 * (n z.1)⁻¹ ^ 3 * fderiv ℝ n z.1 δ.1) • z.2

lemma rayV1_hasDerivAt {γ : ℝ → F × F} {γ' : F × F} {t : ℝ} (hd : HasDerivAt γ γ' t) :
    HasDerivAt (fun u => (rayV n (γ u)).1) (rayV1D n (γ t) γ') t := by
  have hx : HasDerivAt (fun u => (γ u).1) γ'.1 t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := F) (F := F)).comp_hasDerivAt t hd
  have hp : HasDerivAt (fun u => (γ u).2) γ'.2 t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := F) (F := F)).comp_hasDerivAt t hd
  have hD : HasFDerivAt n (fderiv ℝ n (γ t).1) (γ t).1 :=
    ((hn.differentiable (by norm_num)) _).hasFDerivAt
  have hnx : HasDerivAt (fun u => n (γ u).1) (fderiv ℝ n (γ t).1 γ'.1) t :=
    hD.comp_hasDerivAt t hx
  have hne := (hpos (γ t).1).ne'
  have hi := (hnx.inv hne).pow 2
  have h := hi.smul hp
  refine h.congr_deriv ?_
  unfold rayV1D
  simp only [Pi.inv_apply, Pi.pow_apply]
  congr 1
  congr 1
  norm_num
  field_simp

lemma differentiable_rayV : Differentiable ℝ (rayV n) :=
  (contDiff_rayV hn hpos).differentiable (by norm_num)

lemma fderiv_rayV_fst (z δ : F × F) : (fderiv ℝ (rayV n) z δ).1 = rayV1D n z δ := by
  have hγ : HasDerivAt (fun s : ℝ => z + s • δ) δ 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const δ).const_add z
  have h1 : HasFDerivAt (rayV n) (fderiv ℝ (rayV n) z) (z + (0:ℝ) • δ) := by
    simpa using ((differentiable_rayV hn hpos) z).hasFDerivAt
  have h1' := h1.comp_hasDerivAt (0:ℝ) hγ
  have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (E := F) (F := F)).comp_hasDerivAt (0:ℝ) h1'
  have h3 := rayV1_hasDerivAt hn hpos hγ
  rw [zero_smul, add_zero] at h3
  exact h2.unique h3

lemma inner_rayV1D (z δ : F × F) :
    ⟪z.2, rayV1D n z δ⟫_ℝ + ⟪(rayV n z).2, δ.1⟫_ℝ = hamD n z δ := by
  unfold rayV1D rayV hamD
  simp only [inner_add_right, inner_smul_right, inner_smul_left, real_inner_self_eq_norm_sq,
    RCLike.conj_to_real]
  rw [real_inner_comm δ.1 (∇ n z.1), inner_grad hn hpos]
  have := (hpos z.1).ne'
  field_simp
  ring

/-- **Gauss lemma** along a trajectory of the cut-off ray flow lying where `c ≡ 1`. -/
theorem gauss {c : F × F → ℝ} {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → F × F → F × F}
    (hφ0 : ∀ b, φ 0 b = b) (hφc : ∀ b, Continuous fun t => φ t b)
    (hφd : ∀ b, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => φ t b) (rayVc n c (φ t b)) (Ici t) t)
    {a : F × F} {J : ℝ → (F × F) →L[ℝ] (F × F)} (hJ0 : J 0 = ContinuousLinearMap.id ℝ _)
    (hJc : Continuous J)
    (hJd : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt J ((fderiv ℝ (rayVc n c) (φ t a)).comp (J t)) (Ici t) t)
    (hJ : ∀ t ∈ Icc 0 T, HasFDerivAt (φ t) (J t) a)
    (hc1 : ∀ t ∈ Icc 0 T, c =ᶠ[𝓝 (φ t a)] fun _ => 1) (δ : F × F) :
    ⟪(φ T a).2, (J T δ).1⟫_ℝ = ⟪a.2, δ.1⟫_ℝ + T * hamD n a δ := by
  -- conservation of `dH`
  have hcons : ∀ b, ∀ t ∈ Icc 0 T, ham n (φ t b) = ham n b := by
    intro b t ht
    have := ham_const hn hpos c (γ := fun t => φ t b) (hφc b).continuousOn (hφd b) t ht
    simpa [hφ0] using this
  have hdH : ∀ t ∈ Icc 0 T, hamD n (φ t a) (J t δ) = hamD n a δ := by
    intro t ht
    have h1 : HasFDerivAt (fun b => ham n (φ t b))
        ((fderiv ℝ (ham n) (φ t a)).comp (J t)) a :=
      ((differentiable_ham hn hpos) _).hasFDerivAt.comp a (hJ t ht)
    have h2 : (fun b => ham n (φ t b)) = ham n := funext fun b => hcons b t ht
    rw [h2] at h1
    have h3 := congrArg (fun L => L δ) (h1.unique ((differentiable_ham hn hpos) a).hasFDerivAt)
    simp only [ContinuousLinearMap.comp_apply] at h3
    rw [fderiv_ham hn hpos, fderiv_ham hn hpos] at h3
    exact h3
  -- the function `⟨p, δx⟩ - t dH` is constant
  set f : ℝ → ℝ := fun t => ⟪(φ t a).2, (J t δ).1⟫_ℝ - t * hamD n a δ with hf
  have hfc : ContinuousOn f (Icc 0 T) := by
    refine Continuous.continuousOn ?_
    refine Continuous.sub ?_ (continuous_id.mul continuous_const)
    exact (continuous_snd.comp (hφc a)).inner
      (continuous_fst.comp ((ContinuousLinearMap.apply ℝ (F × F) δ).continuous.comp hJc))
  have hfd : ∀ t ∈ Ico 0 T, HasDerivWithinAt f 0 (Ici t) t := by
    intro t ht
    have hz := hφd a t ht
    have hp : HasDerivWithinAt (fun t => (φ t a).2) (rayVc n c (φ t a)).2 (Ici t) t :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := F) (F := F)).comp_hasDerivWithinAt t hz
    have hJδ : HasDerivWithinAt (fun t => J t δ)
        (((fderiv ℝ (rayVc n c) (φ t a)).comp (J t)) δ + J t 0) (Ici t) t :=
      (hJd t ht).clm_apply (hasDerivWithinAt_const t _ δ)
    have hξ := (hasFDerivAt_fst (𝕜 := ℝ) (E := F) (F := F)).comp_hasDerivWithinAt t hJδ
    have hin := HasDerivWithinAt.inner ℝ hp hξ
    have hlin := (hasDerivWithinAt_id t (Ici t)).mul_const (hamD n a δ)
    have := hin.sub hlin
    refine this.congr_deriv ?_
    have htI : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    have hev : rayVc n c =ᶠ[𝓝 (φ t a)] rayV n := by
      filter_upwards [hc1 t htI] with z hz
      simp [rayVc, hz]
    have hc1t : c (φ t a) = 1 := (hc1 t htI).self_of_nhds
    simp only [Function.comp_def, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
      hev.fderiv_eq, fderiv_rayV_fst hn hpos, rayVc, hc1t, one_smul, one_mul, map_zero,
      add_zero]
    rw [inner_rayV1D hn hpos, hdH t htI]
    simp
  have hT' : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have := constant_of_has_deriv_right_zero hfc hfd T hT'
  simp only [hf, hφ0, hJ0, ContinuousLinearMap.id_apply, zero_mul, sub_zero] at this
  linarith

end InverseProblemsLean.Travel
