import InverseProblemsLean.FIO.OscFhat

/-!
# Hamiltonians homogeneous of degree one in `ξ`

`p : E × E → ℝ`, `p(x, sξ) = s p(x, ξ)` (`s > 0`) on a cone `U`.  Partial differentials `dxp`,
`dξp`, the Hamilton field `hamV = (∇_ξ p, −∇_x p)`, and the Euler identities:
`dξp(x,ξ) ξ = p(x,ξ)` (`euler`), `dξp` homogeneous of degree zero, hence `D_ξ(dξp)·ξ = 0`
(`euler_dξ`), and `D_x(dξp ξ) = dxp` (`euler_dx`).
-/

open Set Filter Topology
open scoped InnerProductSpace ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `∂_x p` -/
noncomputable def dxp (p : E × E → ℝ) (q : E × E) : E →L[ℝ] ℝ :=
  (fderiv ℝ p q).comp (ContinuousLinearMap.inl ℝ E E)

/-- `∂_ξ p` -/
noncomputable def dξp (p : E × E → ℝ) (q : E × E) : E →L[ℝ] ℝ :=
  (fderiv ℝ p q).comp (ContinuousLinearMap.inr ℝ E E)

/-- the Hamilton field `(∇_ξ p, −∇_x p)` -/
noncomputable def hamV (p : E × E → ℝ) (q : E × E) : E × E :=
  ((InnerProductSpace.toDual ℝ E).symm (dξp p q), -(InnerProductSpace.toDual ℝ E).symm (dxp p q))

lemma inner_hamV_fst (p : E × E → ℝ) (q : E × E) (v : E) :
    ⟪(hamV p q).1, v⟫_ℝ = dξp p q v := by
  simp [hamV, InnerProductSpace.toDual_symm_apply]

lemma inner_hamV_snd (p : E × E → ℝ) (q : E × E) (v : E) :
    ⟪(hamV p q).2, v⟫_ℝ = -dxp p q v := by
  simp [hamV, inner_neg_left, InnerProductSpace.toDual_symm_apply]

/-- homogeneity of degree one in `ξ` near `q` -/
def Homog1 (p : E × E → ℝ) (U : Set (E × E)) : Prop :=
  ∀ q ∈ U, ∀ s : ℝ, 0 < s → (q.1, s • q.2) ∈ U ∧ p (q.1, s • q.2) = s * p q

lemma dξp_apply (p : E × E → ℝ) (q : E × E) (v : E) : dξp p q v = fderiv ℝ p q (0, v) := by
  simp [dξp]

lemma dxp_apply (p : E × E → ℝ) (q : E × E) (v : E) : dxp p q v = fderiv ℝ p q (v, 0) := by
  simp [dxp]

/-- **Euler**: `∂_ξ p(x,ξ) ξ = p(x,ξ)` -/
theorem euler {p : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hp : DifferentiableOn ℝ p U)
    (hh : Homog1 p U) {q : E × E} (hq : q ∈ U) : dξp p q q.2 = p q := by
  -- `s ↦ p(x, sξ) = s p(x,ξ)` near `s = 1`
  have hline : HasDerivAt (fun s : ℝ => p (q.1, s • q.2)) (fderiv ℝ p q (0, q.2)) 1 := by
    have hd : DifferentiableAt ℝ p q := hp.differentiableAt (hU.mem_nhds hq)
    have hg : HasDerivAt (fun s : ℝ => ((q.1, s • q.2) : E × E)) ((0 : E), q.2) 1 :=
      (hasDerivAt_const 1 q.1).prodMk ((hasDerivAt_id 1).smul_const q.2 |>.congr_deriv (by simp))
    have hd' : HasFDerivAt p (fderiv ℝ p q) ((q.1, (1 : ℝ) • q.2) : E × E) := by
      rw [one_smul, Prod.mk.eta]; exact hd.hasFDerivAt
    have := hd'.comp_hasDerivAt (x := (1 : ℝ)) hg
    simpa [Function.comp_def] using this
  have hlin : HasDerivAt (fun s : ℝ => p (q.1, s • q.2)) (p q) 1 := by
    have h2 : HasDerivAt (fun s : ℝ => s * p q) (p q) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (p q)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs
    exact (hh q hq s hs).2
  rw [dξp_apply]; exact hline.unique hlin

lemma fderiv_split (p : E × E → ℝ) (q δ : E × E) :
    fderiv ℝ p q δ = dxp p q δ.1 + dξp p q δ.2 := by
  rw [dxp_apply, dξp_apply, ← map_add]; simp

lemma hasFDerivAt_dξp {p : E × E → ℝ} {q : E × E} {D2 : E × E →L[ℝ] E × E →L[ℝ] ℝ}
    (h : HasFDerivAt (fderiv ℝ p) D2 q) :
    HasFDerivAt (dξp p) ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip
      (ContinuousLinearMap.inr ℝ E E) ∘L D2) q := by
  have := h.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inr ℝ E E) q)
  rw [show dξp p = fun y => (fderiv ℝ p y).comp (ContinuousLinearMap.inr ℝ E E) from rfl]
  convert this using 1
  simp

/-- **Euler, differentiated**: `(D dξp(q)[δ]) ξ = ∂_x p(q) δₓ` -/
theorem euler_D {p : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hp : ContDiffOn ℝ 2 p U)
    (hh : Homog1 p U) {q : E × E} (hq : q ∈ U) (δ : E × E) :
    fderiv ℝ (dξp p) q δ q.2 = dxp p q δ.1 := by
  have hpd : DifferentiableOn ℝ p U := hp.differentiableOn (by norm_num)
  have hfd : DifferentiableAt ℝ (fderiv ℝ p) q := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ p) U := hp.fderiv_of_isOpen hU (by norm_num)
    exact (h1.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hq)
  have hD := hasFDerivAt_dξp hfd.hasFDerivAt
  -- `q ↦ dξp p q q.2` agrees with `p` near `q`
  have hev : (fun q' => dξp p q' q'.2) =ᶠ[𝓝 q] p := by
    filter_upwards [hU.mem_nhds hq] with q' hq' using euler hU hpd hh hq'
  have hg : HasFDerivAt (fun q' => dξp p q' q'.2)
      (((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inr ℝ E E) ∘L
        fderiv ℝ (fderiv ℝ p) q).flip q.2 + (dξp p q).comp (ContinuousLinearMap.snd ℝ E E)) q := by
    have := hD.clm_apply (hasFDerivAt_snd (p := q))
    convert this using 1
    ext δ' <;> simp [add_comm]
  have hp' : HasFDerivAt p (fderiv ℝ p q) q := (hpd.differentiableAt (hU.mem_nhds hq)).hasFDerivAt
  have heq := hg.unique (hp'.congr_of_eventuallyEq hev)
  set A := (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inr ℝ E E) ∘L
    fderiv ℝ (fderiv ℝ p) q
  have h1 : A δ q.2 + dξp p q δ.2 = dxp p q δ.1 + dξp p q δ.2 := by
    have := congrArg (fun L : E × E →L[ℝ] ℝ => L δ) heq
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at this
    rw [this, fderiv_split]
  rw [hD.fderiv]
  linarith

/-- the derivative of the Hamilton field -/
lemma hasFDerivAt_hamV {p : E × E → ℝ} {q : E × E} {D2 : E × E →L[ℝ] E × E →L[ℝ] ℝ}
    (h : HasFDerivAt (fderiv ℝ p) D2 q) :
    HasFDerivAt (hamV p)
      ((((InnerProductSpace.toDual ℝ E).symm.toLinearEquiv.toContinuousLinearEquiv :
          (E →L[ℝ] ℝ) ≃L[ℝ] E) : (E →L[ℝ] ℝ) →L[ℝ] E).comp
          ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inr ℝ E E) ∘L D2) |>.prod
        (-(((InnerProductSpace.toDual ℝ E).symm.toLinearEquiv.toContinuousLinearEquiv :
          (E →L[ℝ] ℝ) ≃L[ℝ] E) : (E →L[ℝ] ℝ) →L[ℝ] E).comp
          ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inl ℝ E E) ∘L D2))) q := by
  set T : (E →L[ℝ] ℝ) →L[ℝ] E := (((InnerProductSpace.toDual ℝ E).symm.toLinearEquiv.toContinuousLinearEquiv :
    (E →L[ℝ] ℝ) ≃L[ℝ] E) : (E →L[ℝ] ℝ) →L[ℝ] E)
  have hξ := hasFDerivAt_dξp h
  have hx : HasFDerivAt (dxp p) ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip
      (ContinuousLinearMap.inl ℝ E E) ∘L D2) q := by
    have := h.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inl ℝ E E) q)
    rw [show dxp p = fun y => (fderiv ℝ p y).comp (ContinuousLinearMap.inl ℝ E E) from rfl]
    convert this using 1
    simp
  have h1 := T.hasFDerivAt.comp q hξ
  have h2 := (T.hasFDerivAt.comp q hx).neg
  exact h1.prodMk h2

/-- **the conserved pairing**: along a Hamilton trajectory `G` with linearised flow `J`,
`τ ↦ ⟨Ξ(τ), (J(τ) w)ₓ⟩` is constant -/
theorem ham_invariant {p : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hp : ContDiffOn ℝ 2 p U)
    (hh : Homog1 p U) {G : ℝ → E × E} {J : ℝ → (E × E →L[ℝ] E × E)} {τ : ℝ} (hGU : G τ ∈ U)
    (hG : HasDerivAt G (hamV p (G τ)) τ)
    (hJ : HasDerivAt J ((fderiv ℝ (hamV p) (G τ)).comp (J τ)) τ) (w : E × E) :
    HasDerivAt (fun s => ⟪(G s).2, (J s w).1⟫_ℝ) 0 τ := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ p) (G τ) := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ p) U := hp.fderiv_of_isOpen hU (by norm_num)
    exact (h1.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hGU)
  have hH := hasFDerivAt_hamV hfd.hasFDerivAt
  have hJw : HasDerivAt (fun s => J s w) ((fderiv ℝ (hamV p) (G τ)).comp (J τ) w) τ := by
    simpa using hJ.clm_apply (hasDerivAt_const τ w)
  have hs : HasDerivAt (fun s => (G s).2) (hamV p (G τ)).2 τ := by
    exact (hasFDerivAt_snd (p := G τ)).comp_hasDerivAt τ hG
  have hf : HasDerivAt (fun s => (J s w).1) ((fderiv ℝ (hamV p) (G τ)).comp (J τ) w).1 τ := by
    exact (hasFDerivAt_fst (p := J τ w)).comp_hasDerivAt τ hJw
  have h := hs.inner ℝ hf
  convert h using 1
  set δ := J τ w
  rw [hH.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  rw [inner_hamV_snd]
  have he := euler_D hU hp hh hGU δ
  rw [(hasFDerivAt_dξp hfd.hasFDerivAt).fderiv] at he
  simp at he ⊢
  have hi : ∀ L : E →L[ℝ] ℝ, ⟪(G τ).2, (InnerProductSpace.toDual ℝ E).symm L⟫_ℝ = L (G τ).2 :=
    fun L => by rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rw [hi]
  simp
  linarith

end InverseProblemsLean.FIO
