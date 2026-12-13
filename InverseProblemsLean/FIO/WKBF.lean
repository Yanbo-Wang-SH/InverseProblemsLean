import InverseProblemsLean.FIO.Lin

/-!
# The WKB construction: `L(e^{ikφ} Σ (ik)^{-j} B_j) = e^{ikφ} (ik)^{-J} L B_J`
-/

open Set Filter Topology Metric Complex
open scoped ContDiff InnerProductSpace

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {D : Set (ℝ × (E × E))}

lemma slice_cda (hD : IsOpen D) {F : ℝ × (E × E) → G} (hF : ContDiffOn ℝ ∞ F D) {τ : ℝ} {x η : E}
    (hw : (τ, (x, η)) ∈ D) : ContDiffAt ℝ 2 (fun v : ℝ × E => F (v.1, (v.2, η))) (τ, x) :=
  ((hF.contDiffAt (hD.mem_nhds hw)).of_le (by simp)).comp (τ, x)
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffAt

lemma slice_tx {F : ℝ × (E × E) → G} {τ : ℝ} {x η : E} (h : DifferentiableAt ℝ F (τ, (x, η)))
    (V : E) : fderiv ℝ (fun v : ℝ × E => F (v.1, (v.2, η))) (τ, x) ((1 : ℝ), V) =
      dT F (τ, (x, η)) + dX F (τ, (x, η)) V := by
  have hi : HasFDerivAt (fun v : ℝ × E => ((v.1, (v.2, η)) : ℝ × (E × E)))
      ((ContinuousLinearMap.fst ℝ ℝ E).prod ((ContinuousLinearMap.snd ℝ ℝ E).prod 0)) (τ, x) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
  rw [show (fun v : ℝ × E => F (v.1, (v.2, η))) = F ∘ (fun v : ℝ × E => ((v.1, (v.2, η)) : ℝ × (E × E)))
    from rfl, (h.hasFDerivAt.comp (τ, x) hi).fderiv]
  show fderiv ℝ F _ ((1 : ℝ), (V, (0 : E))) = _
  rw [show ((1 : ℝ), (V, (0 : E))) = ((1 : ℝ), ((0 : E), (0 : E))) + ((0 : ℝ), (V, (0 : E))) by simp,
    map_add]
  rfl

lemma dX_smul (F : ℝ × (E × E) → ℂ) (w : ℝ × (E × E)) (t : ℝ) (v : E) :
    dX F w (t • v) = t • dX F w v := by
  unfold dX
  rw [show ((0 : ℝ), (t • v, (0 : E))) = t • ((0 : ℝ), (v, (0 : E))) by simp, map_smul]

lemma wkb_alg (dd Pd p : ℝ) (hp : p ≠ 0) (Bj Tj Xj s : ℂ)
    (h : Tj + ((p⁻¹ : ℝ) : ℂ) * Xj = (((dd - Pd) / (2 * p) : ℝ) : ℂ) * Bj + s) :
    (dd : ℂ) * Bj - 2 * (p : ℂ) * Tj - 2 * Xj - (Pd : ℂ) * Bj = -(2 * (p : ℂ) * s) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have hT : Tj = (((dd - Pd) / (2 * p) : ℝ) : ℂ) * Bj + s - ((p⁻¹ : ℝ) : ℂ) * Xj := by
    rw [← h]; ring
  rw [hT]
  push_cast
  field_simp
  ring

lemma telescope (q : ℂ) (hq : q ≠ 0) (L : ℕ → ℂ) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), q ^ j * (L j - q⁻¹ * (if j = 0 then 0 else L (j - 1))) = q ^ J * L J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [pow_succ]
    field_simp
    ring

variable {a : E → E →L[ℝ] E} {c : E → ℝ} {x0 : E} {R T₁ : ℝ} {φ1 : ℝ → E → E → ℝ}
  {Ξf Xc Zc : ℝ → E → E → E} {Ω : Set E} {c0 : ℝ}

/-- **WKB**: with the amplitudes of `amp_hier`, the error of the truncated WKB sum is
`e^{ikφ}(ik)^{-J} L B_J`. -/
theorem wkb_final (hPD : PhaseData a x0 R T₁ φ1 Ξf Xc Zc) (hR : 0 < R) (ha : ContDiffOn ℝ ∞ a Ω)
    (hsym : ∀ x ∈ Ω, ∀ u v, ⟪a x u, v⟫_ℝ = ⟪u, a x v⟫_ℝ) (hc0 : 0 < c0)
    (hpos : ∀ x ∈ Ω, ∀ ξ, c0 * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ) (hBΩ : closedBall x0 R ⊆ Ω)
    {J : ℕ} {T r : ℝ} {B : ℕ → ℝ × (E × E) → ℂ} (hT : T ≤ T₁) (hr : r ≤ R / 2)
    (hA : AmpProp a c φ1 Ξf x0 J T r B) {τ : ℝ} {x η : E} (hw : (τ, (x, η)) ∈ Dom x0 T r)
    {k : ℝ} (hk : k ≠ 0) :
    Lop a c (fun s y => cexp (I * k * φ1 s y η) *
        ∑ j ∈ Finset.range (J + 1), ((I * k)⁻¹) ^ j * B j (s, (y, η))) τ x =
      cexp (I * k * φ1 τ x η) * (((I * k)⁻¹) ^ J * LW a c (B J) (τ, (x, η))) := by
  obtain ⟨hBs, -, -, htr⟩ := hA
  set w : ℝ × (E × E) := (τ, (x, η)) with hwdef
  have hD := isOpen_Dom x0 T r
  have hDΩ := Dom_sub_Ω (T := T) hR hBΩ hr
  have hw1 : w ∈ Dom x0 T₁ (R / 2) := Dom_mono hT hr hw
  have hxR : x ∈ ball x0 R := ball_subset_ball (by linarith) hw.2.1
  have hsub : ball x0 R ⊆ Ω := ball_subset_closedBall.trans hBΩ
  have haA : ContDiffAt ℝ ∞ a x := ha.contDiffAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hxR) hsub)
  have hxΩ : x ∈ Ω := hsub hxR
  set q : ℂ := (I * k)⁻¹ with hq
  have hIk : I * (k : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hk)
  have hq0 : q ≠ 0 := inv_ne_zero hIk
  set S : ℝ × (E × E) → ℂ := fun v => ∑ j ∈ Finset.range (J + 1), q ^ j * B j v with hSdef
  have hBs' : ∀ j ∈ Finset.range (J + 1), ContDiffOn ℝ ∞ (B j) (Dom x0 T r) :=
    fun j hj => hBs j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have hS : ContDiffOn ℝ ∞ S (Dom x0 T r) := sum_contDiffOn _ _ hBs'
  have hΦ : ContDiffOn ℝ ∞ (PhiW φ1) (Dom x0 T r) := hPD.smooth.mono (Dom_mono hT hr)
  obtain ⟨-, hgrad, hdt⟩ := hPD.pt τ hw1.1 x hw1.2.1 η hw1.2.2
  set Ξ := Ξf τ x η with hΞ
  have hpW := pW_eq hPD hw1
  have hpp := pW_pos hPD hc0 hpos hBΩ hw1
  have hin : 0 < ⟪a x Ξ, Ξ⟫_ℝ := by
    have h := hpW; simp only [hwdef] at h
    rw [← Real.sqrt_pos, ← h]; exact hpp
  set p := pW φ1 w with hpdef
  have hp2 : p ^ 2 = ⟪a x Ξ, Ξ⟫_ℝ := by rw [hpW]; exact Real.sq_sqrt hin.le
  have hdt' : deriv (fun s => φ1 s x η) τ = -p := by rw [hdt.deriv, hpW]
  -- apply the reduction
  have hred := L_wkb_red (c := c) (φ := fun s y => φ1 s y η) (B := fun s y => S (s, (y, η)))
    (haA.of_le (by simp)) (hsym x hxΩ) (slice_cda (F := PhiW φ1) hD hΦ hw) (slice_cda hD hS hw)
    hgrad.fderiv hdt' hp2 k
  simp only [hSdef] at hred ⊢
  rw [hred]
  congr 1
  -- slices to `W`-form
  have e1 : deriv (deriv fun s => φ1 s x η) τ = dT (dT (PhiW φ1)) w := slice_tt hD hΦ hw
  have e2 : Pdiv a (fun y => φ1 τ y η) x = PdivW a (PhiW φ1) w := Pdiv_slice hD hΦ ha hDΩ hw
  have e3 : deriv (fun s => S (s, (x, η))) τ = dT S w := (slice_t (diff_of_mem hD hS hw)).deriv
  have e4 : fderiv ℝ (fun y => S (τ, (y, η))) x (a x Ξ) = dX S w (a x Ξ) :=
    slice_x_apply (diff_of_mem hD hS hw) _
  have e5 : Lop a c (fun s y => S (s, (y, η))) τ x = LW a c S w := Lop_slice hD hS ha hDΩ c hw
  simp only [hSdef] at e3 e4 e5
  rw [e1, e2, e3, e4, e5, dT_sum hD _ _ hBs' hw, dX_sum hD _ _ hBs' hw, LW_sum hD ha hDΩ c _ _ hBs' hw]
  -- the per-`j` identity
  have hper : ∀ j ∈ Finset.range (J + 1),
      ((dT (dT (PhiW φ1)) w : ℝ) : ℂ) * B j w - 2 * (p : ℂ) * dT (B j) w - 2 * dX (B j) w (a x Ξ) -
        ((PdivW a (PhiW φ1) w : ℝ) : ℂ) * B j w = -(if j = 0 then 0 else LW a c (B (j - 1)) w) := by
    intro j hj
    have hjJ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have ht := htr j hjJ w hw
    have hV : Vf a Ξf τ x η = (p⁻¹ : ℝ) • a x Ξ := by
      unfold Vf
      rw [psym_vel (haA.differentiableAt (by simp)) (hsym x hxΩ) hin]
      congr 2
      simp only [psym, hpW]
      rfl
    simp only [hwdef] at ht
    rw [slice_tx (diff_of_mem hD (hBs j hjJ) hw), hV, dX_smul, Complex.real_smul] at ht
    have := wkb_alg _ _ p hpp.ne' _ _ _ _ ht
    rw [this]
    unfold srcW
    split_ifs
    · simp
    · have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hpp.ne'
      rw [show pW φ1 (τ, (x, η)) = p from rfl]
      push_cast
      field_simp
      rfl
  rw [← telescope q hq0 (fun j => LW a c (B j) w) J]
  have hqi : q⁻¹ = I * k := by rw [hq, inv_inv]
  rw [hqi]
  simp only [← hwdef]
  rw [Finset.sum_congr rfl (f := fun j => q ^ j * (LW a c (B j) w - I * k * (if j = 0 then 0 else LW a c (B (j - 1)) w))) (g := fun j => q ^ j * LW a c (B j) w + I * k *
      (((dT (dT (PhiW φ1)) w : ℝ) : ℂ) * (q ^ j * B j w) - 2 * (p : ℂ) * (q ^ j * dT (B j) w) -
        2 * (q ^ j * dX (B j) w (a x Ξ)) - ((PdivW a (PhiW φ1) w : ℝ) : ℂ) * (q ^ j * B j w)))
      fun j hj => by have := hper j hj; linear_combination (-(I * k * q ^ j)) * this]
  simp only [mul_sub, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

end InverseProblemsLean.FIO
