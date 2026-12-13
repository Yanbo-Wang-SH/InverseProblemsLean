import InverseProblemsLean.FIO.Param
import InverseProblemsLean.FIO.WKBF

/-!
# The parametrix amplitude in the large-parameter form

`PhiE(p, ξ) = |ξ| φ₁(τ, x, ξ/|ξ|)`, `ampE = (1 − χ₀) Σⱼ (i|ξ|)^{-j} Bⱼ(τ, x, ξ/|ξ|)`,
`WE = e^{iΦ} ampE ∈ EH 0`, and `LopP WE = e^{iΦ} errE` with `errE = (1 − χ₀)(i|ξ|)^{-J} L B_J`
classical of order `−J` (`LopP_WE`).
-/

open Set Filter Topology Metric Complex
open scoped ContDiff InnerProductSpace

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma fderiv_const_mul_all {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : F → ℂ} (C : ℂ)
    (y : F) : fderiv ℝ (fun y => C * u y) y = C • fderiv ℝ u y := by
  by_cases hC : C = 0
  · subst hC; ext v; simp
  by_cases hd : DifferentiableAt ℝ u y
  · exact (hd.hasFDerivAt.const_mul C).fderiv
  · have hd' : ¬ DifferentiableAt ℝ (fun y => C * u y) y := by
      intro h; apply hd
      have := h.const_mul C⁻¹
      simpa [← mul_assoc, inv_mul_cancel₀ hC] using this
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd']; ext v; simp

lemma Lop_const_mul (a : E → E →L[ℝ] E) (c : E → ℝ) (f : ℝ → E → ℂ) (C : ℂ) (τ : ℝ) (x : E) :
    Lop a c (fun s y => C * f s y) τ x = C * Lop a c f τ x := by
  unfold Lop Pc
  rw [deriv_const_mul_field', deriv_const_mul_field']
  have h1 : ∀ i, (fun y => fderiv ℝ (fun y' => C * f τ y') y (a y (PDE.bas E i))) =
      fun y => C * fderiv ℝ (f τ) y (a y (PDE.bas E i)) := fun i => by
    funext y; rw [fderiv_const_mul_all]; rfl
  simp only [h1, fderiv_const_mul_all, ContinuousLinearMap.smul_apply, smul_eq_mul]
  simp only [mul_add, mul_neg, Finset.mul_sum]; ring

/-- the homogeneous phase -/
noncomputable def PhiE (φ1 : ℝ → E → E → ℝ) (q : (ℝ × E) × E) : ℝ := ‖q.2‖ * φ1 q.1.1 q.1.2 (nrm q.2)

/-- the amplitude -/
noncomputable def ampE (B : ℕ → ℝ × (E × E) → ℂ) (J : ℕ) (p : ℝ × E) (ξ : E) : ℂ :=
  ((1 - chi0 ξ : ℝ) : ℂ) * ∑ j ∈ Finset.range (J + 1),
    ((‖ξ‖ ^ (-(j : ℝ)) : ℝ) : ℂ) * ((I⁻¹) ^ j * B j (p.1, (p.2, nrm ξ)))

/-- the oscillatory amplitude `e^{iΦ} b` -/
noncomputable def WE (φ1 : ℝ → E → E → ℝ) (B : ℕ → ℝ × (E × E) → ℂ) (J : ℕ) (p : ℝ × E) (ξ : E) : ℂ :=
  cexp (I * PhiE φ1 (p, ξ)) * ampE B J p ξ

/-- the error amplitude -/
noncomputable def errE (a : E → E →L[ℝ] E) (c : E → ℝ) (B : ℕ → ℝ × (E × E) → ℂ) (J : ℕ)
    (p : ℝ × E) (ξ : E) : ℂ :=
  ((1 - chi0 ξ : ℝ) : ℂ) * ∑ j ∈ ({()} : Finset Unit),
    ((‖ξ‖ ^ (-(J : ℝ)) : ℝ) : ℂ) * ((I⁻¹) ^ J * LW a c (B J) (p.1, (p.2, nrm ξ)))

variable {a : E → E →L[ℝ] E} {c : E → ℝ} {x0 : E} {R T₁ : ℝ} {φ1 : ℝ → E → E → ℝ}
  {Ξf Xc Zc : ℝ → E → E → E} {Ω : Set E} {c0 : ℝ}

lemma Dom_of {T r τ : ℝ} {x ξ : E} (hp : ((τ, x) : ℝ × E) ∈ Ioo (-T) T ×ˢ ball x0 r) (hξ : ξ ≠ 0) :
    (τ, (x, nrm ξ)) ∈ Dom x0 T r := ⟨hp.1, hp.2, nrm_mem_annO hξ⟩

lemma PhiE_smooth {T r : ℝ} (hφ : ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => φ1 w.1 w.2.1 w.2.2) (Dom x0 T r)) :
    ContDiffOn ℝ ∞ (PhiE φ1) ((Ioo (-T) T ×ˢ ball x0 r) ×ˢ {ξ : E | ξ ≠ 0}) := by
  intro q hq
  have hq0 : q.2 ≠ 0 := hq.2
  refine ContDiffAt.contDiffWithinAt ?_
  have h1 : ContDiffAt ℝ ∞ (fun w : ℝ × (E × E) => φ1 w.1 w.2.1 w.2.2) (q.1.1, (q.1.2, nrm q.2)) :=
    hφ.contDiffAt ((isOpen_Dom x0 T r).mem_nhds (Dom_of hq.1 hq0))
  have h2 : ContDiffAt ℝ ∞ (fun q : (ℝ × E) × E => ((q.1.1, (q.1.2, nrm q.2)) : ℝ × (E × E))) q :=
    (contDiffAt_fst.comp q contDiffAt_fst).prodMk ((contDiffAt_snd.comp q contDiffAt_fst).prodMk
      ((nrm_contDiffAt hq0).comp q contDiffAt_snd))
  have h3 := h1.comp q h2
  exact ((contDiffAt_norm ℝ hq0).comp q contDiffAt_snd).mul h3

lemma PhiE_hom (p : ℝ × E) {t : ℝ} (ht : 0 < t) (ξ : E) : PhiE φ1 (p, t • ξ) = t * PhiE φ1 (p, ξ) := by
  simp only [PhiE, nrm_smul ht, norm_smul, Real.norm_eq_abs, abs_of_pos ht]; ring

lemma ampE_hsym {T r : ℝ} {B : ℕ → ℝ × (E × E) → ℂ} {J : ℕ}
    (hB : ∀ j ≤ J, ContDiffOn ℝ ∞ (B j) (Dom x0 T r)) :
    HSym (Ioo (-T) T ×ˢ ball x0 r) 0 (ampE B J) := by
  have hHs : ∀ j ∈ Finset.range (J + 1), ContDiffOn ℝ ∞
      (fun q : (ℝ × E) × E => (I⁻¹) ^ j * B j (q.1.1, (q.1.2, q.2)))
      ((Ioo (-T) T ×ˢ ball x0 r) ×ˢ annO) := by
    intro j hj
    have hj' : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hm : ContDiff ℝ ∞ (fun q : (ℝ × E) × E => ((q.1.1, (q.1.2, q.2)) : ℝ × (E × E))) :=
      (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
    have hmap : MapsTo (fun q : (ℝ × E) × E => ((q.1.1, (q.1.2, q.2)) : ℝ × (E × E)))
        ((Ioo (-T) T ×ˢ ball x0 r) ×ˢ annO) (Dom x0 T r) := fun q hq => ⟨hq.1.1, hq.1.2, hq.2⟩
    have h := (hB j hj').comp hm.contDiffOn hmap
    exact contDiffOn_const.mul h
  have hU : IsOpen (Ioo (-T) T ×ˢ ball x0 r : Set (ℝ × E)) := isOpen_Ioo.prod isOpen_ball
  have key := hsym_sphere hU (Finset.range (J + 1)) (fun j => -(j : ℝ)) (μ := 0)
    (fun j _ => by simp) _ hHs
  exact key

lemma errE_hsym {T r : ℝ} {B : ℕ → ℝ × (E × E) → ℂ} {J : ℕ}
    (hB : ContDiffOn ℝ ∞ (B J) (Dom x0 T r)) (ha : ContDiffOn ℝ ∞ a Ω) (hc : ContDiffOn ℝ ∞ c Ω)
    (hDΩ : ∀ w ∈ Dom x0 T r, w.2.1 ∈ Ω) :
    HSym (Ioo (-T) T ×ˢ ball x0 r) (-(J : ℝ)) (errE a c B J) := by
  have hL := LW_contDiffOn (isOpen_Dom x0 T r) hB ha hDΩ hc
  have hHs : ∀ j ∈ ({()} : Finset Unit), ContDiffOn ℝ ∞
      (fun q : (ℝ × E) × E => (I⁻¹) ^ J * LW a c (B J) (q.1.1, (q.1.2, q.2)))
      ((Ioo (-T) T ×ˢ ball x0 r) ×ˢ annO) := by
    intro j _
    have hm : ContDiff ℝ ∞ (fun q : (ℝ × E) × E => ((q.1.1, (q.1.2, q.2)) : ℝ × (E × E))) :=
      (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
    have hmap : MapsTo (fun q : (ℝ × E) × E => ((q.1.1, (q.1.2, q.2)) : ℝ × (E × E)))
        ((Ioo (-T) T ×ˢ ball x0 r) ×ˢ annO) (Dom x0 T r) := fun q hq => ⟨hq.1.1, hq.1.2, hq.2⟩
    have h := hL.comp hm.contDiffOn hmap
    exact contDiffOn_const.mul h
  have hU : IsOpen (Ioo (-T) T ×ˢ ball x0 r : Set (ℝ × E)) := isOpen_Ioo.prod isOpen_ball
  have key := hsym_sphere hU ({()} : Finset Unit) (fun _ => -(J : ℝ)) (μ := -(J : ℝ))
    (fun j _ => le_rfl) _ hHs
  exact key

lemma WE_EH {T r : ℝ} {B : ℕ → ℝ × (E × E) → ℂ} {J : ℕ}
    (hB : ∀ j ≤ J, ContDiffOn ℝ ∞ (B j) (Dom x0 T r)) :
    EH (Ioo (-T) T ×ˢ ball x0 r) (PhiE φ1) 0 (WE φ1 B J) :=
  ⟨ampE B J, ampE_hsym hB, fun _ _ _ => rfl⟩

/-- slices of oscillatory amplitudes are smooth -/
lemma EH.slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} (hU : IsOpen U)
    {Φ : P × E → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ (U ×ˢ {ξ : E | ξ ≠ 0})) {μ : ℝ} {F : P → E → ℂ}
    (hF : EH U Φ μ F) (ξ : E) : ContDiffOn ℝ ∞ (fun p => F p ξ) U := by
  obtain ⟨b, hb, hFb⟩ := hF
  by_cases hξ : ξ = 0
  · subst hξ
    refine (contDiffOn_const (c := (0 : ℂ))).congr fun p hp => ?_
    rw [hFb p hp, hb.vanish p hp 0 (by simp)]; simp
  · have hi : ContDiff ℝ ∞ (fun p : P => ((p, ξ) : P × E)) := contDiff_id.prodMk contDiff_const
    have h1 : ContDiffOn ℝ ∞ (fun p => Φ (p, ξ)) U := hΦ.comp hi.contDiffOn fun p hp => ⟨hp, hξ⟩
    have h2 : ContDiffOn ℝ ∞ (fun p => b p ξ) U :=
      hb.smooth.comp hi.contDiffOn fun p hp => ⟨hp, mem_univ _⟩
    have h3 : ContDiffOn ℝ ∞ (fun p => cexp (I * Φ (p, ξ))) U :=
      (contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn h1)).cexp
    exact (h3.mul h2).congr fun p hp => hFb p hp ξ

lemma inv_pow_rpow {k : ℝ} (hk : 0 < k) (j : ℕ) :
    ((k ^ (-(j : ℝ)) : ℝ) : ℂ) * (I⁻¹) ^ j = ((I * k)⁻¹) ^ j := by
  rw [Real.rpow_neg hk.le, Real.rpow_natCast, mul_inv, mul_pow]
  push_cast; ring

/-- **the WKB identity for the parametrix amplitude** -/
theorem LopP_WE (hPD : PhaseData a x0 R T₁ φ1 Ξf Xc Zc) (hR : 0 < R) (ha : ContDiffOn ℝ ∞ a Ω)
    (hsym : ∀ x ∈ Ω, ∀ u v, ⟪a x u, v⟫_ℝ = ⟪u, a x v⟫_ℝ) (hc0 : 0 < c0)
    (hpos : ∀ x ∈ Ω, ∀ ξ, c0 * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ) (hBΩ : closedBall x0 R ⊆ Ω)
    {J : ℕ} {T r : ℝ} {B : ℕ → ℝ × (E × E) → ℂ} (hT : T ≤ T₁) (hr : r ≤ R / 2)
    (hA : AmpProp a c φ1 Ξf x0 J T r B) {p : ℝ × E} (hp : p ∈ Ioo (-T) T ×ˢ ball x0 r) (ξ : E) :
    LopP a c (WE φ1 B J) p ξ = cexp (I * PhiE φ1 (p, ξ)) * errE a c B J p ξ := by
  obtain ⟨τ, x⟩ := p
  have hU : IsOpen (Ioo (-T) T ×ˢ ball x0 r : Set (ℝ × E)) := isOpen_Ioo.prod isOpen_ball
  have hφ : ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => φ1 w.1 w.2.1 w.2.2) (Dom x0 T r) :=
    hPD.smooth.mono (Dom_mono hT hr)
  have hEH := WE_EH (φ1 := φ1) hA.1
  have hsl := EH.slice hU (PhiE_smooth hφ) hEH ξ
  have hAU : ContDiffOn ℝ ∞ (fun p : ℝ × E => a p.2) (Ioo (-T) T ×ˢ ball x0 r) :=
    ha.comp contDiffOn_snd fun q hq => hBΩ (ball_subset_closedBall (ball_subset_ball (by linarith) hq.2))
  by_cases hξ : ξ = 0
  · subst hξ
    have hz : ∀ p', WE φ1 B J p' 0 = 0 := fun p' => by simp [WE, ampE, chi0_one (by simp : ‖(0 : E)‖ ≤ 1)]
    have hz' : (fun p' => WE φ1 B J p' 0) = fun _ => 0 := funext hz
    simp [LopP, PcP, Dv, hz', hz, errE, chi0_one (by simp : ‖(0 : E)‖ ≤ 1)]
  have hk : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  rw [← LopP_slice hU hsl hAU hp]
  set C : ℂ := ((1 - chi0 ξ : ℝ) : ℂ)
  have hfun : (fun s y => WE φ1 B J (s, y) ξ) = fun s y => C * (cexp (I * ‖ξ‖ * φ1 s y (nrm ξ)) *
      ∑ j ∈ Finset.range (J + 1), ((I * ‖ξ‖)⁻¹) ^ j * B j (s, (y, nrm ξ))) := by
    funext s y
    simp only [WE, PhiE, ampE, C]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← inv_pow_rpow hk j]; push_cast; ring
  rw [hfun, Lop_const_mul, wkb_final hPD hR ha hsym hc0 hpos hBΩ hT hr hA (Dom_of hp hξ)
    (norm_ne_zero_iff.2 hξ)]
  simp only [errE, PhiE, Finset.sum_singleton, C]
  rw [← inv_pow_rpow hk J]; push_cast; ring

end InverseProblemsLean.FIO
