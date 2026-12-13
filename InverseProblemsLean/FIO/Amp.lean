import InverseProblemsLean.FIO.PhaseData

/-!
# The amplitude hierarchy

With `Φ(τ,x,η) = φ₁`, `p = −∂_τΦ`, `γ = (∂_τ²Φ − div(a∇Φ))/(2p)` and the velocity
`V = (hamV p (x, Ξ))₁`: amplitudes `B₀, …, B_J` on a smaller domain with `B₀(0) = 1`,
`B_j(0) = 0` (`j ≥ 1`) and `∂_τB_j + DB_j·V = γB_j + f_j`, `f₀ = 0`, `f_j = L B_{j−1}/(2p)` (`amp_hier`).
-/

open Set Filter Topology Metric Complex
open scoped ContDiff InnerProductSpace

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {a : E → E →L[ℝ] E} {x0 : E} {R T₁ : ℝ} {φ1 : ℝ → E → E → ℝ} {Ξf Xc Zc : ℝ → E → E → E}

/-- the uncurried phase -/
def PhiW (φ1 : ℝ → E → E → ℝ) (w : ℝ × (E × E)) : ℝ := φ1 w.1 w.2.1 w.2.2

/-- `p = −∂_τ φ₁` -/
noncomputable def pW (φ1 : ℝ → E → E → ℝ) (w : ℝ × (E × E)) : ℝ := -dT (PhiW φ1) w

/-- `γ = (∂_τ²φ₁ − div(a∇φ₁)) / (2p)` -/
noncomputable def gW (a : E → E →L[ℝ] E) (φ1 : ℝ → E → E → ℝ) (w : ℝ × (E × E)) : ℝ :=
  (dT (dT (PhiW φ1)) w - PdivW a (PhiW φ1) w) / (2 * pW φ1 w)

/-- the velocity `(hamV p (x, Ξ))₁` -/
noncomputable def Vf (a : E → E →L[ℝ] E) (Ξf : ℝ → E → E → E) (τ : ℝ) (x η : E) : E :=
  (hamV (psym a) (x, Ξf τ x η)).1

lemma pW_eq (hPD : PhaseData a x0 R T₁ φ1 Ξf Xc Zc) {w : ℝ × (E × E)} (hw : w ∈ Dom x0 T₁ (R / 2)) :
    pW φ1 w = Real.sqrt ⟪a w.2.1 (Ξf w.1 w.2.1 w.2.2), Ξf w.1 w.2.1 w.2.2⟫_ℝ := by
  obtain ⟨-, -, hd⟩ := hPD.pt w.1 hw.1 w.2.1 hw.2.1 w.2.2 hw.2.2
  have h := slice_t (F := PhiW φ1) (τ := w.1) (x := w.2.1) (η := w.2.2)
    (diff_of_mem (isOpen_Dom x0 T₁ (R / 2)) hPD.smooth hw)
  have := h.unique hd
  simp only [pW, Prod.mk.eta] at this ⊢
  linarith

lemma pW_pos (hPD : PhaseData a x0 R T₁ φ1 Ξf Xc Zc) {c0 : ℝ} (hc0 : 0 < c0) {Ω : Set E}
    (hpos : ∀ x ∈ Ω, ∀ ξ, c0 * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ) (hBΩ : closedBall x0 R ⊆ Ω)
    {w : ℝ × (E × E)} (hw : w ∈ Dom x0 T₁ (R / 2)) : 0 < pW φ1 w := by
  rw [pW_eq hPD hw]
  obtain ⟨hne, -, -⟩ := hPD.pt w.1 hw.1 w.2.1 hw.2.1 w.2.2 hw.2.2
  have hxΩ : w.2.1 ∈ Ω := hBΩ (ball_subset_closedBall (ball_subset_ball (by
    have := hPD.T_pos; linarith [show (0:ℝ) ≤ R from by
      have := hw.2.1; rw [mem_ball] at this; linarith [dist_nonneg (x := w.2.1) (y := x0)]]) hw.2.1))
  have h1 := hpos _ hxΩ (Ξf w.1 w.2.1 w.2.2)
  have h2 : 0 < c0 * ‖Ξf w.1 w.2.1 w.2.2‖ ^ 2 := by have := norm_pos_iff.2 hne; positivity
  exact Real.sqrt_pos.2 (by linarith)

section hier

variable {c : E → ℝ} {Ω : Set E} {c0 : ℝ}

lemma Dom_sub_Ω (hR : 0 < R) (hBΩ : closedBall x0 R ⊆ Ω) {T r : ℝ} (hr : r ≤ R / 2) :
    ∀ w ∈ Dom x0 T r, w.2.1 ∈ Ω := fun w hw =>
  hBΩ (ball_subset_closedBall (ball_subset_ball (by linarith) hw.2.1))

lemma pW_smooth (hPD : PhaseData a x0 R T₁ φ1 Ξf Xc Zc) :
    ContDiffOn ℝ ∞ (pW φ1) (Dom x0 T₁ (R / 2)) :=
  (dT_contDiffOn (isOpen_Dom x0 T₁ (R / 2)) hPD.smooth).neg

lemma gW_smooth (hPD : PhaseData a x0 R T₁ φ1 Ξf Xc Zc) (hR : 0 < R) (ha : ContDiffOn ℝ ∞ a Ω)
    (hc0 : 0 < c0) (hpos : ∀ x ∈ Ω, ∀ ξ, c0 * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ) (hBΩ : closedBall x0 R ⊆ Ω) :
    ContDiffOn ℝ ∞ (gW a φ1) (Dom x0 T₁ (R / 2)) := by
  have hD := isOpen_Dom x0 T₁ (R / 2)
  refine ((dT_contDiffOn hD (dT_contDiffOn hD hPD.smooth)).sub
    (PdivW_contDiffOn hD hPD.smooth ha (Dom_sub_Ω hR hBΩ le_rfl))).div
    (contDiffOn_const.mul (pW_smooth hPD)) fun w hw => ?_
  have := pW_pos hPD hc0 hpos hBΩ hw
  positivity

/-- the source of the `j`-th transport equation -/
noncomputable def srcW (a : E → E →L[ℝ] E) (c : E → ℝ) (φ1 : ℝ → E → E → ℝ)
    (B : ℕ → ℝ × (E × E) → ℂ) (j : ℕ) (w : ℝ × (E × E)) : ℂ :=
  if j = 0 then 0 else LW a c (B (j - 1)) w * (((2 * pW φ1 w)⁻¹ : ℝ) : ℂ)

/-- the properties of the amplitudes `B₀..B_J` on `Dom x₀ T r` -/
def AmpProp (a : E → E →L[ℝ] E) (c : E → ℝ) (φ1 : ℝ → E → E → ℝ) (Ξf : ℝ → E → E → E) (x0 : E)
    (J : ℕ) (T r : ℝ) (B : ℕ → ℝ × (E × E) → ℂ) : Prop :=
  (∀ j ≤ J, ContDiffOn ℝ ∞ (B j) (Dom x0 T r)) ∧
  (∀ x ∈ ball x0 r, ∀ η ∈ (annO : Set E), B 0 (0, (x, η)) = 1) ∧
  (∀ j, 1 ≤ j → j ≤ J → ∀ x ∈ ball x0 r, ∀ η ∈ (annO : Set E), B j (0, (x, η)) = 0) ∧
  (∀ j ≤ J, ∀ w ∈ Dom x0 T r,
    fderiv ℝ (fun v : ℝ × E => B j (v.1, (v.2, w.2.2))) (w.1, w.2.1) ((1 : ℝ), Vf a Ξf w.1 w.2.1 w.2.2) =
      (gW a φ1 w : ℂ) * B j w + srcW a c φ1 B j w)

/-- **the amplitude hierarchy** -/
theorem amp_hier (hPD : PhaseData a x0 R T₁ φ1 Ξf Xc Zc) (hR : 0 < R) (ha : ContDiffOn ℝ ∞ a Ω)
    (hc : ContDiffOn ℝ ∞ c Ω) (hc0 : 0 < c0) (hpos : ∀ x ∈ Ω, ∀ ξ, c0 * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ)
    (hBΩ : closedBall x0 R ⊆ Ω) (J : ℕ) :
    ∃ T r : ℝ, ∃ B : ℕ → ℝ × (E × E) → ℂ, 0 < T ∧ T ≤ T₁ ∧ 0 < r ∧ r ≤ R / 2 ∧
      AmpProp a c φ1 Ξf x0 J T r B := by
  have hgs := gW_smooth hPD hR ha hc0 hpos hBΩ
  have hgC : ∀ {T r : ℝ}, T ≤ T₁ → r ≤ R / 2 → ContDiffOn ℝ ∞
      (fun w : ℝ × (E × E) => ((fun τ x η => ((gW a φ1 (τ, (x, η)) : ℝ) : ℂ)) w.1 w.2.1 w.2.2))
      (Ioo (-T) T ×ˢ (ball x0 r ×ˢ annO)) := fun {T r} hT hr => by
    simp only [Prod.mk.eta]
    exact (ofRealCLM.contDiff.comp_contDiffOn hgs).mono (Dom_mono hT hr)
  induction J with
  | zero =>
    obtain ⟨T', hT', hT'T, B', hBs, hB0, hBeq⟩ := transport (Vf := Vf a Ξf)
      (γ := fun τ x η => ((gW a φ1 (τ, (x, η)) : ℝ) : ℂ)) (by positivity : 0 < R / 2)
      le_rfl hPD.T_pos le_rfl hPD.Xs hPD.Zs hPD.X0 hPD.sol hPD.invd (hgC le_rfl le_rfl)
      (f := fun _ _ _ => (0 : ℂ)) contDiffOn_const (b0 := fun _ _ => (1 : ℂ)) contDiffOn_const
    refine ⟨T', R / 2 / 4, fun _ w => B' w.1 w.2.1 w.2.2, hT', hT'T, by positivity, by linarith,
      fun j hj => ?_, fun x hx η hη => hB0 x hx η hη, fun j h1 h2 => by omega,
      fun j hj w hw => ?_⟩
    · exact hBs
    · have hj0 : j = 0 := by omega
      subst hj0
      have := hBeq w.1 hw.1 w.2.1 hw.2.1 w.2.2 hw.2.2
      simp only [srcW, if_pos rfl, add_zero] at this ⊢
      rw [this]
      simp only [Prod.mk.eta, if_true, add_zero]
  | succ J ih =>
    obtain ⟨T, r, B, hT, hTT, hr, hrR, hs, h0, hz, heq⟩ := ih
    have hD := isOpen_Dom x0 T r
    have hLW : ContDiffOn ℝ ∞ (LW a c (B J)) (Dom x0 T r) :=
      LW_contDiffOn hD (hs J le_rfl) ha (Dom_sub_Ω hR hBΩ hrR) hc
    have hpI : ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => (2 * pW φ1 w)⁻¹) (Dom x0 T r) := by
      refine (contDiffOn_const.mul ((pW_smooth hPD).mono (Dom_mono hTT hrR))).inv fun w hw => ?_
      have := pW_pos hPD hc0 hpos hBΩ (Dom_mono hTT hrR hw)
      positivity
    have hfs : ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) =>
        ((fun τ x η => LW a c (B J) (τ, (x, η)) * (((2 * pW φ1 (τ, (x, η)))⁻¹ : ℝ) : ℂ)) w.1 w.2.1 w.2.2))
        (Ioo (-T) T ×ˢ (ball x0 r ×ˢ annO)) := by
      simp only [Prod.mk.eta]
      exact hLW.mul (ofRealCLM.contDiff.comp_contDiffOn hpI)
    obtain ⟨T', hT', hT'T, B', hBs, hB0, hBeq⟩ := transport (Vf := Vf a Ξf)
      (γ := fun τ x η => ((gW a φ1 (τ, (x, η)) : ℝ) : ℂ))
      (f := fun τ x η => LW a c (B J) (τ, (x, η)) * (((2 * pW φ1 (τ, (x, η)))⁻¹ : ℝ) : ℂ))
      hr hrR hT hTT hPD.Xs hPD.Zs
      hPD.X0 hPD.sol hPD.invd (hgC hTT hrR) hfs (b0 := fun _ _ => (0 : ℂ)) contDiffOn_const
    set B2 : ℕ → ℝ × (E × E) → ℂ := fun j => if j = J + 1 then (fun w => B' w.1 w.2.1 w.2.2) else B j
    have hsub : Dom x0 T' (r / 4) ⊆ Dom x0 T r := Dom_mono hT'T (by linarith)
    refine ⟨T', r / 4, B2, hT', hT'T.trans hTT, by positivity, by linarith, fun j hj => ?_,
      fun x hx η hη => ?_, fun j h1 h2 x hx η hη => ?_, fun j hj w hw => ?_⟩
    · by_cases hjJ : j = J + 1
      · simp only [B2, if_pos hjJ]; exact hBs
      · simp only [B2, if_neg hjJ]; exact (hs j (by omega)).mono hsub
    · simp only [B2, if_neg (by omega : (0 : ℕ) ≠ J + 1)]
      exact h0 x (ball_subset_ball (by linarith) hx) η hη
    · by_cases hjJ : j = J + 1
      · simp only [B2, if_pos hjJ]; exact hB0 x hx η hη
      · simp only [B2, if_neg hjJ]; exact hz j h1 (by omega) x (ball_subset_ball (by linarith) hx) η hη
    · by_cases hjJ : j = J + 1
      · subst hjJ
        have := hBeq w.1 hw.1 w.2.1 hw.2.1 w.2.2 hw.2.2
        simp only [B2, if_pos rfl, srcW, if_neg (Nat.succ_ne_zero J), Nat.add_sub_cancel,
          if_neg (Nat.ne_of_lt (Nat.lt_succ_self J))] at this ⊢
        rw [this]
      · have hj' : j ≤ J := by omega
        have := heq j hj' w (hsub hw)
        have hB2j : B2 j = B j := by simp only [B2, if_neg hjJ]
        have hsrc : srcW a c φ1 B2 j w = srcW a c φ1 B j w := by
          unfold srcW
          split_ifs with h
          · rfl
          · simp only [B2, if_neg (by omega : j - 1 ≠ J + 1)]
        rw [hsrc, hB2j]
        exact this

end hier

end InverseProblemsLean.FIO
