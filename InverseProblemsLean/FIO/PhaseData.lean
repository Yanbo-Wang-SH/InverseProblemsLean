import InverseProblemsLean.FIO.PsymV

/-!
# The phase data for `P = −div(a∇·) + c` in one structure

`PhaseData`: the phase `φ₁`, `Ξ = ∇ₓφ₁`, the characteristics `X`, `Z` on
`(−T₁, T₁) × B(x₀, R/2) × annO` with all properties used later; `phaseData_exists`.
-/

open Set Filter Topology Metric
open scoped ContDiff InnerProductSpace

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- the domain `(−T, T) × B(x₀, r) × annO` -/
def Dom (x0 : E) (T r : ℝ) : Set (ℝ × (E × E)) := Ioo (-T) T ×ˢ (ball x0 r ×ˢ annO)

lemma isOpen_Dom (x0 : E) (T r : ℝ) : IsOpen (Dom x0 T r) :=
  isOpen_Ioo.prod (isOpen_ball.prod isOpen_annO)

lemma Dom_mono {x0 : E} {T T' r r' : ℝ} (hT : T' ≤ T) (hr : r' ≤ r) : Dom x0 T' r' ⊆ Dom x0 T r :=
  fun w hw => ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, ball_subset_ball hr hw.2.1, hw.2.2⟩

structure PhaseData (a : E → E →L[ℝ] E) (x0 : E) (R T₁ : ℝ) (φ1 : ℝ → E → E → ℝ)
    (Ξf Xc Zc : ℝ → E → E → E) : Prop where
  T_pos : 0 < T₁
  smooth : ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => φ1 w.1 w.2.1 w.2.2) (Dom x0 T₁ (R / 2))
  init : ∀ x ∈ ball x0 (R / 2), ∀ η ∈ (annO : Set E), φ1 0 x η = ⟪x, η⟫_ℝ
  pt : ∀ τ ∈ Ioo (-T₁) T₁, ∀ x ∈ ball x0 (R / 2), ∀ η ∈ (annO : Set E),
    Ξf τ x η ≠ 0 ∧ HasFDerivAt (fun x => φ1 τ x η) (innerSL ℝ (Ξf τ x η)) x ∧
    HasDerivAt (fun τ => φ1 τ x η) (-Real.sqrt ⟪a x (Ξf τ x η), Ξf τ x η⟫_ℝ) τ
  Xs : ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => Xc w.1 w.2.1 w.2.2) (Ioo (-1) 1 ×ˢ univ)
  Zs : ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => Zc w.1 w.2.1 w.2.2) (Dom x0 T₁ (R / 2))
  X0 : ∀ z η, Xc 0 z η = z
  sol : ∀ τ ∈ Ioo (-T₁) T₁, ∀ x ∈ ball x0 (R / 2), ∀ η ∈ (annO : Set E),
    Zc τ x η ∈ ball x0 R ∧ Xc τ (Zc τ x η) η = x
  invd : ∀ τ ∈ Ioo (-T₁) T₁, ∀ η ∈ (annO : Set E), ∀ z ∈ closedBall x0 R, Xc τ z η ∈ ball x0 (R / 2) →
    Zc τ (Xc τ z η) η = z ∧
    HasDerivAt (fun s => Xc s z η) (hamV (psym a) (Xc τ z η, Ξf τ (Xc τ z η) η)).1 τ

theorem phaseData_exists {a : E → E →L[ℝ] E} {Ω : Set E} (hΩ : IsOpen Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    {c0 : ℝ} (hc0 : 0 < c0) (hpos : ∀ x ∈ Ω, ∀ ξ, c0 * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ)
    {x0 : E} {R : ℝ} (hR : 0 < R) (hBΩ : closedBall x0 R ⊆ Ω) :
    ∃ T₁ φ1 Ξf Xc Zc, PhaseData a x0 R T₁ φ1 Ξf Xc Zc := by
  obtain ⟨T₁, φ1, Ξf, Xc, Zc, hT, hs, hXs, hZs, hX0, hsol, hinvd, h0, hpt⟩ :=
    phase_full (isOpen_cone hΩ) (psym_contDiffOn hΩ ha hc0 hpos) (psym_homog a Ω) hR (annA_sub Ω hBΩ)
  exact ⟨T₁, φ1, Ξf, Xc, Zc, hT, hs, h0, fun τ hτ x hx η hη => by
    obtain ⟨hU, hg, hd⟩ := hpt τ hτ x hx η hη
    exact ⟨hU.2, hg, hd⟩, hXs, hZs, hX0, hsol, hinvd⟩

end InverseProblemsLean.FIO
