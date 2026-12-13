import InverseProblemsLean.FIO.Phase

/-!
# The principal symbol `p(x, ξ) = √⟨a(x)ξ, ξ⟩`

For `a` smooth on an open `Ω` with `⟨a(x)ξ, ξ⟩ ≥ c|ξ|²`: `p` is smooth on `Ω × (E ∖ 0)` and
homogeneous of degree one in `ξ` (`psym_contDiffOn`, `psym_homog`).
-/

open Set Filter Topology Metric
open scoped ContDiff InnerProductSpace

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `p(x, ξ) = √⟨a(x)ξ, ξ⟩` -/
noncomputable def psym (a : E → E →L[ℝ] E) (q : E × E) : ℝ := Real.sqrt ⟪a q.1 q.2, q.2⟫_ℝ

/-- the cone `Ω × (E ∖ 0)` -/
def cone (Ω : Set E) : Set (E × E) := Ω ×ˢ {ξ | ξ ≠ 0}

lemma isOpen_cone {Ω : Set E} (hΩ : IsOpen Ω) : IsOpen (cone Ω) :=
  hΩ.prod isOpen_ne

lemma psym_contDiffOn {a : E → E →L[ℝ] E} {Ω : Set E} (hΩ : IsOpen Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    {c : ℝ} (hc : 0 < c) (hpos : ∀ x ∈ Ω, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ) :
    ContDiffOn ℝ ∞ (psym a) (cone Ω) := by
  intro q hq
  have hq1 : q.1 ∈ Ω := hq.1
  have hq2 : q.2 ≠ 0 := hq.2
  have hval : ⟪a q.1 q.2, q.2⟫_ℝ ≠ 0 := by
    have := hpos q.1 hq1 q.2
    have : 0 < c * ‖q.2‖ ^ 2 := by have := norm_pos_iff.2 hq2; positivity
    linarith
  have hin : ContDiffAt ℝ ∞ (fun q : E × E => ⟪a q.1 q.2, q.2⟫_ℝ) q := by
    have h1 : ContDiffAt ℝ ∞ (fun q : E × E => a q.1) q :=
      (ha.contDiffAt (hΩ.mem_nhds hq1)).comp q contDiffAt_fst
    exact (h1.clm_apply contDiffAt_snd).inner ℝ contDiffAt_snd
  exact ((Real.contDiffAt_sqrt hval).comp q hin).contDiffWithinAt

lemma psym_homog (a : E → E →L[ℝ] E) (Ω : Set E) : Homog1 (psym a) (cone Ω) := by
  intro q hq s hs
  refine ⟨⟨hq.1, smul_ne_zero hs.ne' hq.2⟩, ?_⟩
  simp only [psym, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [show s * (s * ⟪a q.1 q.2, q.2⟫_ℝ) = s ^ 2 * ⟪a q.1 q.2, q.2⟫_ℝ by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]

lemma annA_sub (Ω : Set E) {x0 : E} {R : ℝ} (hΩ : closedBall x0 R ⊆ Ω) :
    closedBall x0 R ×ˢ annA ⊆ cone Ω := fun q hq =>
  ⟨hΩ hq.1, fun h => by have := hq.2.1; rw [h, norm_zero] at this; norm_num at this⟩

/-- **the phase for `p = √⟨a ξ, ξ⟩`** -/
theorem phase_psym {a : E → E →L[ℝ] E} {Ω : Set E} (hΩ : IsOpen Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    {c : ℝ} (hc : 0 < c) (hpos : ∀ x ∈ Ω, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ)
    {x0 : E} {R : ℝ} (hR : 0 < R) (hBΩ : closedBall x0 R ⊆ Ω) :
    ∃ (T₁ : ℝ) (φ1 : ℝ → E → E → ℝ) (Ξf : ℝ → E → E → E), 0 < T₁ ∧
      ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => φ1 w.1 w.2.1 w.2.2)
        (Ioo (-T₁) T₁ ×ˢ (ball x0 (R / 2) ×ˢ annO)) ∧
      (∀ x ∈ ball x0 (R / 2), ∀ η ∈ (annO : Set E), φ1 0 x η = ⟪x, η⟫_ℝ) ∧
      (∀ τ ∈ Ioo (-T₁) T₁, ∀ x ∈ ball x0 (R / 2), ∀ η ∈ (annO : Set E),
        Ξf τ x η ≠ 0 ∧ HasFDerivAt (fun x => φ1 τ x η) (innerSL ℝ (Ξf τ x η)) x ∧
        HasDerivAt (fun τ => φ1 τ x η) (-Real.sqrt ⟪a x (Ξf τ x η), Ξf τ x η⟫_ℝ) τ) := by
  obtain ⟨T₁, φ1, Ξf, hT, hs, h0, hpt⟩ := phase_exists (isOpen_cone hΩ) (psym_contDiffOn hΩ ha hc hpos)
    (psym_homog a Ω) hR (annA_sub Ω hBΩ)
  exact ⟨T₁, φ1, Ξf, hT, hs, h0, fun τ hτ x hx η hη => by
    obtain ⟨hU, hg, hd⟩ := hpt τ hτ x hx η hη
    exact ⟨hU.2, hg, hd⟩⟩

end InverseProblemsLean.FIO
