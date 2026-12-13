import InverseProblemsLean.FIO.Invert

/-!
# Setting up the phase: the near-identity property of `z ↦ X(τ, z, η)`

From the Hamilton flow `G` of `ham_flow`: `X((τ, η), z) = (G τ (z, η))₁`.  For `|τ| ≤ T'` small,
`z ↦ X((τ,η), z)` is `½`-close to the identity on `B̄(x₀, R)` (`phase_nearId`).
-/

open Set Filter Topology Metric
open scoped ContDiff InnerProductSpace

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- the closed annulus `1/4 ≤ |η| ≤ 4` -/
def annA : Set E := {η | 1 / 4 ≤ ‖η‖ ∧ ‖η‖ ≤ 4}

lemma isCompact_annA : IsCompact (annA : Set E) :=
  (isCompact_closedBall (0 : E) 4).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun η h => by rw [mem_closedBall, dist_zero_right]; exact h.2)

/-- the first component of the flow, as a map of `((τ, η), z)` -/
def Xm (G : ℝ → E × E → E × E) (ρ : ℝ × E) (z : E) : E := (G ρ.1 (z, ρ.2)).1

lemma Xm_contDiffOn {G : ℝ → E × E → E × E}
    (hG : ∀ k : ℕ, ContDiffOn ℝ k (fun x : ℝ × (E × E) => G x.1 x.2) (Ioo (-1) 1 ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun w : (ℝ × E) × E => Xm G w.1 w.2) ((Ioo (-1) 1 ×ˢ univ) ×ˢ univ) := by
  have hGi : ContDiffOn ℝ ∞ (fun x : ℝ × (E × E) => G x.1 x.2) (Ioo (-1) 1 ×ˢ univ) :=
    contDiffOn_infty.2 hG
  have hm : ContDiff ℝ ∞ (fun w : (ℝ × E) × E => ((w.1.1, (w.2, w.1.2)) : ℝ × (E × E))) := by fun_prop
  have hmaps : MapsTo (fun w : (ℝ × E) × E => ((w.1.1, (w.2, w.1.2)) : ℝ × (E × E)))
      ((Ioo (-1) 1 ×ˢ univ) ×ˢ univ) (Ioo (-1) 1 ×ˢ univ) := by
    rintro ⟨⟨τ, η⟩, z⟩ ⟨⟨hτ, -⟩, -⟩
    exact ⟨hτ, mem_univ _⟩
  exact contDiff_fst.comp_contDiffOn (hGi.comp hm.contDiffOn hmaps)

lemma fderiv_Xm_eq {G : ℝ → E × E → E × E}
    (hG : ∀ k : ℕ, ContDiffOn ℝ k (fun x : ℝ × (E × E) => G x.1 x.2) (Ioo (-1) 1 ×ˢ univ))
    {ρ : ℝ × E} (hρ : ρ.1 ∈ Ioo (-1 : ℝ) 1) (z : E) :
    fderiv ℝ (Xm G ρ) z =
      (fderiv ℝ (fun w : (ℝ × E) × E => Xm G w.1 w.2) (ρ, z)).comp (ContinuousLinearMap.inr ℝ (ℝ × E) E) := by
  have hO : IsOpen ((Ioo (-1 : ℝ) 1 ×ˢ (univ : Set E)) ×ˢ (univ : Set E)) :=
    (isOpen_Ioo.prod isOpen_univ).prod isOpen_univ
  have hd : DifferentiableAt ℝ (fun w : (ℝ × E) × E => Xm G w.1 w.2) (ρ, z) :=
    ((Xm_contDiffOn hG).contDiffAt (hO.mem_nhds ⟨⟨hρ, mem_univ _⟩, mem_univ _⟩)).differentiableAt (by simp)
  have hi : HasFDerivAt (fun z' : E => ((ρ, z') : (ℝ × E) × E)) (ContinuousLinearMap.inr ℝ (ℝ × E) E) z :=
    (hasFDerivAt_const ρ z).prodMk (hasFDerivAt_id z)
  exact (hd.hasFDerivAt.comp z hi).fderiv

lemma Xm_zero {G : ℝ → E × E → E × E} (hG0 : ∀ q, G 0 q = q) (η z : E) : Xm G (0, η) z = z := by
  simp [Xm, hG0]

/-- **the near-identity property for small times** -/
theorem phase_nearId {G : ℝ → E × E → E × E} (hG0 : ∀ q, G 0 q = q)
    (hG : ∀ k : ℕ, ContDiffOn ℝ k (fun x : ℝ × (E × E) => G x.1 x.2) (Ioo (-1) 1 ×ˢ univ))
    (x0 : E) {R : ℝ} (hR : 0 < R) :
    ∃ T' : ℝ, 0 < T' ∧ T' < 1 ∧ NearId (Xm G) (Icc (-T') T' ×ˢ annA) x0 R ∧
      ∀ ρ ∈ Icc (-T') T' ×ˢ (annA : Set E), ∀ z ∈ closedBall x0 R,
        ‖fderiv ℝ (Xm G ρ) z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
  set uX : (ℝ × E) × E → E := fun w => Xm G w.1 w.2
  set O : Set ((ℝ × E) × E) := (Ioo (-1) 1 ×ˢ univ) ×ˢ univ
  have hO : IsOpen O := (isOpen_Ioo.prod isOpen_univ).prod isOpen_univ
  have hX := Xm_contDiffOn hG
  have hfc : ContinuousOn (fderiv ℝ uX) O := hX.continuousOn_fderiv_of_isOpen hO (by simp)
  set K : Set (E × E) := annA ×ˢ closedBall x0 R
  have hK : IsCompact K := isCompact_annA.prod (isCompact_closedBall x0 R)
  set Pr : ℝ → E × E → Prop := fun τ q =>
    ‖(fderiv ℝ uX ((τ, q.1), q.2)).comp (ContinuousLinearMap.inr ℝ (ℝ × E) E) -
      ContinuousLinearMap.id ℝ E‖ < 1 / 2 ∧ ‖Xm G (τ, q.1) q.2 - q.2‖ < R / 2
  have hloc : ∀ q ∈ K, ∀ᶠ w : ℝ × (E × E) in 𝓝 ((0 : ℝ), q), Pr w.1 w.2 := by
    intro q _
    have hmem : (((0 : ℝ), q.1), q.2) ∈ O := ⟨⟨by norm_num, mem_univ _⟩, mem_univ _⟩
    have hm : Continuous fun w : ℝ × (E × E) => (((w.1, w.2.1), w.2.2) : (ℝ × E) × E) := by fun_prop
    have hc1 : ContinuousAt (fun w : ℝ × (E × E) =>
        ‖(fderiv ℝ uX ((w.1, w.2.1), w.2.2)).comp (ContinuousLinearMap.inr ℝ (ℝ × E) E) -
          ContinuousLinearMap.id ℝ E‖) ((0 : ℝ), q) := by
      have h1 : ContinuousAt (fderiv ℝ uX) (((0 : ℝ), q.1), q.2) := hfc.continuousAt (hO.mem_nhds hmem)
      have h2 := h1.comp (x := ((0 : ℝ), q)) hm.continuousAt
      exact ((ContinuousLinearMap.compL ℝ E ((ℝ × E) × E) E).flip
        (ContinuousLinearMap.inr ℝ (ℝ × E) E)).continuous.continuousAt.comp h2 |>.sub
        continuousAt_const |>.norm
    have hc2 : ContinuousAt (fun w : ℝ × (E × E) => ‖Xm G (w.1, w.2.1) w.2.2 - w.2.2‖) ((0 : ℝ), q) := by
      have h1 : ContinuousAt uX (((0 : ℝ), q.1), q.2) := (hX.continuousOn.continuousAt (hO.mem_nhds hmem))
      exact ((h1.comp (x := ((0 : ℝ), q)) hm.continuousAt).sub
        (continuous_snd.comp continuous_snd).continuousAt).norm
    have hv1 : ‖(fderiv ℝ uX (((0 : ℝ), q.1), q.2)).comp (ContinuousLinearMap.inr ℝ (ℝ × E) E) -
        ContinuousLinearMap.id ℝ E‖ = 0 := by
      rw [← fderiv_Xm_eq hG (ρ := ((0 : ℝ), q.1)) (by norm_num) q.2]
      have : Xm G ((0 : ℝ), q.1) = id := funext fun z => Xm_zero hG0 q.1 z
      rw [this, fderiv_id, sub_self, norm_zero]
    have hv2 : ‖Xm G ((0 : ℝ), q.1) q.2 - q.2‖ = 0 := by rw [Xm_zero hG0, sub_self, norm_zero]
    have e1 := hc1.eventually (gt_mem_nhds (a := (1 : ℝ) / 2) (by simp only; rw [hv1]; norm_num))
    have e2 := hc2.eventually (gt_mem_nhds (a := R / 2) (by simp only; rw [hv2]; positivity))
    filter_upwards [e1, e2] with w h1 h2 using ⟨h1, h2⟩
  have htube := hK.eventually_forall_of_forall_eventually hloc
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 htube
  set T' := min (1 / 2) (ε / 2)
  have hT' : 0 < T' := lt_min (by norm_num) (by positivity)
  have hT'1 : T' < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hPr : ∀ τ ∈ Icc (-T') T', ∀ q ∈ K, Pr τ q := fun τ hτ q hq => by
    refine hεP ?_ q hq
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hτ.1, hτ.2, min_le_right (1 / 2 : ℝ) (ε / 2)]
  have hτO : ∀ τ ∈ Icc (-T') T', τ ∈ Ioo (-1 : ℝ) 1 := fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hD : ∀ ρ ∈ Icc (-T') T' ×ˢ (annA : Set E), ∀ z ∈ closedBall x0 R,
      ‖fderiv ℝ (Xm G ρ) z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
    intro ρ hρ z hz
    rw [fderiv_Xm_eq hG (hτO ρ.1 hρ.1) z]
    exact (hPr ρ.1 hρ.1 (ρ.2, z) ⟨hρ.2, hz⟩).1.le
  refine ⟨T', hT', hT'1, ⟨hR, isCompact_Icc.prod isCompact_annA, ?_, ?_, ?_⟩, hD⟩
  · refine hX.continuousOn.mono fun w hw => ⟨⟨hτO _ hw.1.1, mem_univ _⟩, mem_univ _⟩
  · intro ρ hρ
    refine lip_of_fderiv (convex_closedBall x0 R) (fun z _ => ?_) (hD ρ hρ)
    have hd : DifferentiableAt ℝ uX (ρ, z) :=
      ((hX.contDiffAt (hO.mem_nhds ⟨⟨hτO _ hρ.1, mem_univ _⟩, mem_univ _⟩)).differentiableAt (by simp))
    have hi : HasFDerivAt (fun z' : E => ((ρ, z') : (ℝ × E) × E)) (ContinuousLinearMap.inr ℝ (ℝ × E) E) z :=
      (hasFDerivAt_const ρ z).prodMk (hasFDerivAt_id z)
    exact (hd.hasFDerivAt.comp z hi).differentiableAt
  · intro ρ hρ z hz
    exact (hPr ρ.1 hρ.1 (ρ.2, z) ⟨hρ.2, hz⟩).2.le

end InverseProblemsLean.FIO
