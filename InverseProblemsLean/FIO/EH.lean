import InverseProblemsLean.FIO.HSym

/-!
# Oscillatory amplitudes `e^{iΦ} a`

`EH U Φ μ F`: `F(p, ξ) = e^{iΦ(p,ξ)} a(p, ξ)` on `U` with `a ∈ HSym U μ`, for a phase `Φ` smooth on
`U × (E ∖ 0)` and homogeneous of degree one in `ξ`.  Closed under sums, smooth multipliers and
directional `p`-derivatives (order `+1`, `EH.dP`).
-/

open Set Filter Topology Metric Complex
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `F = e^{iΦ} a` with `a` classical of order `μ` -/
def EH (U : Set P) (Φ : P × E → ℝ) (μ : ℝ) (F : P → E → ℂ) : Prop :=
  ∃ a : P → E → ℂ, HSym U μ a ∧ ∀ p ∈ U, ∀ ξ, F p ξ = cexp (I * Φ (p, ξ)) * a p ξ

/-- the partial derivative `∂_v Φ` -/
noncomputable def dPhi (Φ : P × E → ℝ) (v : P → P) (q : P × E) : ℝ := fderiv ℝ Φ q (v q.1, 0)

namespace EH

variable {U : Set P} {Φ : P × E → ℝ} {μ : ℝ} {F G : P → E → ℂ}

lemma mono (h : EH U Φ μ F) {ν : ℝ} (hμ : μ ≤ ν) : EH U Φ ν F := by
  obtain ⟨a, ha, hF⟩ := h; exact ⟨a, ha.mono hμ, hF⟩

lemma add (hF : EH U Φ μ F) (hG : EH U Φ μ G) : EH U Φ μ (fun p ξ => F p ξ + G p ξ) := by
  obtain ⟨a, ha, hFa⟩ := hF; obtain ⟨b, hb, hGb⟩ := hG
  exact ⟨_, ha.add hb, fun p hp ξ => by simp only; rw [hFa p hp ξ, hGb p hp ξ]; ring⟩

lemma neg (hF : EH U Φ μ F) : EH U Φ μ (fun p ξ => -F p ξ) := by
  obtain ⟨a, ha, hFa⟩ := hF
  exact ⟨_, ha.cmul (c := fun _ => (-1 : ℂ)) contDiffOn_const, fun p hp ξ => by simp only; rw [hFa p hp ξ]; ring⟩

lemma cmul {c : P → ℂ} (hc : ContDiffOn ℝ ∞ c U) (hF : EH U Φ μ F) :
    EH U Φ μ (fun p ξ => c p * F p ξ) := by
  obtain ⟨a, ha, hFa⟩ := hF
  exact ⟨_, ha.cmul hc, fun p hp ξ => by simp only; rw [hFa p hp ξ]; ring⟩

lemma zero : EH U Φ μ (fun (_ : P) (_ : E) => (0 : ℂ)) :=
  ⟨_, HSym.zero, fun _ _ _ => by simp⟩

lemma sum {ι : Type*} (s : Finset ι) {f : ι → P → E → ℂ} (hf : ∀ i ∈ s, EH U Φ μ (f i)) :
    EH U Φ μ (fun p ξ => ∑ i ∈ s, f i p ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : EH U Φ μ _)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- **directional derivatives in the parameter** -/
lemma dP (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ (U ×ˢ {ξ : E | ξ ≠ 0}))
    (hhom : ∀ p ∈ U, ∀ t : ℝ, 0 < t → ∀ ξ : E, ξ ≠ 0 → Φ (p, t • ξ) = t * Φ (p, ξ))
    (hF : EH U Φ μ F) {v : P → P} (hv : ContDiffOn ℝ ∞ v U) :
    EH U Φ (μ + 1) (fun p ξ => fderiv ℝ (fun p' => F p' ξ) p (v p)) := by
  obtain ⟨a, ha, hFa⟩ := hF
  have hne : IsOpen (U ×ˢ {ξ : E | ξ ≠ 0}) := hU.prod isOpen_ne
  -- the derivative of the phase
  set Gc : P × E → ℂ := fun q => I * (dPhi Φ v q : ℂ) with hGc
  have hGs : ContDiffOn ℝ ∞ Gc (U ×ˢ {ξ : E | ξ ≠ 0}) := by
    have h1 : ContDiffOn ℝ ∞ (dPhi Φ v) (U ×ˢ {ξ : E | ξ ≠ 0}) :=
      (hΦ.fderiv_of_isOpen hne (by simp)).clm_apply ((cd_fst hv).prodMk contDiffOn_const)
    exact contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn h1)
  have hΦd : ∀ p ∈ U, ∀ ξ : E, ξ ≠ 0 → DifferentiableAt ℝ Φ (p, ξ) := fun p hp ξ hξ =>
    (hΦ.contDiffAt (hne.mem_nhds ⟨hp, hξ⟩)).differentiableAt (by simp)
  have hpart : ∀ p ∈ U, ∀ ξ : E, ξ ≠ 0 →
      fderiv ℝ (fun p' => Φ (p', ξ)) p (v p) = dPhi Φ v (p, ξ) := fun p hp ξ hξ =>
    HSym.fderiv_partial (hΦd p hp ξ hξ) _
  have hGhom : ∀ p ∈ U, ∀ t : ℝ, 0 < t → ∀ η : E, η ≠ 0 → Gc (p, t • η) = t * Gc (p, η) := by
    intro p hp t ht η hη
    have htη : t • η ≠ 0 := smul_ne_zero ht.ne' hη
    have hev : (fun p' => Φ (p', t • η)) =ᶠ[𝓝 p] fun p' => t * Φ (p', η) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hp) fun p' hp' => hhom p' hp' t ht η hη
    have hd : DifferentiableAt ℝ (fun p' => Φ (p', η)) p :=
      (hΦd p hp η hη).comp p ((differentiableAt_id).prodMk (differentiableAt_const η))
    have h1 : dPhi Φ v (p, t • η) = t * dPhi Φ v (p, η) := by
      rw [← hpart p hp _ htη, ← hpart p hp _ hη, hev.fderiv_eq, fderiv_const_mul hd]
      rfl
    simp only [hGc, h1]; push_cast; ring
  refine ⟨fun p ξ => Gc (p, ξ) * a p ξ + fderiv ℝ (fun p' => a p' ξ) p (v p),
    (ha.hom1 hU hGs hGhom).add ((ha.dP hU hv).mono (by linarith)), fun p hp ξ => ?_⟩
  have hUE : IsOpen (U ×ˢ (univ : Set E)) := hU.prod isOpen_univ
  have had : DifferentiableAt ℝ (fun p' => a p' ξ) p := by
    have h0 : DifferentiableAt ℝ (fun q : P × E => a q.1 q.2) (p, ξ) :=
      (ha.smooth.contDiffAt (hUE.mem_nhds (show (p, ξ) ∈ U ×ˢ univ from ⟨hp, mem_univ ξ⟩))).differentiableAt
        (by simp)
    have h1 : DifferentiableAt ℝ (fun p' : P => ((p', ξ) : P × E)) p :=
      (differentiableAt_id).prodMk (differentiableAt_const ξ)
    have := h0.comp p h1
    exact this
  have hev : (fun p' => F p' ξ) =ᶠ[𝓝 p] fun p' => cexp (I * Φ (p', ξ)) * a p' ξ :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hp) fun p' hp' => hFa p' hp' ξ
  simp only
  rw [hev.fderiv_eq]
  rcases lt_or_ge ‖ξ‖ 1 with h1 | h1
  · have hev0 : (fun p' => cexp (I * Φ (p', ξ)) * a p' ξ) =ᶠ[𝓝 p] fun _ => 0 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hp) fun p' hp' => by simp [ha.vanish p' hp' ξ h1]
    have hev1 : (fun p' => a p' ξ) =ᶠ[𝓝 p] fun _ => 0 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hp) fun p' hp' => ha.vanish p' hp' ξ h1
    rw [hev0.fderiv_eq, hev1.fderiv_eq, ha.vanish p hp ξ h1]; simp
  · have hξ : ξ ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
    have hd : DifferentiableAt ℝ (fun p' => Φ (p', ξ)) p :=
      (hΦd p hp ξ hξ).comp p ((differentiableAt_id).prodMk (differentiableAt_const ξ))
    have he : HasFDerivAt (fun p' => cexp (I * Φ (p', ξ)))
        (cexp (I * Φ (p, ξ)) • (I • (ofRealCLM.comp (fderiv ℝ (fun p' => Φ (p', ξ)) p)))) p := by
      have h2 : HasFDerivAt (fun p' => ((Φ (p', ξ) : ℝ) : ℂ)) (ofRealCLM.comp (fderiv ℝ (fun p' => Φ (p', ξ)) p)) p :=
        ofRealCLM.hasFDerivAt.comp p hd.hasFDerivAt
      exact (h2.const_mul I).cexp
    rw [(he.fun_mul had.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ofRealCLM_apply]
    rw [hpart p hp ξ hξ]
    simp only [hGc]; ring

end EH

end InverseProblemsLean.FIO
