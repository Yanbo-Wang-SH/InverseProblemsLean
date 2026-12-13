import InverseProblemsLean.FIO.LopP
import InverseProblemsLean.FIO.Dyadic

/-!
# Classical amplitudes from functions on the unit sphere

`hsym_sphere`: `(1 − χ₀(ξ)) Σⱼ |ξ|^{μⱼ} Hⱼ(p, ξ/|ξ|)` is classical of order `max μⱼ`
(`Hⱼ` smooth for directions in `annO`).
-/

open Set Filter Topology Metric Complex
open scoped ContDiff InnerProductSpace

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- `ξ / |ξ|` -/
noncomputable def nrm (ξ : E) : E := ‖ξ‖⁻¹ • ξ

lemma norm_nrm {ξ : E} (h : ξ ≠ 0) : ‖nrm ξ‖ = 1 := by
  rw [nrm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

lemma nrm_mem_annO {ξ : E} (h : ξ ≠ 0) : nrm ξ ∈ (annO : Set E) := by
  simp only [annO, mem_setOf_eq, norm_nrm h]; norm_num

lemma nrm_smul {t : ℝ} (ht : 0 < t) (ξ : E) : nrm (t • ξ) = nrm ξ := by
  rw [nrm, nrm, norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ ht.ne', mul_one]

lemma nrm_contDiffAt {ξ : E} (h : ξ ≠ 0) : ContDiffAt ℝ ∞ nrm ξ :=
  ((contDiffAt_norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul contDiffAt_id

/-- **classical amplitudes from the sphere** -/
theorem hsym_sphere {U : Set P} (hU : IsOpen U) {ι : Type} (s : Finset ι) (μj : ι → ℝ) {μ : ℝ}
    (hμ : ∀ j ∈ s, μj j ≤ μ) (Hs : ι → P × E → ℂ)
    (hHs : ∀ j ∈ s, ContDiffOn ℝ ∞ (Hs j) (U ×ˢ annO)) :
    HSym U μ (fun p ξ => ((1 - chi0 ξ : ℝ) : ℂ) *
      ∑ j ∈ s, ((‖ξ‖ ^ μj j : ℝ) : ℂ) * Hs j (p, nrm ξ)) := by
  have hUA : IsOpen (U ×ˢ (annO : Set E)) := hU.prod isOpen_annO
  have hHat : ∀ j ∈ s, ∀ q : P × E, q.1 ∈ U → q.2 ≠ 0 →
      ContDiffAt ℝ ∞ (fun q : P × E => Hs j (q.1, nrm q.2)) q := fun j hj q hq hq0 =>
    ((hHs j hj).contDiffAt (hUA.mem_nhds (show (q.1, nrm q.2) ∈ U ×ˢ annO from ⟨hq, nrm_mem_annO hq0⟩))).comp q
      (contDiffAt_fst.prodMk ((nrm_contDiffAt hq0).comp q contDiffAt_snd))
  refine ⟨?_, ?_, ι, s, μj, fun j q => ((‖q.2‖ ^ μj j : ℝ) : ℂ) * Hs j (q.1, nrm q.2), 4,
    by norm_num, hμ, ?_, ?_⟩
  · intro q hq
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_ge ‖q.2‖ 1 with h1 | h1
    · have hopen : IsOpen {q : P × E | ‖q.2‖ < 1} := isOpen_lt (by fun_prop) continuous_const
      have hev : (fun q : P × E => ((1 - chi0 q.2 : ℝ) : ℂ) *
          ∑ j ∈ s, ((‖q.2‖ ^ μj j : ℝ) : ℂ) * Hs j (q.1, nrm q.2)) =ᶠ[𝓝 q] fun _ => 0 :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds h1) fun q' hq' => by
          simp [chi0_one (le_of_lt hq')]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hq0 : q.2 ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
      have hc : ContDiffAt ℝ ∞ (fun q : P × E => ((1 - chi0 q.2 : ℝ) : ℂ)) q :=
        ofRealCLM.contDiff.contDiffAt.comp q
          ((contDiffAt_const.sub (chi0_contDiff.contDiffAt)).comp q contDiffAt_snd)
      refine hc.mul (ContDiffAt.sum fun j hj => ?_)
      have hn : ContDiffAt ℝ ∞ (fun q : P × E => ‖q.2‖ ^ μj j) q :=
        ((contDiffAt_norm ℝ hq0).comp q contDiffAt_snd).rpow_const_of_ne (norm_ne_zero_iff.2 hq0)
      exact (ofRealCLM.contDiff.contDiffAt.comp q hn).mul (hHat j hj q hq.1 hq0)
  · intro p hp ξ hξ
    simp [chi0_one hξ.le]
  · intro j hj
    intro q hq
    have hq0 : q.2 ≠ 0 := Ann_ne hq.2
    refine ContDiffAt.contDiffWithinAt ?_
    have hn : ContDiffAt ℝ ∞ (fun q : P × E => ‖q.2‖ ^ μj j) q :=
      ((contDiffAt_norm ℝ hq0).comp q contDiffAt_snd).rpow_const_of_ne (norm_ne_zero_iff.2 hq0)
    exact (ofRealCLM.contDiff.contDiffAt.comp q hn).mul (hHat j hj q hq.1 hq0)
  · intro p hp t ht η hη
    have ht0 : 0 < t := by linarith
    have hn : ‖t • η‖ = t * ‖η‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have hχ : chi0 (t • η) = 0 := chi0_zero (by rw [hn]; nlinarith [hη.1])
    rw [hχ, nrm_smul ht0]
    simp only [sub_zero, Complex.ofReal_one, one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hn, Real.mul_rpow ht0.le (norm_nonneg _)]
    push_cast; ring

end InverseProblemsLean.FIO
