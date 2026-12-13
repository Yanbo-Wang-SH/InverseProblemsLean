import InverseProblemsLean.FIO.PhaseSetup

/-!
# The conserved pairing along the cut-off Hamilton flow

`flow_invariant`: for trajectories staying where the cut-off field equals the Hamilton field,
`⟨Ξ(τ), (D_q G(τ) (w, 0))ₓ⟩ = ⟨η, w⟩`.
-/

open Set Filter Topology Metric
open scoped ContDiff InnerProductSpace

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem flow_invariant {p : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hp : ContDiffOn ℝ ∞ p U)
    (hh : Homog1 p U) {Vc : E × E → E × E} (hVc : ContDiff ℝ ∞ Vc) {U1 : Set (E × E)}
    (hU1U : U1 ⊆ U) (hVeq : ∀ q ∈ U1, Vc =ᶠ[𝓝 q] hamV p) {G : ℝ → E × E → E × E}
    (hG0 : ∀ q, G 0 q = q)
    (hGs : ∀ k : ℕ, ContDiffOn ℝ k (fun x : ℝ × (E × E) => G x.1 x.2) (Ioo (-1) 1 ×ˢ univ))
    (hGd : ∀ q, ∀ τ ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun τ => G τ q) (Vc (G τ q)) τ)
    {T : ℝ} (hT1 : T < 1) {q : E × E} (hstay : ∀ τ ∈ Icc (-T) T, G τ q ∈ U1)
    {τ : ℝ} (hτ : τ ∈ Icc (-T) T) (w : E) :
    ⟪(G τ q).2, (fderiv ℝ (G τ) q (w, 0)).1⟫_ℝ = ⟪q.2, w⟫_ℝ := by
  set f : ℝ → ℝ := fun s => ⟪(G s q).2, (fderiv ℝ (G s) q (w, 0)).1⟫_ℝ
  have hp2 : ContDiffOn ℝ 2 p U := hp.of_le (by simp)
  have hT0 : 0 ≤ T := by linarith [hτ.1, hτ.2]
  have hder : ∀ s ∈ Icc (-T) T, HasDerivAt f 0 s := by
    intro s hs
    have hsO : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hU1 := hstay s hs
    have hev := hVeq _ hU1
    have hG : HasDerivAt (fun s => G s q) (hamV p (G s q)) s := by
      rw [← hev.self_of_nhds]; exact hGd q s hsO
    have hJ := flow_var hVc hGs hGd q hsO
    rw [hev.fderiv_eq] at hJ
    exact ham_invariant hU hp2 hh (hU1U hU1) hG hJ (w, 0)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun _ => (0 : ℝ))
    (C := 0) (x := 0) (y := τ) (fun s hs => (hder s hs).hasDerivWithinAt) (fun _ _ => by simp)
    (convex_Icc (-T) T) ⟨by linarith, hT0⟩ hτ
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmv
  rw [show ⟪(G τ q).2, (fderiv ℝ (G τ) q (w, 0)).1⟫_ℝ = f τ from rfl, hmv]
  simp only [f]
  have : G 0 = id := funext hG0
  rw [this, fderiv_id]
  simp
end InverseProblemsLean.FIO
