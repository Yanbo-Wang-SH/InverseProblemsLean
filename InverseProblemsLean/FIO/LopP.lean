import InverseProblemsLean.FIO.EH
import InverseProblemsLean.FIO.WKBL

/-!
# The wave operator in the parameter `p = (τ, x)`

`Dv v F p ξ = ∂_{v(p)} F(·, ξ)(p)`; `PcP = −Σᵢ D_{eᵢ} D_{a eᵢ} + c`, `LopP = D_τ² + PcP`.
`LopP_slice`/`PcP_slice`: they are `Lop`/`Pc` of the slices; `EH.LopP`, `EH.PcP`: order `+2`.
-/

open Set Filter Topology Metric Complex
open scoped ContDiff InnerProductSpace

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- directional derivative in `p` -/
noncomputable def Dv (v : ℝ × E → ℝ × E) (F : ℝ × E → E → ℂ) (p : ℝ × E) (ξ : E) : ℂ :=
  fderiv ℝ (fun p' => F p' ξ) p (v p)

/-- `P = −div(a∇·) + c` acting in `x` -/
noncomputable def PcP (A : E → E →L[ℝ] E) (c : E → ℝ) (F : ℝ × E → E → ℂ) (p : ℝ × E) (ξ : E) : ℂ :=
  -∑ i, Dv (fun _ => ((0 : ℝ), PDE.bas E i)) (Dv (fun p => ((0 : ℝ), A p.2 (PDE.bas E i))) F) p ξ +
    (c p.2 : ℂ) * F p ξ

/-- `∂_τ² + P` -/
noncomputable def LopP (A : E → E →L[ℝ] E) (c : E → ℝ) (F : ℝ × E → E → ℂ) (p : ℝ × E) (ξ : E) : ℂ :=
  Dv (fun _ => ((1 : ℝ), (0 : E))) (Dv (fun _ => ((1 : ℝ), (0 : E))) F) p ξ + PcP A c F p ξ

section slices

variable {U : Set (ℝ × E)} {G : ℝ × E → ℂ}

lemma dslice_t (h : DifferentiableAt ℝ G (τ, x)) :
    HasDerivAt (fun s => G (s, x)) (fderiv ℝ G (τ, x) ((1 : ℝ), (0 : E))) τ :=
  h.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ x))

lemma dslice_x (h : DifferentiableAt ℝ G (τ, x)) (v : E) :
    fderiv ℝ (fun y => G (τ, y)) x v = fderiv ℝ G (τ, x) ((0 : ℝ), v) := by
  have hi : HasFDerivAt (fun y : E => ((τ, y) : ℝ × E)) ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) x :=
    (hasFDerivAt_const τ x).prodMk (hasFDerivAt_id x)
  rw [show (fun y => G (τ, y)) = G ∘ (fun y : E => ((τ, y) : ℝ × E)) from rfl,
    (h.hasFDerivAt.comp x hi).fderiv]; rfl

lemma smooth_dv (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) {v : ℝ × E → ℝ × E}
    (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (fun p => fderiv ℝ G p (v p)) U :=
  (hG.fderiv_of_isOpen hU (by simp)).clm_apply hv

lemma diffAt_U (hU : IsOpen U) {G' : ℝ × E → ℂ} (hG : ContDiffOn ℝ ∞ G' U) {p : ℝ × E} (hp : p ∈ U) :
    DifferentiableAt ℝ G' p := (hG.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)

lemma dslice_tt (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) {τ : ℝ} {x : E} (hp : (τ, x) ∈ U) :
    deriv (fun s => deriv (fun s' => G (s', x)) s) τ =
      fderiv ℝ (fun p => fderiv ℝ G p ((1 : ℝ), (0 : E))) (τ, x) ((1 : ℝ), (0 : E)) := by
  have hc : ContinuousAt (fun s : ℝ => ((s, x) : ℝ × E)) τ := by fun_prop
  have hev : (fun s => deriv (fun s' => G (s', x)) s) =ᶠ[𝓝 τ]
      fun s => fderiv ℝ G (s, x) ((1 : ℝ), (0 : E)) := by
    filter_upwards [hc.preimage_mem_nhds (hU.mem_nhds hp)] with s hs
    exact (dslice_t (diffAt_U hU hG hs)).deriv
  rw [hev.deriv_eq]
  exact (dslice_t (diffAt_U hU (smooth_dv hU hG contDiffOn_const) hp)).deriv

lemma dslice_xx (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) {τ : ℝ} {x : E} (hp : (τ, x) ∈ U)
    {A : E → E →L[ℝ] E} (hA : ContDiffOn ℝ ∞ (fun p : ℝ × E => A p.2) U) (u v : E) :
    fderiv ℝ (fun y => fderiv ℝ (fun y' => G (τ, y')) y (A y u)) x v =
      fderiv ℝ (fun p => fderiv ℝ G p ((0 : ℝ), A p.2 u)) (τ, x) ((0 : ℝ), v) := by
  have hc : ContinuousAt (fun y : E => ((τ, y) : ℝ × E)) x := by fun_prop
  have hev : (fun y => fderiv ℝ (fun y' => G (τ, y')) y (A y u)) =ᶠ[𝓝 x]
      fun y => fderiv ℝ G (τ, y) ((0 : ℝ), A y u) := by
    filter_upwards [hc.preimage_mem_nhds (hU.mem_nhds hp)] with y hy
    exact dslice_x (diffAt_U hU hG hy) _
  rw [hev.fderiv_eq]
  have hs : ContDiffOn ℝ ∞ (fun p => fderiv ℝ G p ((0 : ℝ), A p.2 u)) U :=
    smooth_dv hU hG (contDiffOn_const.prodMk (hA.clm_apply contDiffOn_const))
  exact dslice_x (G := fun p => fderiv ℝ G p ((0 : ℝ), A p.2 u)) (diffAt_U hU hs hp) v

end slices

variable {U : Set (ℝ × E)} {A : E → E →L[ℝ] E} {c : E → ℝ} {F : ℝ × E → E → ℂ}

lemma PcP_slice (hU : IsOpen U) {ξ : E} (hF : ContDiffOn ℝ ∞ (fun p => F p ξ) U)
    (hA : ContDiffOn ℝ ∞ (fun p : ℝ × E => A p.2) U) {τ : ℝ} {x : E} (hp : (τ, x) ∈ U) :
    Pc A c (fun y => F (τ, y) ξ) x = PcP A c F (τ, x) ξ := by
  unfold Pc PcP Dv
  simp only [dslice_xx hU hF hp hA]

lemma LopP_slice (hU : IsOpen U) {ξ : E} (hF : ContDiffOn ℝ ∞ (fun p => F p ξ) U)
    (hA : ContDiffOn ℝ ∞ (fun p : ℝ × E => A p.2) U) {τ : ℝ} {x : E} (hp : (τ, x) ∈ U) :
    Lop A c (fun s y => F (s, y) ξ) τ x = LopP A c F (τ, x) ξ := by
  unfold Lop LopP
  rw [PcP_slice hU hF hA hp, dslice_tt hU hF hp]
  rfl

namespace EH

variable {Φ : (ℝ × E) × E → ℝ} {μ : ℝ}

lemma Dv (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ (U ×ˢ {ξ : E | ξ ≠ 0}))
    (hhom : ∀ p ∈ U, ∀ t : ℝ, 0 < t → ∀ ξ : E, ξ ≠ 0 → Φ (p, t • ξ) = t * Φ (p, ξ))
    (hF : EH U Φ μ F) {v : ℝ × E → ℝ × E} (hv : ContDiffOn ℝ ∞ v U) :
    EH U Φ (μ + 1) (FIO.Dv v F) := hF.dP hU hΦ hhom hv

lemma PcP (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ (U ×ˢ {ξ : E | ξ ≠ 0}))
    (hhom : ∀ p ∈ U, ∀ t : ℝ, 0 < t → ∀ ξ : E, ξ ≠ 0 → Φ (p, t • ξ) = t * Φ (p, ξ))
    (hF : EH U Φ μ F) (hA : ContDiffOn ℝ ∞ (fun p : ℝ × E => A p.2) U)
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × E => c p.2) U) : EH U Φ (μ + 2) (FIO.PcP A c F) := by
  have h1 : ∀ i, EH U Φ (μ + 2) (FIO.Dv (fun _ => ((0 : ℝ), PDE.bas E i))
      (FIO.Dv (fun p => ((0 : ℝ), A p.2 (PDE.bas E i))) F)) := fun i => by
    have hv : ContDiffOn ℝ ∞ (fun p : ℝ × E => ((0 : ℝ), A p.2 (PDE.bas E i))) U :=
      contDiffOn_const.prodMk (hA.clm_apply contDiffOn_const)
    have := ((hF.Dv hU hΦ hhom hv).Dv hU hΦ hhom
      (v := fun _ => ((0 : ℝ), PDE.bas E i)) contDiffOn_const)
    rwa [show μ + 1 + 1 = μ + 2 by ring] at this
  have h2 := (EH.sum Finset.univ fun i _ => h1 i).neg
  have h3 := (hF.cmul (c := fun p => (c p.2 : ℂ)) (ofRealCLM.contDiff.comp_contDiffOn hc)).mono
    (show μ ≤ μ + 2 by linarith)
  exact h2.add h3

lemma LopP (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ (U ×ˢ {ξ : E | ξ ≠ 0}))
    (hhom : ∀ p ∈ U, ∀ t : ℝ, 0 < t → ∀ ξ : E, ξ ≠ 0 → Φ (p, t • ξ) = t * Φ (p, ξ))
    (hF : EH U Φ μ F) (hA : ContDiffOn ℝ ∞ (fun p : ℝ × E => A p.2) U)
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × E => c p.2) U) : EH U Φ (μ + 2) (FIO.LopP A c F) := by
  have h1 := (hF.Dv hU hΦ hhom (v := fun _ => ((1 : ℝ), (0 : E))) contDiffOn_const).Dv hU hΦ hhom
    (v := fun _ => ((1 : ℝ), (0 : E))) contDiffOn_const
  rw [show μ + 1 + 1 = μ + 2 by ring] at h1
  exact h1.add (hF.PcP hU hΦ hhom hA hc)

end EH

end InverseProblemsLean.FIO
