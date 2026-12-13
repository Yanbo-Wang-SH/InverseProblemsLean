import InverseProblemsLean.FIO.Symbol

/-!
# The phase with its characteristics exported

`phase_full`: `phase_exists` together with the characteristics `X(τ, z, η)` and their inverse
`Z(τ, x, η)`: `X(0) = id`, `X(τ, Z(τ,x,η), η) = x`, `Z(τ, X(τ,z,η), η) = z` and
`∂_τ X = ∇_ξ p(X, ∇ₓφ₁)`; `X`, `Z` smooth.
-/

open Set Filter Topology Metric
open scoped ContDiff InnerProductSpace

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **the phase, with the characteristics** -/
theorem phase_full {p : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hp : ContDiffOn ℝ ∞ p U)
    (hh : Homog1 p U) {x0 : E} {R : ℝ} (hR : 0 < R) (hK : closedBall x0 R ×ˢ annA ⊆ U) :
    ∃ (T₁ : ℝ) (φ1 : ℝ → E → E → ℝ) (Ξf : ℝ → E → E → E) (Xc Zc : ℝ → E → E → E), 0 < T₁ ∧
      ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => φ1 w.1 w.2.1 w.2.2)
        (Ioo (-T₁) T₁ ×ˢ (ball x0 (R / 2) ×ˢ annO)) ∧
      ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => Xc w.1 w.2.1 w.2.2) (Ioo (-1) 1 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => Zc w.1 w.2.1 w.2.2)
        (Ioo (-T₁) T₁ ×ˢ (ball x0 (R / 2) ×ˢ annO)) ∧
      (∀ z η, Xc 0 z η = z) ∧
      (∀ τ ∈ Ioo (-T₁) T₁, ∀ x ∈ ball x0 (R / 2), ∀ η ∈ (annO : Set E),
        Zc τ x η ∈ ball x0 R ∧ Xc τ (Zc τ x η) η = x) ∧
      (∀ τ ∈ Ioo (-T₁) T₁, ∀ η ∈ (annO : Set E), ∀ z ∈ closedBall x0 R, Xc τ z η ∈ ball x0 (R / 2) →
        Zc τ (Xc τ z η) η = z ∧
        HasDerivAt (fun s => Xc s z η) (hamV p (Xc τ z η, Ξf τ (Xc τ z η) η)).1 τ) ∧
      (∀ x ∈ ball x0 (R / 2), ∀ η ∈ (annO : Set E), φ1 0 x η = ⟪x, η⟫_ℝ) ∧
      (∀ τ ∈ Ioo (-T₁) T₁, ∀ x ∈ ball x0 (R / 2), ∀ η ∈ (annO : Set E),
        (x, Ξf τ x η) ∈ U ∧ HasFDerivAt (fun x => φ1 τ x η) (innerSL ℝ (Ξf τ x η)) x ∧
        HasDerivAt (fun τ => φ1 τ x η) (-p (x, Ξf τ x η)) τ) := by
  have hK0 : IsCompact (closedBall x0 R ×ˢ (annA : Set E)) := (isCompact_closedBall x0 R).prod isCompact_annA
  obtain ⟨Vc, G, U1, T, hT, hT1, hU1, hK1, hU1U, hVc, hVeq, hG0, hGs, hGd, hstay⟩ :=
    ham_flow hU hp hK0 hK
  obtain ⟨T', hT', hT'1, hNI, hDb⟩ := phase_nearId hG0 hGs x0 hR
  set T₁ := min T T'
  have hT₁ : 0 < T₁ := lt_min hT hT'
  set Z : ℝ × E → E → E := invZ (Xm G) x0 R
  set φ1 : ℝ → E → E → ℝ := fun τ x η => ⟪Z (τ, η) x, η⟫_ℝ
  set Ξf : ℝ → E → E → E := fun τ x η => (G τ (Z (τ, η) x, η)).2
  set S0 : Set (ℝ × E) := Icc (-T') T' ×ˢ annA
  set O : Set ((ℝ × E) × E) := (Ioo (-1) 1 ×ˢ univ) ×ˢ univ
  have hO : IsOpen O := (isOpen_Ioo.prod isOpen_univ).prod isOpen_univ
  have hXs := Xm_contDiffOn hGs
  have hsubO : S0 ×ˢ closedBall x0 R ⊆ O := fun w hw =>
    ⟨⟨⟨by linarith [hw.1.1.1], by linarith [hw.1.1.2]⟩, mem_univ _⟩, mem_univ _⟩
  have hDz : ∀ ρ ∈ S0, ∀ z ∈ closedBall x0 R,
      ‖(fderiv ℝ (fun w : (ℝ × E) × E => Xm G w.1 w.2) (ρ, z)).comp (ContinuousLinearMap.inr ℝ (ℝ × E) E) -
        ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := fun ρ hρ z hz => by
    rw [← fderiv_Xm_eq hGs (⟨by linarith [hρ.1.1], by linarith [hρ.1.2]⟩) z]; exact hDb ρ hρ z hz
  -- the domain
  set D : Set (ℝ × (E × E)) := Ioo (-T₁) T₁ ×ˢ (ball x0 (R / 2) ×ˢ annO)
  have hint : ∀ w ∈ D, ((w.1, w.2.2), w.2.1) ∈ interior (S0 ×ˢ closedBall x0 (R / 2)) := by
    intro w hw
    have hopen : IsOpen ((Ioo (-T') T' ×ˢ (annO : Set E)) ×ˢ ball x0 (R / 2)) :=
      (isOpen_Ioo.prod isOpen_annO).prod isOpen_ball
    have hsub : (Ioo (-T') T' ×ˢ (annO : Set E)) ×ˢ ball x0 (R / 2) ⊆ S0 ×ˢ closedBall x0 (R / 2) := by
      rintro ⟨⟨τ, η⟩, x⟩ ⟨⟨hτ, hη⟩, hx⟩
      exact ⟨⟨Ioo_subset_Icc_self hτ, annO_sub_annA hη⟩, ball_subset_closedBall hx⟩
    refine interior_maximal hsub hopen ⟨⟨⟨?_, ?_⟩, hw.2.2⟩, hw.2.1⟩
    · linarith [hw.1.1, min_le_right T T']
    · linarith [hw.1.2, min_le_right T T']
  have hZs : ∀ w ∈ D, ContDiffAt ℝ ∞ (fun v : (ℝ × E) × E => Z v.1 v.2) ((w.1, w.2.2), w.2.1) :=
    fun w hw => hNI.contDiffAt hO hXs hsubO hDz (hint w hw)
  have hφs : ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => φ1 w.1 w.2.1 w.2.2) D := by
    intro w hw
    have hm : ContDiff ℝ ∞ (fun w : ℝ × (E × E) => (((w.1, w.2.2), w.2.1) : (ℝ × E) × E)) := by fun_prop
    have h1 : ContDiffAt ℝ ∞ (fun w : ℝ × (E × E) => Z (w.1, w.2.2) w.2.1) w :=
      (hZs w hw).comp (g := fun v : (ℝ × E) × E => Z v.1 v.2) w hm.contDiffAt
    exact (h1.inner ℝ contDiffAt_snd.snd).contDiffWithinAt
  have hXs' : ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => Xm G (w.1, w.2.2) w.2.1) (Ioo (-1) 1 ×ˢ univ) := by
    have hm : ContDiff ℝ ∞ (fun w : ℝ × (E × E) => (((w.1, w.2.2), w.2.1) : (ℝ × E) × E)) := by fun_prop
    refine hXs.comp hm.contDiffOn ?_
    rintro ⟨τ, z, η⟩ ⟨hτ, -⟩
    exact ⟨⟨hτ, mem_univ _⟩, mem_univ _⟩
  have hZs' : ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => Z (w.1, w.2.2) w.2.1) D := by
    intro w hw
    have hm : ContDiff ℝ ∞ (fun w : ℝ × (E × E) => (((w.1, w.2.2), w.2.1) : (ℝ × E) × E)) := by fun_prop
    exact ((hZs w hw).comp (g := fun v : (ℝ × E) × E => Z v.1 v.2) w hm.contDiffAt).contDiffWithinAt
  have hsol : ∀ τ ∈ Ioo (-T₁) T₁, ∀ x ∈ ball x0 (R / 2), ∀ η ∈ (annO : Set E),
      Z (τ, η) x ∈ ball x0 R ∧ Xm G (τ, η) (Z (τ, η) x) = x := by
    intro τ hτ x hx η hη
    have hτS : ((τ, η) : ℝ × E) ∈ S0 :=
      ⟨⟨by linarith [hτ.1, min_le_right T T'], by linarith [hτ.2, min_le_right T T']⟩, annO_sub_annA hη⟩
    obtain ⟨hZ, hXZ⟩ := hNI.solve hτS (ball_subset_closedBall hx)
    refine ⟨?_, hXZ⟩
    have hm := hNI.move (τ, η) hτS (Z (τ, η) x) hZ
    rw [hXZ] at hm
    rw [mem_ball, dist_eq_norm]
    have hx' : ‖x - x0‖ < R / 2 := by rw [← dist_eq_norm]; exact hx
    calc ‖Z (τ, η) x - x0‖ = ‖(x - x0) - (x - Z (τ, η) x)‖ := by congr 1; abel
      _ ≤ ‖x - x0‖ + ‖x - Z (τ, η) x‖ := norm_sub_le _ _
      _ < R / 2 + R / 2 := by linarith
      _ = R := by ring
  have hinvd : ∀ τ ∈ Ioo (-T₁) T₁, ∀ η ∈ (annO : Set E), ∀ z ∈ closedBall x0 R,
      Xm G (τ, η) z ∈ ball x0 (R / 2) →
      Z (τ, η) (Xm G (τ, η) z) = z ∧
      HasDerivAt (fun s => Xm G (s, η) z) (hamV p (Xm G (τ, η) z, Ξf τ (Xm G (τ, η) z) η)).1 τ := by
    intro τ hτ η hη z hz hxb
    have hτS : ((τ, η) : ℝ × E) ∈ S0 :=
      ⟨⟨by linarith [hτ.1, min_le_right T T'], by linarith [hτ.2, min_le_right T T']⟩, annO_sub_annA hη⟩
    obtain ⟨hZ', hXZ'⟩ := hNI.solve hτS (ball_subset_closedBall hxb)
    have hZz : Z (τ, η) (Xm G (τ, η) z) = z := hNI.unique hτS hZ' hz hXZ'
    refine ⟨hZz, ?_⟩
    have hτT : τ ∈ Icc (-T) T := ⟨by linarith [hτ.1, min_le_left T T'], by linarith [hτ.2, min_le_left T T']⟩
    have hτ1 : τ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hτT.1], by linarith [hτT.2]⟩
    have hq : ((z, η) : E × E) ∈ closedBall x0 R ×ˢ annA := ⟨hz, annO_sub_annA hη⟩
    have hU1q := hstay (z, η) hq τ hτT
    have hV : Vc (G τ (z, η)) = hamV p (G τ (z, η)) := (hVeq _ hU1q).self_of_nhds
    have hGq : G τ (z, η) = (Xm G (τ, η) z, Ξf τ (Xm G (τ, η) z) η) := by
      refine Prod.ext rfl ?_
      show (G τ (z, η)).2 = (G τ (Z (τ, η) (Xm G (τ, η) z), η)).2
      rw [hZz]
    have := (hasFDerivAt_fst (p := G τ (z, η))).comp_hasDerivAt (f := fun s => G s (z, η)) τ
      (hGd (z, η) τ hτ1)
    rw [hV, hGq] at this
    exact this
  refine ⟨T₁, φ1, Ξf, fun τ z η => Xm G (τ, η) z, fun τ x η => Z (τ, η) x, hT₁, hφs, hXs', hZs',
    fun z η => Xm_zero hG0 η z, hsol, hinvd, fun x hx η hη => ?_, fun τ hτ x hx η hη => ?_⟩
  · -- `φ₁(0) = ⟨x, η⟩`
    have h0S : ((0 : ℝ), η) ∈ S0 := ⟨⟨by linarith, by linarith⟩, annO_sub_annA hη⟩
    have hxR : x ∈ closedBall x0 R := ball_subset_closedBall (ball_subset_ball (by linarith) hx)
    obtain ⟨hZ, hXZ⟩ := hNI.solve h0S (ball_subset_closedBall hx)
    have : Z (0, η) x = x := hNI.unique h0S hZ hxR (by rw [hXZ, Xm_zero hG0])
    simp only [φ1, this]
  -- pointwise identities
  set ρ : ℝ × E := (τ, η)
  have hτT : τ ∈ Icc (-T) T := ⟨by linarith [hτ.1, min_le_left T T'], by linarith [hτ.2, min_le_left T T']⟩
  have hτS : ρ ∈ S0 :=
    ⟨⟨by linarith [hτ.1, min_le_right T T'], by linarith [hτ.2, min_le_right T T']⟩, annO_sub_annA hη⟩
  have hτ1 : τ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hτT.1], by linarith [hτT.2]⟩
  obtain ⟨hZ, hXZ⟩ := hNI.solve hτS (ball_subset_closedBall hx)
  set Z0 := Z ρ x
  set q : E × E := (Z0, η)
  have hq : q ∈ closedBall x0 R ×ˢ annA := ⟨hZ, annO_sub_annA hη⟩
  have hGq : G τ q = (x, Ξf τ x η) := Prod.ext hXZ rfl
  have hU1q : G τ q ∈ U1 := hstay q hq τ hτT
  have hxU : (x, Ξf τ x η) ∈ U := hGq ▸ hU1U hU1q
  have hZ0 : Z0 ∈ ball x0 R := by
    have hm := hNI.move ρ hτS Z0 hZ
    rw [hXZ] at hm
    rw [mem_ball, dist_eq_norm]
    have hx' : ‖x - x0‖ < R / 2 := by rw [← dist_eq_norm]; exact hx
    calc ‖Z0 - x0‖ = ‖(x - x0) - (x - Z0)‖ := by congr 1; abel
      _ ≤ ‖x - x0‖ + ‖x - Z0‖ := norm_sub_le _ _
      _ < R / 2 + R / 2 := by linarith
      _ = R := by ring
  have hXd : DifferentiableAt ℝ (Xm G ρ) Z0 := by
    have hd : DifferentiableAt ℝ (fun w : (ℝ × E) × E => Xm G w.1 w.2) (ρ, Z0) :=
      ((hXs.contDiffAt (hO.mem_nhds (hsubO ⟨hτS, hZ⟩))).differentiableAt (by simp))
    have hi : HasFDerivAt (fun z' : E => ((ρ, z') : (ℝ × E) × E)) (ContinuousLinearMap.inr ℝ (ℝ × E) E) Z0 :=
      (hasFDerivAt_const ρ Z0).prodMk (hasFDerivAt_id Z0)
    exact (hd.hasFDerivAt.comp Z0 hi).differentiableAt
  have hDo : IsOpen D := isOpen_Ioo.prod (isOpen_ball.prod isOpen_annO)
  have hwD : (τ, (x, η)) ∈ D := ⟨hτ, hx, hη⟩
  have hφat : ContDiffAt ℝ ∞ (fun w : ℝ × (E × E) => φ1 w.1 w.2.1 w.2.2) (τ, (x, η)) :=
    hφs.contDiffAt (hDo.mem_nhds hwD)
  have hφd : DifferentiableAt ℝ (fun x' => φ1 τ x' η) x := by
    have h1 := (hφat.differentiableAt (by simp))
    have h2 : DifferentiableAt ℝ (fun x' : E => ((τ, (x', η)) : ℝ × (E × E))) x := by fun_prop
    exact h1.comp x h2
  have hcomp : (fun z => φ1 τ (Xm G ρ z) η) =ᶠ[𝓝 Z0] fun z => ⟪z, η⟫_ℝ := by
    have hc : ContinuousAt (Xm G ρ) Z0 := hXd.continuousAt
    have hx' : Xm G ρ Z0 ∈ ball x0 (R / 2) := by rw [hXZ]; exact hx
    filter_upwards [isOpen_ball.mem_nhds hZ0, hc.preimage_mem_nhds (isOpen_ball.mem_nhds hx')] with z hz1 hz2
    obtain ⟨hZ', hXZ'⟩ := hNI.solve hτS (ball_subset_closedBall hz2)
    have := hNI.unique hτS hZ' (ball_subset_closedBall hz1) hXZ'
    show ⟪Z ρ (Xm G ρ z), η⟫_ℝ = _
    rw [show Z ρ (Xm G ρ z) = z from this]
  have hGτd : DifferentiableAt ℝ (G τ) q := by
    have hd : DifferentiableAt ℝ (fun x : ℝ × (E × E) => G x.1 x.2) (τ, q) :=
      (((contDiffOn_infty.2 hGs).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨hτ1, mem_univ _⟩)).differentiableAt (by simp))
    have hi : HasFDerivAt (fun q' : E × E => ((τ, q') : ℝ × (E × E))) (ContinuousLinearMap.inr ℝ ℝ (E × E)) q :=
      (hasFDerivAt_const τ q).prodMk (hasFDerivAt_id q)
    exact (hd.hasFDerivAt.comp q hi).differentiableAt
  have hinv : ∀ w, ⟪Ξf τ x η, fderiv ℝ (Xm G ρ) Z0 w⟫_ℝ = ⟪η, w⟫_ℝ := by
    intro w
    have hfi := flow_invariant hU hp hh hVc hU1U hVeq hG0 hGs hGd hT1 (hstay q hq) hτT w
    have hfx : fderiv ℝ (Xm G ρ) Z0 w = (fderiv ℝ (G τ) q (w, 0)).1 := by
      have hi : HasFDerivAt (fun z : E => ((z, η) : E × E)) (ContinuousLinearMap.inl ℝ E E) Z0 :=
        (hasFDerivAt_id Z0).prodMk (hasFDerivAt_const η Z0)
      have h := (hasFDerivAt_fst (p := G τ q)).comp Z0 (hGτd.hasFDerivAt.comp Z0 hi)
      have : Xm G ρ = Prod.fst ∘ (G τ ∘ fun z : E => ((z, η) : E × E)) := rfl
      rw [this, h.fderiv]; simp
    rw [hfx]; exact hfi
  have hφd' : DifferentiableAt ℝ (fun x' => φ1 τ x' η) (Xm G ρ Z0) := by rw [hXZ]; exact hφd
  have hgrad := grad_of_comp hXd (hDb ρ hτS Z0 hZ) hφd' hcomp hinv
  rw [hXZ] at hgrad
  refine ⟨hxU, hgrad, ?_⟩
  -- the time derivative
  set Ψ : ℝ × E → ℝ := fun w => φ1 w.1 w.2 η
  have hΨd : DifferentiableAt ℝ Ψ (τ, x) := by
    have h1 := (hφat.differentiableAt (by simp))
    have h2 : DifferentiableAt ℝ (fun w : ℝ × E => ((w.1, (w.2, η)) : ℝ × (E × E))) (τ, x) := by fun_prop
    exact h1.comp (τ, x) h2
  have hgr : (fderiv ℝ Ψ (τ, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) = innerSL ℝ (Ξf τ x η) := by
    have h1 : HasFDerivAt (fun x' => Ψ (τ, x')) ((fderiv ℝ Ψ (τ, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
      hΨd.hasFDerivAt.comp x ((hasFDerivAt_const τ x).prodMk (hasFDerivAt_id x))
    exact h1.unique hgrad
  set c : ℝ → E := fun s => Xm G (s, η) Z0
  have hc : HasDerivAt c (Vc (G τ q)).1 τ := by
    have := (hasFDerivAt_fst (p := G τ q)).comp_hasDerivAt (f := fun s => G s q) τ (hGd q τ hτ1)
    exact this
  have hcx : c τ = x := hXZ
  have hconst : ∀ᶠ s in 𝓝 τ, Ψ (s, c s) = ⟪Z0, η⟫_ℝ := by
    have hcc : ContinuousAt c τ := hc.continuousAt
    have hxb : c τ ∈ ball x0 (R / 2) := by rw [hcx]; exact hx
    have h1 : -T' < τ := by linarith [hτ.1, min_le_right T T']
    have h2 : τ < T' := by linarith [hτ.2, min_le_right T T']
    filter_upwards [Ioo_mem_nhds h1 h2, hcc.preimage_mem_nhds (isOpen_ball.mem_nhds hxb)] with s hs1 hs2
    have hsS : ((s, η) : ℝ × E) ∈ S0 := ⟨Ioo_subset_Icc_self hs1, annO_sub_annA hη⟩
    obtain ⟨hZ', hXZ'⟩ := hNI.solve hsS (ball_subset_closedBall hs2)
    have := hNI.unique hsS hZ' hZ hXZ'
    show ⟪Z (s, η) (c s), η⟫_ℝ = _
    rw [show Z (s, η) (c s) = Z0 from this]
  have hdt := dt_of_comp hΨd hgr hc hcx hconst
  have hV : Vc (G τ q) = hamV p (G τ q) := (hVeq _ hU1q).self_of_nhds
  have hp1 : ⟪Ξf τ x η, (Vc (G τ q)).1⟫_ℝ = p (x, Ξf τ x η) := by
    rw [hV, real_inner_comm, inner_hamV_fst, hGq]
    exact euler hU (hp.differentiableOn (by simp)) hh hxU
  rw [hp1] at hdt
  exact hdt

end InverseProblemsLean.FIO
