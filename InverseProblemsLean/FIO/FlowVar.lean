import InverseProblemsLean.FIO.Flow

/-!
# The linearised flow

`flow_var`: for the smooth flow `G` of `V`, `τ ↦ D_q G(τ, q)` satisfies `J' = DV(G) ∘ J`
(symmetry of the mixed second derivative of `(τ, q) ↦ G τ q`).
-/

open Set Filter Topology
open scoped ContDiff

namespace InverseProblemsLean.FIO

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem flow_var {V : F → F} (hV : ContDiff ℝ ∞ V) {G : ℝ → F → F}
    (hG : ∀ k : ℕ, ContDiffOn ℝ k (fun x : ℝ × F => G x.1 x.2) (Ioo (-1) 1 ×ˢ univ))
    (hGd : ∀ q, ∀ τ ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun τ => G τ q) (V (G τ q)) τ)
    (q : F) {τ : ℝ} (hτ : τ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun τ => fderiv ℝ (G τ) q) ((fderiv ℝ V (G τ q)).comp (fderiv ℝ (G τ) q)) τ := by
  set u : ℝ × F → F := fun x => G x.1 x.2
  set O : Set (ℝ × F) := Ioo (-1) 1 ×ˢ univ
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hu : ∀ x ∈ O, ContDiffAt ℝ 3 u x := fun x hx => (hG 3).contDiffAt (hO.mem_nhds hx)
  -- (a) the `q`-derivative through `u`
  have ha : ∀ τ' ∈ Ioo (-1 : ℝ) 1, ∀ z : F,
      fderiv ℝ (G τ') z = (fderiv ℝ u (τ', z)).comp (ContinuousLinearMap.inr ℝ ℝ F) := by
    intro τ' hτ' z
    have hd : HasFDerivAt u (fderiv ℝ u (τ', z)) (τ', z) :=
      ((hu _ ⟨hτ', mem_univ _⟩).differentiableAt (by norm_num)).hasFDerivAt
    have hi : HasFDerivAt (fun z : F => ((τ', z) : ℝ × F)) (ContinuousLinearMap.inr ℝ ℝ F) z :=
      (hasFDerivAt_const τ' z).prodMk (hasFDerivAt_id z)
    exact (hd.comp z hi).fderiv
  -- (b) the `τ`-derivative
  have hb : ∀ x ∈ O, fderiv ℝ u x (1, 0) = V (u x) := by
    intro x hx
    have hd : HasFDerivAt u (fderiv ℝ u x) x := ((hu x hx).differentiableAt (by norm_num)).hasFDerivAt
    have hi : HasDerivAt (fun s : ℝ => ((s, x.2) : ℝ × F)) ((1 : ℝ), (0 : F)) x.1 :=
      (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
    have h1 := hd.comp_hasDerivAt (x := x.1) (by simpa using hi)
    exact h1.unique (hGd x.2 x.1 hx.1)
  set x0 : ℝ × F := (τ, q)
  have hx0 : x0 ∈ O := ⟨hτ, mem_univ _⟩
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x0 := by
    have h2 : ContDiffAt ℝ 2 (fderiv ℝ u) x0 := (hu x0 hx0).fderiv_right (m := 2) (by norm_num)
    exact h2.differentiableAt (by norm_num)
  set D2 := fderiv ℝ (fderiv ℝ u) x0
  have hD2 : HasFDerivAt (fderiv ℝ u) D2 x0 := hfd.hasFDerivAt
  -- (d) derivative of `τ' ↦ (D u(τ', q)) ∘ inr`
  have hi : HasDerivAt (fun s : ℝ => ((s, q) : ℝ × F)) ((1 : ℝ), (0 : F)) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ q)
  have hd1 : HasDerivAt (fun s : ℝ => fderiv ℝ u (s, q)) (D2 (1, 0)) τ := by
    exact hD2.comp_hasDerivAt (x := τ) hi
  have hd2 : HasDerivAt (fun s : ℝ => (fderiv ℝ u (s, q)).comp (ContinuousLinearMap.inr ℝ ℝ F))
      ((D2 (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F)) τ := by
    have := hd1.clm_comp (hasDerivAt_const τ (ContinuousLinearMap.inr ℝ ℝ F))
    simpa using this
  have hev : (fun s : ℝ => fderiv ℝ (G s) q) =ᶠ[𝓝 τ]
      fun s => (fderiv ℝ u (s, q)).comp (ContinuousLinearMap.inr ℝ ℝ F) := by
    filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs using ha s hs q
  refine (hd2.congr_of_eventuallyEq hev).congr_deriv ?_
  -- (e) the mixed derivative
  rw [ha τ hτ q]
  ext w
  have hsym : IsSymmSndFDerivAt ℝ u x0 :=
    (hu x0 hx0).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)
  have hs := hsym (1, 0) (0, w)
  -- `x ↦ Du(x)(1,0)` equals `V ∘ u` near `x0`
  have hev2 : (fun x => fderiv ℝ u x (1, 0)) =ᶠ[𝓝 x0] fun x => V (u x) := by
    filter_upwards [hO.mem_nhds hx0] with x hx using hb x hx
  have hA : HasFDerivAt (fun x => fderiv ℝ u x (1, 0)) (D2.flip (1, 0)) x0 := by
    have := hD2.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : F)) x0)
    convert this using 1
    exact ContinuousLinearMap.ext fun δ => by simp
  have hB : HasFDerivAt (fun x => V (u x)) ((fderiv ℝ V (u x0)).comp (fderiv ℝ u x0)) x0 :=
    ((hV.differentiable (by simp)) (u x0)).hasFDerivAt.comp x0
      ((hu x0 hx0).differentiableAt (by norm_num)).hasFDerivAt
  have hAB := hA.unique (hB.congr_of_eventuallyEq hev2)
  have := congrArg (fun L => L ((0 : ℝ), w)) hAB
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply] at this
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [hs, this]

end InverseProblemsLean.FIO
