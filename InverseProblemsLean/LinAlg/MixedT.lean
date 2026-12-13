import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import InverseProblemsLean.LinAlg.JacobiDet
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Differentiating a mixed second derivative in a parameter

`Σ : ℝ × X → ℝ` of class `C³` near `(0, q₀)`, and `∂_t Σ(0, q) = w(q)` near `q₀`.  Then
`d/dt D²_q Σ(t, q₀)(a, c) |_{t=0} = D² w(q₀)(a, c)` (third derivatives are symmetric).
With Jacobi's formula this gives the derivative of `log |det|` of a mixed Hessian.
-/

open Set Filter Topology

namespace InverseProblemsLean.LinAlg

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedSpace ℝ P] in
lemma fderiv_apply_const {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℝ P] {B : P → Y →L[ℝ] Z} {p : P}
    (hB : DifferentiableAt ℝ B p) (v : Y) (a : P) :
    fderiv ℝ (fun p => B p v) p a = fderiv ℝ B p a v := by
  rw [(hB.hasFDerivAt.clm_apply (hasFDerivAt_const v p)).fderiv]
  simp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- the second derivative of a restriction to the slice `t = 0` -/
lemma fderiv2_slice {g : ℝ × X → ℝ} {q₀ : X} (hg : ∀ᶠ p in 𝓝 ((0:ℝ), q₀), ContDiffAt ℝ 2 g p)
    (a c : X) :
    fderiv ℝ (fderiv ℝ fun q => g (0, q)) q₀ a c = fderiv ℝ (fderiv ℝ g) (0, q₀) (0, a) (0, c) := by
  have hι : ∀ q : X, HasFDerivAt (fun q : X => ((0:ℝ), q)) (ContinuousLinearMap.inr ℝ ℝ X) q :=
    fun q => hasFDerivAt_prodMk_right 0 q
  have hcont : Tendsto (fun q : X => ((0:ℝ), q)) (𝓝 q₀) (𝓝 ((0:ℝ), q₀)) :=
    (continuous_const.prodMk continuous_id).tendsto q₀
  have hg' : ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ 2 g (0, q) := hcont.eventually hg
  have hd1 : fderiv ℝ (fun q => g (0, q)) =ᶠ[𝓝 q₀]
      fun q => (fderiv ℝ g (0, q)).comp (ContinuousLinearMap.inr ℝ ℝ X) := by
    filter_upwards [hg'] with q hq
    exact ((hq.differentiableAt (by norm_num)).hasFDerivAt.comp q (hι q)).fderiv
  have hg0 := hg.self_of_nhds
  have hD : DifferentiableAt ℝ (fderiv ℝ g) ((0:ℝ), q₀) :=
    (hg0.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDc : DifferentiableAt ℝ (fun q : X => (fderiv ℝ g (0, q)).comp
      (ContinuousLinearMap.inr ℝ ℝ X)) q₀ := by
    have := (hD.hasFDerivAt.comp q₀ (hι q₀)).clm_comp
      (hasFDerivAt_const (ContinuousLinearMap.inr ℝ ℝ X) q₀)
    exact this.differentiableAt
  rw [hd1.fderiv_eq, ← fderiv_apply_const hDc c a]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  have hE : DifferentiableAt ℝ (fun p : ℝ × X => fderiv ℝ g p (0, c)) ((0:ℝ), q₀) :=
    (hD.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).differentiableAt
  have := (hE.hasFDerivAt.comp q₀ (hι q₀)).fderiv
  rw [show (fun q : X => fderiv ℝ g (0, q) (0, c)) =
    (fun p : ℝ × X => fderiv ℝ g p (0, c)) ∘ fun q => ((0:ℝ), q) from rfl, this]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  exact fderiv_apply_const hD (0, c) (0, a)

/-- **`∂_t` commutes with the mixed second derivative** -/
theorem hasDerivAt_mixed {S : ℝ × X → ℝ} {q₀ : X} (hS : ContDiffAt ℝ 3 S ((0:ℝ), q₀))
    {w : X → ℝ} (hw : ∀ᶠ q in 𝓝 q₀, HasDerivAt (fun t => S (t, q)) (w q) 0) (a c : X) :
    HasDerivAt (fun t => fderiv ℝ (fderiv ℝ S) (t, q₀) (0, a) (0, c))
      (fderiv ℝ (fderiv ℝ w) q₀ a c) 0 := by
  set p₀ : ℝ × X := (0, q₀)
  set e : ℝ × X := (1, 0)
  set A : ℝ × X := (0, a)
  set C : ℝ × X := (0, c)
  have h3 : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ 3 S p := hS.eventually (by simp)
  have hD1 : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ (fderiv ℝ S) p := by
    filter_upwards [h3] with p hp
    exact (hp.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hD2 : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ S)) p := by
    filter_upwards [h3] with p hp
    exact ((hp.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have hsym : ∀ᶠ p in 𝓝 p₀, ∀ v u, fderiv ℝ (fderiv ℝ S) p v u = fderiv ℝ (fderiv ℝ S) p u v := by
    filter_upwards [h3] with p hp
    exact (hp.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num))
  set D3 := fderiv ℝ (fderiv ℝ (fderiv ℝ S)) p₀
  -- step 1: the derivative in `t`
  have hγ : HasDerivAt (fun t : ℝ => ((t, q₀) : ℝ × X)) e 0 :=
    (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const _ _)
  have h1 : HasDerivAt (fun t => fderiv ℝ (fderiv ℝ S) (t, q₀) A C) (D3 e A C) 0 := by
    have hB := hD2.self_of_nhds.hasFDerivAt
    have hφ := (hB.clm_apply (hasFDerivAt_const A p₀)).clm_apply (hasFDerivAt_const C p₀)
    have := HasFDerivAt.comp_hasDerivAt_of_eq (hl := hφ) (hf := hγ) (hy := rfl)
    convert this using 1
    · rfl
    · simp [D3]
  -- step 2: symmetry of the third derivative
  have hs1 : D3 e A = D3 A e := by
    have := ((hS.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField])) e A
    exact this
  have hs2 : D3 A e C = D3 A C e := by
    have hk : (fun p => fderiv ℝ (fderiv ℝ S) p e C - fderiv ℝ (fderiv ℝ S) p C e) =ᶠ[𝓝 p₀]
        fun _ => 0 := by
      filter_upwards [hsym] with p hp
      rw [hp e C, sub_self]
    have hB := hD2.self_of_nhds.hasFDerivAt
    have hk' := ((hB.clm_apply (hasFDerivAt_const e p₀)).clm_apply (hasFDerivAt_const C p₀)).sub
      ((hB.clm_apply (hasFDerivAt_const C p₀)).clm_apply (hasFDerivAt_const e p₀))
    have h0 := (hk'.congr_of_eventuallyEq hk.symm).unique (hasFDerivAt_const (0:ℝ) p₀)
    have := congrArg (fun L => L A) h0
    simp at this
    linarith
  -- step 3: `D3 A C e` is the mixed derivative of `g = ∂_t S`
  set g : ℝ × X → ℝ := fun p => fderiv ℝ S p e
  have hg2 : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ 2 g p := by
    filter_upwards [h3] with p hp
    exact (hp.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hgd : ∀ᶠ p in 𝓝 p₀, ∀ u, fderiv ℝ g p u = fderiv ℝ (fderiv ℝ S) p u e := by
    filter_upwards [hD1] with p hp u
    exact fderiv_apply_const hp e u
  have h3' : fderiv ℝ (fderiv ℝ g) p₀ A C = D3 A C e := by
    have hgD : DifferentiableAt ℝ (fderiv ℝ g) p₀ :=
      (hg2.self_of_nhds.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [← fderiv_apply_const hgD C A]
    have hev : (fun p => fderiv ℝ g p C) =ᶠ[𝓝 p₀] fun p => fderiv ℝ (fderiv ℝ S) p C e := by
      filter_upwards [hgd] with p hp using hp C
    rw [hev.fderiv_eq]
    have hE : DifferentiableAt ℝ (fun p => fderiv ℝ (fderiv ℝ S) p C) p₀ :=
      (hD2.self_of_nhds.hasFDerivAt.clm_apply (hasFDerivAt_const C p₀)).differentiableAt
    rw [fderiv_apply_const hE e A, fderiv_apply_const hD2.self_of_nhds C A]
  -- step 4: restriction to the slice, where `g = w`
  have hgw : (fun q => g (0, q)) =ᶠ[𝓝 q₀] w := by
    have hcont : Tendsto (fun q : X => ((0:ℝ), q)) (𝓝 q₀) (𝓝 p₀) :=
      (continuous_const.prodMk continuous_id).tendsto q₀
    filter_upwards [hw, hcont.eventually h3] with q hq hq3
    have hγq : HasDerivAt (fun t : ℝ => ((t, q) : ℝ × X)) ((1:ℝ), (0:X)) 0 :=
      (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) q)
    have hd := HasFDerivAt.comp_hasDerivAt_of_eq
      (hl := (hq3.differentiableAt (by norm_num)).hasFDerivAt) (hf := hγq) (hy := rfl)
    exact hd.unique hq
  have h4 : fderiv ℝ (fderiv ℝ w) q₀ a c = fderiv ℝ (fderiv ℝ g) p₀ A C := by
    rw [← fderiv2_slice hg2 a c, hgw.symm.fderiv.fderiv_eq]
  rw [h4, h3', ← hs2, ← hs1]
  exact h1

lemma hasDerivAt_mixed_matrix {ι : Type*} [Fintype ι] {S : ℝ × X → ℝ} {q₀ : X}
    (hS : ContDiffAt ℝ 3 S ((0:ℝ), q₀)) {w : X → ℝ}
    (hw : ∀ᶠ q in 𝓝 q₀, HasDerivAt (fun t => S (t, q)) (w q) 0) (a c : ι → X) :
    HasDerivAt (fun t => fun i j => fderiv ℝ (fderiv ℝ S) (t, q₀) (0, a i) (0, c j))
      (fun i j => fderiv ℝ (fderiv ℝ w) q₀ (a i) (c j)) 0 := by
  rw [hasDerivAt_pi]; intro i
  rw [hasDerivAt_pi]; intro j
  exact hasDerivAt_mixed hS hw (a i) (c j)

/-- **`d/dt log |det (mixed Hessian)| = tr (S⁻¹ · mixed Hessian of ∂_t S)`** -/
theorem hasDerivAt_log_det_mixed {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ℝ × X → ℝ}
    {q₀ : X} (hS : ContDiffAt ℝ 3 S ((0:ℝ), q₀)) {w : X → ℝ}
    (hw : ∀ᶠ q in 𝓝 q₀, HasDerivAt (fun t => S (t, q)) (w q) 0) (a c : ι → X)
    (h0 : (Matrix.of fun i j => fderiv ℝ (fderiv ℝ S) ((0:ℝ), q₀) (0, a i) (0, c j)).det ≠ 0) :
    HasDerivAt (fun t => Real.log |(Matrix.of fun i j =>
        fderiv ℝ (fderiv ℝ S) (t, q₀) (0, a i) (0, c j)).det|)
      (Matrix.trace ((Matrix.of fun i j => fderiv ℝ (fderiv ℝ S) ((0:ℝ), q₀) (0, a i) (0, c j))⁻¹ *
        Matrix.of fun i j => fderiv ℝ (fderiv ℝ w) q₀ (a i) (c j))) 0 := by
  exact hasDerivAt_log_det (hasDerivAt_mixed_matrix hS hw a c) h0

/-- **Derivative of the log-amplitude.**  `Γ(t, q)` of class `C³`, positive,
`∂_t Γ(0, q) = u(q)` near `q₀`; `S(t)` the mixed Hessian of `Σ = Γ²/2` along `(a_i)`, `(c_j)`;
the amplitude `A₀(t) = κ |det S(t)|^{1/2} / Γ(t, q₀)`.  Then
`d/dt log A₀ = ½ tr(S(0)⁻¹ ∂∂(Γ₀ u)) - u(q₀)/Γ(0, q₀)`. -/
theorem hasDerivAt_log_amp {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : ℝ × X → ℝ} {q₀ : X}
    (hΓ : ContDiffAt ℝ 3 Γ ((0:ℝ), q₀)) (hpos : 0 < Γ ((0:ℝ), q₀)) {u : X → ℝ}
    (hu : ∀ᶠ q in 𝓝 q₀, HasDerivAt (fun t => Γ (t, q)) (u q) 0) (a c : ι → X)
    (h0 : (Matrix.of fun i j =>
      fderiv ℝ (fderiv ℝ fun p => Γ p ^ 2 / 2) ((0:ℝ), q₀) (0, a i) (0, c j)).det ≠ 0)
    {A₀ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hA : ∀ᶠ t in 𝓝 (0:ℝ), A₀ t = κ * √|(Matrix.of fun i j =>
      fderiv ℝ (fderiv ℝ fun p => Γ p ^ 2 / 2) (t, q₀) (0, a i) (0, c j)).det| / Γ (t, q₀)) :
    HasDerivAt (fun t => Real.log (A₀ t))
      ((1 / 2) * Matrix.trace ((Matrix.of fun i j =>
        fderiv ℝ (fderiv ℝ fun p => Γ p ^ 2 / 2) ((0:ℝ), q₀) (0, a i) (0, c j))⁻¹ *
          Matrix.of fun i j => fderiv ℝ (fderiv ℝ fun q => Γ ((0:ℝ), q) * u q) q₀ (a i) (c j))
        - u q₀ / Γ ((0:ℝ), q₀)) 0 := by
  set Sg : ℝ × X → ℝ := fun p => Γ p ^ 2 / 2 with hSg
  have hS3 : ContDiffAt ℝ 3 Sg ((0:ℝ), q₀) := (hΓ.pow 2).div_const 2
  have hw : ∀ᶠ q in 𝓝 q₀, HasDerivAt (fun t => Sg (t, q)) (Γ ((0:ℝ), q) * u q) 0 := by
    filter_upwards [hu] with q hq
    have := (hq.pow 2).div_const 2
    convert this using 1
    simp; ring
  have hL := hasDerivAt_log_det_mixed hS3 hw a c h0
  set D : ℝ → ℝ := fun t => (Matrix.of fun i j =>
      fderiv ℝ (fderiv ℝ Sg) (t, q₀) (0, a i) (0, c j)).det
  -- `Γ(t, q₀)` near `0`
  have hγ : HasDerivAt (fun t => Γ (t, q₀)) (u q₀) 0 := hu.self_of_nhds
  have hlogΓ := hγ.log hpos.ne'
  have hD0 : D 0 ≠ 0 := h0
  -- `log A₀ = log κ + ½ log |D| - log Γ` near `0`
  have hpos' : ∀ᶠ t in 𝓝 (0:ℝ), 0 < Γ (t, q₀) :=
    hγ.continuousAt.eventually (lt_mem_nhds hpos)
  have hDne : ∀ᶠ t in 𝓝 (0:ℝ), D t ≠ 0 := by
    have hcM := (hasDerivAt_mixed_matrix hS3 hw a c).continuousAt
    have hcont : ContinuousAt D 0 :=
      (differentiable_detF (ι := ι)).continuous.continuousAt.comp hcM
    exact hcont.eventually_ne hD0
  have heq : (fun t => Real.log (A₀ t)) =ᶠ[𝓝 (0:ℝ)]
      fun t => Real.log κ + (1 / 2) * Real.log |D t| - Real.log (Γ (t, q₀)) := by
    filter_upwards [hA, hpos', hDne] with t hAt hΓt hDt
    rw [hAt, Real.log_div (by positivity) hΓt.ne', Real.log_mul hκ.ne'
      (Real.sqrt_pos.mpr (abs_pos.mpr hDt)).ne', Real.log_sqrt (abs_nonneg _)]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have := ((hL.const_mul (1 / 2)).const_add (Real.log κ)).sub hlogΓ
  convert this using 1

end InverseProblemsLean.LinAlg
