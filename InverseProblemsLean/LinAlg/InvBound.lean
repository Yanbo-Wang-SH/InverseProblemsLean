import InverseProblemsLean.LinAlg.BdOn
import InverseProblemsLean.ODE.IFT
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Uniform bounds for the derivatives of an inverse map

If `E(G p) = p` on an open set `W`, `G` is continuous there, `|det DE| ≥ c` at the points
`G p` and `‖D^iE‖ ≤ C` (`1 ≤ i ≤ K + 1`), then `G` is `C^{K+1}` on `W` and
`‖D^iG‖ ≤ B(K, C, c)` for `1 ≤ i ≤ K + 1` (`inverse_bound`).  Induction through
`DG = (DE)⁻¹ ∘ G`, with the bounds of `A ↦ A⁻¹` on `{‖A‖ ≤ C, |det A| ≥ c}` from compactness.
-/

open Set Filter Topology
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.LinAlg

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

lemma isUnit_of_det_ne_zero {A : X →L[ℝ] X} (h : LinearMap.det (A : X →ₗ[ℝ] X) ≠ 0) :
    IsUnit A := by
  have hu : IsUnit (A : X →ₗ[ℝ] X) :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  have hinj : Function.Injective A := LinearMap.ker_eq_bot.1 ((LinearMap.isUnit_iff_ker_eq_bot _).1 hu)
  set e : X ≃L[ℝ] X := (LinearEquiv.ofInjectiveEndo (A : X →ₗ[ℝ] X) hinj).toContinuousLinearEquiv
  refine ⟨(ContinuousLinearEquiv.unitsEquiv ℝ X).symm e, ?_⟩
  ext x; rfl

/-- `A ↦ A⁻¹` is smooth on `{det ≠ 0}` -/
lemma contDiffOn_inverse :
    ContDiffOn ℝ ∞ (Ring.inverse : (X →L[ℝ] X) → (X →L[ℝ] X))
      {A | LinearMap.det (A : X →ₗ[ℝ] X) ≠ 0} := by
  intro A hA
  obtain ⟨u, rfl⟩ := isUnit_of_det_ne_zero hA
  exact (contDiffAt_ringInverse ℝ u).contDiffWithinAt

/-- **uniform bounds for an inverse map** -/
theorem inverse_bound (K : ℕ) {C c : ℝ} (hc : 0 < c) : ∃ B : ℝ, ∀ (Et Gt : X → X) (S W : Set X),
    IsOpen S → IsOpen W → ContDiffOn ℝ ((K : WithTop ℕ∞) + 1) Et S →
    (∀ i, 1 ≤ i → i ≤ K + 1 → ∀ a ∈ S, ‖iteratedFDeriv ℝ i Et a‖ ≤ C) →
    MapsTo Gt W S → ContinuousOn Gt W → (∀ p ∈ W, Et (Gt p) = p) →
    (∀ p ∈ W, c ≤ |LinearMap.det ((fderiv ℝ Et (Gt p) : X →L[ℝ] X) : X →ₗ[ℝ] X)|) →
    ContDiffOn ℝ ((K : WithTop ℕ∞) + 1) Gt W ∧
    ∀ i, 1 ≤ i → i ≤ K + 1 → ∀ p ∈ W, ‖iteratedFDeriv ℝ i Gt p‖ ≤ B := by
  -- bounds for `A ↦ A⁻¹`
  set u : Set (X →L[ℝ] X) := {A | LinearMap.det (A : X →ₗ[ℝ] X) ≠ 0} with hu
  have hdetc : Continuous fun A : X →L[ℝ] X => LinearMap.det (A : X →ₗ[ℝ] X) :=
    ContinuousLinearMap.continuous_det
  have huo : IsOpen u := isOpen_ne_fun hdetc continuous_const
  set t : Set (X →L[ℝ] X) := {A | ‖A‖ < C + 1 ∧ c / 2 < |LinearMap.det (A : X →ₗ[ℝ] X)|} with ht
  set tc : Set (X →L[ℝ] X) := {A | ‖A‖ ≤ C + 1 ∧ c / 2 ≤ |LinearMap.det (A : X →ₗ[ℝ] X)|}
    with htc
  have hto : IsOpen t := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const hdetc.abs)
  have htcc : IsClosed tc := (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const hdetc.abs)
  have htt : t ⊆ tc := fun A hA => ⟨hA.1.le, hA.2.le⟩
  have htcb : Bornology.IsBounded tc :=
    (Metric.isBounded_closedBall (x := (0 : X →L[ℝ] X)) (r := C + 1)).subset fun A hA => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hA.1
  have htcu : tc ⊆ u := fun A hA => by
    have : 0 < |LinearMap.det (A : X →ₗ[ℝ] X)| := lt_of_lt_of_le (half_pos hc) hA.2
    exact abs_pos.1 this
  obtain ⟨CI, hCI⟩ := BdOn.of_compact huo hto ((htcb.subset htt).isCompact_closure)
    ((closure_minimal htt htcc).trans htcu) contDiffOn_inverse K
  -- the recursion for the constants
  let bnd : ℕ → ℝ := fun m => Nat.rec (max CI 0) (fun m b => max b (((m + 1).factorial : ℝ) *
    max CI 0 * max 1 (((m + 1).factorial : ℝ) * max C 0 * max 1 b ^ (m + 1)) ^ (m + 1))) m
  have hb0 : bnd 0 = max CI 0 := rfl
  have hbs : ∀ m, bnd (m + 1) = max (bnd m) (((m + 1).factorial : ℝ) * max CI 0 *
      max 1 (((m + 1).factorial : ℝ) * max C 0 * max 1 (bnd m) ^ (m + 1)) ^ (m + 1)) :=
    fun m => rfl
  refine ⟨bnd K, ?_⟩
  intro Et Gt S W hSo hWo hEc hEb hmap hGc hEG hdet
  -- smoothness and the derivative of `Gt`
  have hloc : ∀ p ∈ W, ContDiffAt ℝ ((K : WithTop ℕ∞) + 1) Gt p ∧
      fderiv ℝ Gt p = Ring.inverse (fderiv ℝ Et (Gt p)) := by
    intro p hp
    have ha : Gt p ∈ S := hmap hp
    have hEa : ContDiffAt ℝ ((K : WithTop ℕ∞) + 1) Et (Gt p) := hEc.contDiffAt (hSo.mem_nhds ha)
    have hdne : LinearMap.det ((fderiv ℝ Et (Gt p) : X →L[ℝ] X) : X →ₗ[ℝ] X) ≠ 0 :=
      abs_pos.1 (lt_of_lt_of_le hc (hdet p hp))
    obtain ⟨v, hv⟩ := isUnit_of_det_ne_zero hdne
    set e : X ≃L[ℝ] X := ContinuousLinearEquiv.unitsEquiv ℝ X v with he
    have hev : (e : X →L[ℝ] X) = fderiv ℝ Et (Gt p) := by rw [← hv]; rfl
    have hEd : HasFDerivAt Et (e : X →L[ℝ] X) (Gt p) := by
      rw [hev]; exact (hEa.differentiableAt (by simp)).hasFDerivAt
    have hGcp : ContinuousAt Gt p := hGc.continuousAt (hWo.mem_nhds hp)
    have hfg : ∀ᶠ y in 𝓝 p, Et (Gt y) = y :=
      Filter.eventually_of_mem (hWo.mem_nhds hp) fun y hy => hEG y hy
    have hp' : Et (Gt p) = p := hEG p hp
    refine ⟨?_, ?_⟩
    · have := ODE.contDiffAt_local_inverse hEa hEd (by simp) (g := Gt) (by rw [hp']; exact hGcp)
        (by rw [hp']) (by rw [hp']; exact hfg)
      rwa [hp'] at this
    · have hGd := HasFDerivAt.of_local_left_inverse hGcp (f := Et) (f' := e) hEd hfg
      rw [hGd.fderiv, ← hv]
      simp only [Ring.inverse_unit]
      rfl
  have hGcd : ContDiffOn ℝ ((K : WithTop ℕ∞) + 1) Gt W := fun p hp =>
    (hloc p hp).1.contDiffWithinAt
  refine ⟨hGcd, ?_⟩
  -- the derivative of `Et` and its bounds
  have hDE : ContDiffOn ℝ K (fderiv ℝ Et) S :=
    (hEc.fderiv_of_isOpen hSo (m := K) le_rfl)
  have hDEb : ∀ l ≤ K, ∀ a ∈ S, ‖iteratedFDerivWithin ℝ l (fderiv ℝ Et) S a‖ ≤ max C 0 := by
    intro l hl a ha
    rw [iteratedFDerivWithin_of_isOpen l hSo ha, norm_iteratedFDeriv_fderiv]
    exact (hEb (l + 1) (by omega) (by omega) a ha).trans (le_max_left _ _)
  have hval : ∀ p ∈ W, fderiv ℝ Et (Gt p) ∈ t := by
    intro p hp
    refine ⟨?_, ?_⟩
    · have := hEb 1 le_rfl (by omega) (Gt p) (hmap hp)
      rw [norm_iteratedFDeriv_one] at this; linarith
    · linarith [hdet p hp, half_lt_self hc]
  -- induction
  have key : ∀ m ≤ K, ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ p ∈ W, ‖iteratedFDeriv ℝ i Gt p‖ ≤ bnd m := by
    intro m
    induction m with
    | zero =>
      intro _ i hi1 hi2 p hp
      obtain rfl : i = 1 := by omega
      rw [norm_iteratedFDeriv_one, (hloc p hp).2, hb0]
      have := hCI.2 0 (by omega) _ (hval p hp)
      rw [norm_iteratedFDerivWithin_zero] at this
      exact this.trans (le_max_left _ _)
    | succ m ih =>
      intro hmK i hi1 hi2 p hp
      have ihm := ih (by omega)
      rw [hbs]
      rcases Nat.lt_or_ge i (m + 2) with hlt | hge
      · exact (ihm i hi1 (by omega) p hp).trans (le_max_left _ _)
      obtain rfl : i = m + 2 := by omega
      refine le_trans ?_ (le_max_right _ _)
      -- `D^{m+2}G = D^{m+1}(Inv ∘ DE ∘ G)`
      have hGm : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) Gt W :=
        hGcd.of_le (by exact_mod_cast (by omega : m + 1 ≤ K + 1))
      have hDEm : BdOn S (m + 1) (max C 0) (fderiv ℝ Et) :=
        ⟨hDE.of_le (by exact_mod_cast hmK), fun l hl a ha => hDEb l (by omega) a ha⟩
      have hH := hDEm.comp (le_max_right _ _) hGm
        (fun j hj1 hj2 x hx => by
          rw [iteratedFDerivWithin_of_isOpen j hWo hx]; exact ihm j hj1 hj2 x hx)
        hWo.uniqueDiffOn hSo.uniqueDiffOn hmap
      have hI : BdOn t (m + 1) (max CI 0) (Ring.inverse : (X →L[ℝ] X) → (X →L[ℝ] X)) :=
        (hCI.mono_K hmK).mono (le_max_left _ _)
      have hcomp := hI.comp (le_max_right _ _) hH.1 (fun j hj1 hj2 x hx => hH.2 j hj2 x hx)
        hWo.uniqueDiffOn hto.uniqueDiffOn (fun x hx => hval x hx)
      have heq : EqOn (fderiv ℝ Gt) (Ring.inverse ∘ (fderiv ℝ Et ∘ Gt)) W := fun x hx =>
        (hloc x hx).2
      have := hcomp.2 (m + 1) le_rfl p hp
      rw [← iteratedFDerivWithin_congr heq hp, iteratedFDerivWithin_of_isOpen _ hWo hp,
        norm_iteratedFDeriv_fderiv] at this
      exact this
  intro i hi1 hi2 p hp
  exact key K le_rfl i hi1 hi2 p hp

/-- an inverse with bounded norm forces `|det| ≥ c > 0` -/
lemma det_lower_of_inv_bound (Λ : ℝ) : ∃ c > 0, ∀ A B : X →L[ℝ] X, A.comp B = 1 → ‖B‖ ≤ Λ →
    c ≤ |LinearMap.det (A : X →ₗ[ℝ] X)| := by
  have hdetc : Continuous fun A : X →L[ℝ] X => LinearMap.det (A : X →ₗ[ℝ] X) :=
    ContinuousLinearMap.continuous_det
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : X →L[ℝ] X) Λ).exists_bound_of_continuousOn
    hdetc.continuousOn
  refine ⟨1 / max M 1, by positivity, fun A B hAB hB => ?_⟩
  have h1 : LinearMap.det (A : X →ₗ[ℝ] X) * LinearMap.det (B : X →ₗ[ℝ] X) = 1 := by
    rw [← LinearMap.det_comp]
    have : ((A : X →ₗ[ℝ] X) ∘ₗ (B : X →ₗ[ℝ] X)) = LinearMap.id := by
      ext x
      have := congrArg (fun T : X →L[ℝ] X => T x) hAB
      simpa using this
    rw [this, LinearMap.det_id]
  have hBb : |LinearMap.det (B : X →ₗ[ℝ] X)| ≤ max M 1 := by
    have := hM B (by rw [Metric.mem_closedBall, dist_zero_right]; exact hB)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hB0 : 0 < |LinearMap.det (B : X →ₗ[ℝ] X)| := by
    refine abs_pos.2 fun h0 => ?_
    rw [h0, mul_zero] at h1; exact zero_ne_one h1
  have habs : |LinearMap.det (A : X →ₗ[ℝ] X)| * |LinearMap.det (B : X →ₗ[ℝ] X)| = 1 := by
    rw [← abs_mul, h1, abs_one]
  rw [div_le_iff₀ (by positivity)]
  calc 1 = |LinearMap.det (A : X →ₗ[ℝ] X)| * |LinearMap.det (B : X →ₗ[ℝ] X)| := habs.symm
    _ ≤ |LinearMap.det (A : X →ₗ[ℝ] X)| * max M 1 := by gcongr

end InverseProblemsLean.LinAlg
