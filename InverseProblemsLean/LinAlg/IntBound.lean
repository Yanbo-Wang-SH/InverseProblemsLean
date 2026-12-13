import InverseProblemsLean.LinAlg.BdOn
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Uniform bounds for parametric integrals over `[0, 1]`

If `g` is `C^K` on an open set `U ⊇ s × [0, 1]` and the derivatives of `q ↦ g(q, σ)` of order
`≤ K` are bounded by `C` on `s × [0, 1]`, then `p ↦ ∫₀¹ g(p, σ) dσ` is in `BdOn s K C`
(`integral_bdOn`): the derivatives pass under the integral.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.LinAlg

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- the partial derivatives in the first variable -/
noncomputable def pdx (g : X × ℝ → Y) (i : ℕ) (z : X × ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin i => X) Y :=
  iteratedFDeriv ℝ i (fun q => g (q, z.2)) z.1

lemma hasFDerivAt_pair (σ : ℝ) (q : X) :
    HasFDerivAt (fun q : X => ((q, σ) : X × ℝ)) (ContinuousLinearMap.inl ℝ X ℝ) q := by
  have := (ContinuousLinearMap.inl ℝ X ℝ).hasFDerivAt (x := q)
  refine (this.add_const ((0 : X), σ)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun x => by simp

lemma contDiffOn_pdx {g : X × ℝ → Y} {U : Set (X × ℝ)} (hU : IsOpen U) {K : ℕ}
    (hg : ContDiffOn ℝ K g U) : ∀ i ≤ K, ContDiffOn ℝ (K - i : ℕ) (pdx g i) U := by
  intro i
  induction i with
  | zero =>
    intro _
    have : pdx g 0 = (continuousMultilinearCurryFin0 ℝ X Y).symm ∘ g := by
      funext z; simp [pdx, iteratedFDeriv_zero_eq_comp]
    rw [this, Nat.sub_zero]
    exact (continuousMultilinearCurryFin0 ℝ X Y).symm.contDiff.comp_contDiffOn hg
  | succ i ih =>
    intro hi
    have hih := ih (by omega)
    have hK : ((K - i : ℕ) : WithTop ℕ∞) = ((K - (i + 1) : ℕ) : WithTop ℕ∞) + 1 := by
      have : K - i = K - (i + 1) + 1 := by omega
      rw [this]; push_cast; rfl
    rw [hK] at hih
    have hD : ContDiffOn ℝ (K - (i + 1) : ℕ) (fderiv ℝ (pdx g i)) U :=
      hih.fderiv_of_isOpen hU le_rfl
    have heq : EqOn (pdx g (i + 1)) (fun z => (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (i + 1) => X) Y).symm ((fderiv ℝ (pdx g i) z).comp
          (ContinuousLinearMap.inl ℝ X ℝ))) U := by
      intro z hz
      have hd : DifferentiableAt ℝ (pdx g i) z :=
        (hih.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      have hc : HasFDerivAt (fun q => pdx g i (q, z.2))
          ((fderiv ℝ (pdx g i) z).comp (ContinuousLinearMap.inl ℝ X ℝ)) z.1 := by
        have := hd.hasFDerivAt.comp z.1 (hasFDerivAt_pair z.2 z.1)
        exact this
      simp only [pdx]
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      congr 1
      exact hc.fderiv
    refine ContDiffOn.congr ?_ heq
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => X) Y).symm.contDiff.comp_contDiffOn
      (hD.clm_comp contDiffOn_const)

universe u v

/-- the partial derivative in the first variable -/
noncomputable def pd1 {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (h : X × ℝ → Z) (z : X × ℝ) : X →L[ℝ] Z :=
  fderiv ℝ (fun q => h (q, z.2)) z.1

lemma contDiffOn_pd1 {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {h : X × ℝ → Z} {U : Set (X × ℝ)} (hU : IsOpen U)
    {K : ℕ} (hh : ContDiffOn ℝ (K + 1 : ℕ) h U) : ContDiffOn ℝ K (pd1 h) U := by
  have hD : ContDiffOn ℝ K (fderiv ℝ h) U :=
    hh.fderiv_of_isOpen hU (by push_cast; exact le_rfl)
  refine (hD.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inl ℝ X ℝ))).congr fun z hz => ?_
  have hd : DifferentiableAt ℝ h z := (hh.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp z.1 (hasFDerivAt_pair z.2 z.1)).fderiv

lemma integral_bd_aux {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {s : Set X} {U : Set (X × ℝ)} (hs : IsOpen s) (hU : IsOpen U)
    (hsU : ∀ p ∈ s, ∀ σ ∈ Icc (0:ℝ) 1, (p, σ) ∈ U) (K : ℕ) :
    ∀ {Z : Type (max u v)} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {h : X × ℝ → Z} {C : ℝ}, ContDiffOn ℝ K h U →
    (∀ i ≤ K, ∀ p ∈ s, ∀ σ ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ i (fun q => h (q, σ)) p‖ ≤ C) →
    ∀ i ≤ K, ∀ p ∈ s, ‖iteratedFDeriv ℝ i (fun p => ∫ σ in Ioc (0:ℝ) 1, h (p, σ)) p‖ ≤ C := by
  have hsub : s ×ˢ Icc (0:ℝ) 1 ⊆ U := fun z hz => hsU z.1 hz.1 z.2 hz.2
  induction K with
  | zero =>
    intro Z _ _ _ h C hh hb i hi p hp
    obtain rfl : i = 0 := by omega
    rw [norm_iteratedFDeriv_zero]
    have hb' : ∀ σ ∈ Ioc (0:ℝ) 1, ‖h (p, σ)‖ ≤ C := fun σ hσ => by
      have := hb 0 le_rfl p hp σ ⟨hσ.1.le, hσ.2⟩
      rwa [norm_iteratedFDeriv_zero] at this
    calc ‖∫ σ in Ioc (0:ℝ) 1, h (p, σ)‖ ≤ C * (volume (Ioc (0:ℝ) 1)).toReal :=
          norm_setIntegral_le_of_norm_le_const (by simp) hb'
      _ = C := by simp
  | succ K ih =>
    intro Z _ _ _ h C hh hb i hi p hp
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      exact ih (h := h) (hh.of_le (by exact_mod_cast Nat.le_succ K))
        (fun j hj q hq σ hσ => hb j (by omega) q hq σ hσ) 0 (by omega) p hp
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    -- the derivative of the integral
    have hder : ∀ q ∈ s, HasFDerivAt (fun p => ∫ σ in Ioc (0:ℝ) 1, h (p, σ))
        (∫ σ in Ioc (0:ℝ) 1, pd1 h (q, σ)) q := by
      intro q hq
      have hc1 : ContDiffOn ℝ 1 (Function.uncurry fun (q : X) (σ : ℝ) => h (q, σ))
          (s ×ˢ Icc (0:ℝ) 1) :=
        (hh.mono hsub).of_le (by exact_mod_cast (by omega : 1 ≤ K + 1))
      exact hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume)
        (f := fun (q : X) (σ : ℝ) => h (q, σ)) (hs.mem_nhds hq) isCompact_Icc (by simp)
        Ioc_subset_Icc_self hc1
    have hev : fderiv ℝ (fun p => ∫ σ in Ioc (0:ℝ) 1, h (p, σ)) =ᶠ[𝓝 p]
        fun q => ∫ σ in Ioc (0:ℝ) 1, pd1 h (q, σ) :=
      Filter.eventually_of_mem (hs.mem_nhds hp) fun q hq => (hder q hq).fderiv
    rw [← norm_iteratedFDeriv_fderiv, (hev.iteratedFDeriv ℝ j).self_of_nhds]
    have hpd : ContDiffOn ℝ K (pd1 h) U := contDiffOn_pd1 hU hh
    refine ih (Z := X →L[ℝ] Z) (h := pd1 h) hpd (fun l hl q hq σ hσ => ?_) j (by omega) p hp
    have : (fun q' => pd1 h (q', σ)) = fderiv ℝ (fun q => h (q, σ)) := rfl
    rw [this, norm_iteratedFDeriv_fderiv]
    exact hb (l + 1) (by omega) q hq σ hσ

/-- **derivatives under the integral, with bounds** -/
theorem integral_bdOn {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {g : X × ℝ → Y} {s : Set X} {U : Set (X × ℝ)} {K : ℕ} {C : ℝ}
    (hs : IsOpen s) (hU : IsOpen U) (hsU : ∀ p ∈ s, ∀ σ ∈ Icc (0:ℝ) 1, (p, σ) ∈ U)
    (hg : ContDiffOn ℝ K g U)
    (hb : ∀ i ≤ K, ∀ p ∈ s, ∀ σ ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ i (fun q => g (q, σ)) p‖ ≤ C) :
    BdOn s K C (fun p => ∫ σ in (0:ℝ)..1, g (p, σ)) := by
  have hsub : s ×ˢ Icc (0:ℝ) 1 ⊆ U := fun z hz => hsU z.1 hz.1 z.2 hz.2
  have hsm : ContDiffOn ℝ K (fun p => ∫ σ in (0:ℝ)..1, g (p, σ)) s := by
    have h1 : ContDiffOn ℝ ((K : ℕ∞) : WithTop ℕ∞) (Function.uncurry fun (p : X) (σ : ℝ) => g (p, σ))
        (s ×ˢ uIcc (0:ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; exact hg.mono hsub
    exact h1.parametric_intervalIntegral (μ := volume) hs
  have heq : (fun p => ∫ σ in (0:ℝ)..1, g (p, σ)) = fun p => ∫ σ in Ioc (0:ℝ) 1, g (p, σ) := by
    funext p; exact intervalIntegral.integral_of_le zero_le_one
  refine ⟨hsm, fun i hi p hp => ?_⟩
  rw [iteratedFDerivWithin_of_isOpen i hs hp, heq]
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    rw [norm_iteratedFDeriv_zero]
    have hb' : ∀ σ ∈ Ioc (0:ℝ) 1, ‖g (p, σ)‖ ≤ C := fun σ hσ => by
      have := hb 0 (Nat.zero_le _) p hp σ ⟨hσ.1.le, hσ.2⟩
      rwa [norm_iteratedFDeriv_zero] at this
    calc ‖∫ σ in Ioc (0:ℝ) 1, g (p, σ)‖ ≤ C * (volume (Ioc (0:ℝ) 1)).toReal :=
          norm_setIntegral_le_of_norm_le_const (by simp) hb'
      _ = C := by simp
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hder : ∀ q ∈ s, HasFDerivAt (fun p => ∫ σ in Ioc (0:ℝ) 1, g (p, σ))
      (∫ σ in Ioc (0:ℝ) 1, pd1 g (q, σ)) q := by
    intro q hq
    have hc1 : ContDiffOn ℝ 1 (Function.uncurry fun (q : X) (σ : ℝ) => g (q, σ))
        (s ×ˢ Icc (0:ℝ) 1) :=
      (hg.mono hsub).of_le (by exact_mod_cast (by omega : 1 ≤ K + 1))
    exact hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume)
      (f := fun (q : X) (σ : ℝ) => g (q, σ)) (hs.mem_nhds hq) isCompact_Icc (by simp)
      Ioc_subset_Icc_self hc1
  have hev : fderiv ℝ (fun p => ∫ σ in Ioc (0:ℝ) 1, g (p, σ)) =ᶠ[𝓝 p]
      fun q => ∫ σ in Ioc (0:ℝ) 1, pd1 g (q, σ) :=
    Filter.eventually_of_mem (hs.mem_nhds hp) fun q hq => (hder q hq).fderiv
  rw [← norm_iteratedFDeriv_fderiv, (hev.iteratedFDeriv ℝ j).self_of_nhds]
  have hpd : ContDiffOn ℝ K (pd1 g) U := contDiffOn_pd1 hU hg
  refine integral_bd_aux hs hU hsU K (Z := X →L[ℝ] Y) (h := pd1 g) hpd
    (fun l hl q hq σ hσ => ?_) j (by omega) p hp
  have : (fun q' => pd1 g (q', σ)) = fderiv ℝ (fun q => g (q, σ)) := rfl
  rw [this, norm_iteratedFDeriv_fderiv]
  exact hb (l + 1) (by omega) q hq σ hσ

end InverseProblemsLean.LinAlg
