import InverseProblemsLean.ODE.C2
import InverseProblemsLean.ODE.Param
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Higher regularity of flows: a `C^{k+1}` compactly supported field has a `C^k` flow

Induction on `k`.  The step uses the augmented system `ż = V z`, `δ̇ = DV(z) δ` on `E × E`,
multiplied by a bump function of `δ` (so that it is again `C^{k+1}` with compact support);
for small `δ` its flow is `(φ_t a, Dφ_t(a) δ)`, so `a ↦ Dφ_t(a) w` is `C^k` for every `w`,
hence `Dφ_t` is `C^k` (finite dimension) and `φ_t` is `C^{k+1}`.
-/

open Set Filter Topology Real
open scoped NNReal

namespace InverseProblemsLean.ODE

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- uniqueness of solutions for a Lipschitz field -/
lemma sol_unique {V : E → E} {K : ℝ≥0} (hV : LipschitzWith K V) {T : ℝ} {f g : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T)) (hf' : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (V (f t)) (Ici t) t)
    (hg : ContinuousOn g (Icc 0 T)) (hg' : ∀ t ∈ Ico 0 T, HasDerivWithinAt g (V (g t)) (Ici t) t)
    (h0 : f 0 = g 0) : ∀ t ∈ Icc 0 T, f t = g t :=
  fun t ht => ODE_solution_unique (v := fun _ => V) (fun _ => hV) hf hf' hg hg' h0 ht

/-- the derivative of any solution family of a `C²` compactly supported field -/
lemma flow_deriv {V : E → E} (hV : ContDiff ℝ 2 V) (hs : HasCompactSupport V) {T : ℝ}
    (hT : 0 ≤ T) {φ : ℝ → E → E} (hφ0 : ∀ a, φ 0 a = a) (hφc : ∀ a, Continuous fun t => φ t a)
    (hφd : ∀ a, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => φ t a) (V (φ t a)) (Ici t) t)
    (a : E) : ∃ J : ℝ → E →L[ℝ] E, J 0 = ContinuousLinearMap.id ℝ E ∧ Continuous J ∧
        (∀ t ∈ Ico 0 T, HasDerivWithinAt J ((fderiv ℝ V (φ t a)).comp (J t)) (Ici t) t) ∧
        ∀ t ∈ Icc 0 T, HasFDerivAt (φ t) (J t) a := by
  obtain ⟨φ', h0', hc', hd', hJ'⟩ := flow_C1_of_cs hV hs hT
  obtain ⟨K, hK⟩ := hV.lipschitzWith_of_hasCompactSupport hs (by norm_num)
  have heq : ∀ t ∈ Icc 0 T, φ t = φ' t := by
    intro t ht; funext b
    exact sol_unique hK (hφc b).continuousOn (hφd b) (hc' b).continuousOn (hd' b)
      (by rw [hφ0, h0']) t ht
  obtain ⟨J, hJ0, hJc, hJd, hJ⟩ := hJ' a
  refine ⟨J, hJ0, hJc, fun t ht => ?_, fun t ht => ?_⟩
  · rw [heq t (Ico_subset_Icc_self ht)]; exact hJd t ht
  · rw [heq t ht]; exact hJ t ht

omit [FiniteDimensional ℝ E] in
/-- Grönwall bound for the linearised flow -/
lemma var_bound {V : E → E} {L : ℝ} (hL : ∀ z, ‖fderiv ℝ V z‖ ≤ L) {T : ℝ} {φ : ℝ → E}
    {J : ℝ → E →L[ℝ] E} (hJc : Continuous J)
    (hJd : ∀ t ∈ Ico 0 T, HasDerivWithinAt J ((fderiv ℝ V (φ t)).comp (J t)) (Ici t) t)
    (δ : E) : ∀ t ∈ Icc 0 T, ‖J t δ‖ ≤ ‖J 0 δ‖ * exp (L * t) := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => J t δ) (ε := 0)
    (K := L) (δ := ‖J 0 δ‖)
    ((ContinuousLinearMap.apply ℝ E δ).continuous.comp hJc).continuousOn
    (fun t ht => by
      have := (hJd t ht).clm_apply (hasDerivWithinAt_const t _ δ)
      simpa using this)
    le_rfl (fun t _ => by
      simp only [ContinuousLinearMap.comp_apply, add_zero]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hL _))
  intro t ht
  have := h t ht
  rwa [gronwallBound_ε0, sub_zero] at this

/-- the augmented (cut-off variational) field on `E × E` -/
noncomputable def augV (V : E → E) (β : E → ℝ) (q : E × E) : E × E :=
  β q.2 • (V q.1, fderiv ℝ V q.1 q.2)

omit [FiniteDimensional ℝ E] in
lemma contDiff_augV {V : E → E} {β : E → ℝ} {m : WithTop ℕ∞} (hV : ContDiff ℝ (m + 1) V)
    (hβ : ContDiff ℝ m β) : ContDiff ℝ m (augV V β) := by
  have hDV : ContDiff ℝ m (fderiv ℝ V) := hV.fderiv_right le_rfl
  unfold augV
  exact (hβ.comp contDiff_snd).smul ((hV.of_le le_self_add |>.comp contDiff_fst).prodMk
    ((hDV.comp contDiff_fst).clm_apply contDiff_snd))

lemma hasCompactSupport_augV {V : E → E} {β : E → ℝ} (hV : HasCompactSupport V)
    (hβ : HasCompactSupport β) : HasCompactSupport (augV V β) := by
  refine HasCompactSupport.intro (hV.prod hβ) fun q hq => ?_
  unfold augV
  by_cases h2 : q.2 ∈ tsupport β
  · have h1 : q.1 ∉ tsupport V := fun h1 => hq ⟨h1, h2⟩
    have hV0 : V q.1 = 0 := image_eq_zero_of_notMem_tsupport h1
    have hD0 : fderiv ℝ V q.1 = 0 := by
      by_contra hne
      exact h1 (support_fderiv_subset (𝕜 := ℝ) hne)
    simp [hV0, hD0]
  · simp [image_eq_zero_of_notMem_tsupport h2]

end

/-- **flows of `C^{k+1}` compactly supported fields are `C^k`** -/
theorem flow_contDiff (k : ℕ) : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E → E}, ContDiff ℝ ((k : WithTop ℕ∞) + 1) V →
    HasCompactSupport V → ∀ {T : ℝ}, 0 ≤ T → ∀ {φ : ℝ → E → E}, (∀ a, φ 0 a = a) →
    (∀ a, Continuous fun t => φ t a) →
    (∀ a, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => φ t a) (V (φ t a)) (Ici t) t) →
    ∀ t ∈ Icc 0 T, ContDiff ℝ k (φ t) := by
  induction k with
  | zero =>
    intro E _ _ _ V hV hs T hT φ hφ0 hφc hφd t ht
    obtain ⟨K, hK⟩ := hV.lipschitzWith_of_hasCompactSupport hs (by norm_num)
    have hL : LipschitzWith (⟨exp ((K + 1) * T), (exp_pos _).le⟩ : ℝ≥0) (φ t) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      have := flow_param_close hK (W := V) (ε := 0) (fun z => by simp) (hφc a).continuousOn
        (hφd a) (hφc b).continuousOn (hφd b) t ht
      rw [hφ0, hφ0, add_zero] at this
      convert this using 1
      rw [mul_comm]; rfl
    simpa [contDiff_zero] using hL.continuous
  | succ k ih =>
    intro E _ _ _ V hV hs T hT φ hφ0 hφc hφd t ht
    have hk2 : (2 : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) + 1 := by
      push_cast
      exact_mod_cast (by omega : (2 : ℕ) ≤ k + 1 + 1)
    have hV2 : ContDiff ℝ 2 V := hV.of_le hk2
    -- bound on `DV`
    obtain ⟨L, hL⟩ := (hV2.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
      (hs.fderiv (𝕜 := ℝ))
    have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
    -- the augmented field
    let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
    set W := augV V b with hW
    have hVk : ContDiff ℝ ((k : WithTop ℕ∞) + 1 + 1) V := by
      convert hV using 2; push_cast; ring
    have hWc : ContDiff ℝ ((k : WithTop ℕ∞) + 1) W := contDiff_augV hVk b.contDiff
    have hWs : HasCompactSupport W := hasCompactSupport_augV hs b.hasCompactSupport
    have hW1 : ContDiff ℝ 1 W := hWc.of_le le_add_self
    obtain ⟨LW, hLW⟩ := (hW1.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
      (hWs.fderiv (𝕜 := ℝ))
    have hLW0 : 0 ≤ LW := (norm_nonneg _).trans (hLW 0)
    obtain ⟨KW, hKW⟩ := hW1.lipschitzWith_of_hasCompactSupport hWs (by norm_num)
    obtain ⟨ψ, hψ0, hψc, hψd⟩ := flow_exists (V := W) (DV := fderiv ℝ W) (L := ⟨LW, hLW0⟩)
      (fun x => ((hW1.differentiable (by norm_num)) x).hasFDerivAt) (fun x => hLW x) hT
    have hψk := ih hWc hWs hT hψ0 hψc hψd t ht
    -- the derivative of `φ t` and its bound
    set r := exp (-(L * T)) with hr
    have hr0 : 0 < r := exp_pos _
    have hpair : ∀ a δ, ‖δ‖ ≤ r → ψ t (a, δ) = (φ t a, fderiv ℝ (φ t) a δ) := by
      intro a δ hδ
      obtain ⟨J, hJ0, hJc, hJd, hJ⟩ := flow_deriv hV2 hs hT hφ0 hφc hφd a
      have hJb := var_bound hL hJc hJd δ
      have hsmall : ∀ s ∈ Icc 0 T, ‖J s δ‖ ≤ 1 := by
        intro s hs'
        refine (hJb s hs').trans ?_
        rw [hJ0, ContinuousLinearMap.id_apply]
        calc ‖δ‖ * exp (L * s) ≤ r * exp (L * T) := by
              gcongr
              exact hs'.2
          _ = 1 := by rw [hr, ← exp_add]; simp
      have hsol : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun s => ((φ s a, J s δ) : E × E))
          (W (φ s a, J s δ)) (Ici s) s := by
        intro s hs'
        have h1 := hφd a s hs'
        have h2 := (hJd s hs').clm_apply (hasDerivWithinAt_const s _ δ)
        have hb1 : b (J s δ) = 1 := b.one_of_mem_closedBall (by
          simpa using hsmall s (Ico_subset_Icc_self hs'))
        have := h1.prodMk h2
        convert this using 1
        simp [hW, augV, hb1]
      have hu := sol_unique hKW (hψc (a, δ)).continuousOn (hψd (a, δ))
        ((hφc a).prodMk ((ContinuousLinearMap.apply ℝ E δ).continuous.comp hJc)).continuousOn
        hsol (by rw [hψ0, hφ0]; simp [hJ0]) t ht
      rw [hu, (hJ t ht).fderiv]
      rfl
    -- `a ↦ Dφ_t(a) w` is `C^k`
    have hcw : ∀ w, ContDiff ℝ k fun a => fderiv ℝ (φ t) a w := by
      intro w
      set c := r / (‖w‖ + 1) with hc
      have hc0 : 0 < c := by positivity
      have hcw : ‖c • w‖ ≤ r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0, hc, div_mul_eq_mul_div,
          div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg w]
      have heq : (fun a => fderiv ℝ (φ t) a w) = fun a => c⁻¹ • (ψ t (a, c • w)).2 := by
        funext a
        rw [hpair a _ hcw, map_smul, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
      rw [heq]
      exact contDiff_const.smul (contDiff_snd.comp (hψk.comp
        (contDiff_id.prodMk contDiff_const)))
    have hdiff : Differentiable ℝ (φ t) := fun a => by
      obtain ⟨J, -, -, -, hJ⟩ := flow_deriv hV2 hs hT hφ0 hφc hφd a
      exact (hJ t ht).differentiableAt
    have hfd : ContDiff ℝ k (fderiv ℝ (φ t)) := contDiff_clm_apply_iff.mpr hcw
    push_cast
    exact contDiff_succ_iff_fderiv.mpr ⟨hdiff, by simp, hfd⟩

end InverseProblemsLean.ODE
