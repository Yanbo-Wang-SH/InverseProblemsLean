import InverseProblemsLean.ODE.Ck
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Uniform bounds for the derivatives of flows

If `‖D^iV‖ ≤ M` for `i ≤ k + 1` (`V` compactly supported), the flow satisfies
`‖D^iφ_t‖ ≤ C(k, M)` for `1 ≤ i ≤ k`, `t ∈ [0, 1]` (`flow_bound`).  Quantitative form of
`flow_contDiff`, by the same induction through the cut-off variational system.
-/

open Set Filter Topology Real
open scoped NNReal ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.ODE

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- derivatives of order `≥ 2` of a continuous linear map vanish -/
lemma iteratedFDeriv_clm_eq_zero (L : E →L[ℝ] G) (x : E) {m : ℕ} (hm : 2 ≤ m) :
    iteratedFDeriv ℝ m L x = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := (L : E → G)) (n := n + 1) (x := x)
  have hf : fderiv ℝ (L : E → G) = fun _ => L := funext fun y => L.fderiv
  rw [hf, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero] at h
  exact norm_eq_zero.1 h.symm

lemma norm_iteratedFDeriv_clm_le (L : E →L[ℝ] G) (x : E) (m : ℕ) :
    ‖iteratedFDeriv ℝ m L x‖ ≤ max ‖L x‖ ‖L‖ := by
  rcases Nat.lt_or_ge m 2 with h | h
  · interval_cases m
    · rw [norm_iteratedFDeriv_zero]; exact le_max_left _ _
    · rw [norm_iteratedFDeriv_one, L.fderiv]; exact le_max_right _ _
  · rw [iteratedFDeriv_clm_eq_zero L x h, norm_zero]
    exact (norm_nonneg _).trans (le_max_left _ _)

/-- `D^m(f ∘ L)` for a contraction `L` -/
lemma norm_iteratedFDeriv_comp_contraction {N : WithTop ℕ∞} {f : E → G} (hf : ContDiff ℝ N f)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (L : H →L[ℝ] E) (hL : ‖L‖ ≤ 1)
    (q : H) {m : ℕ} (hm : (m : WithTop ℕ∞) ≤ N) :
    ‖iteratedFDeriv ℝ m (f ∘ L) q‖ ≤ ‖iteratedFDeriv ℝ m f (L q)‖ := by
  rw [L.iteratedFDeriv_comp_right hf q hm]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc ‖iteratedFDeriv ℝ m f (L q)‖ * ∏ _i : Fin m, ‖L‖
      ≤ ‖iteratedFDeriv ℝ m f (L q)‖ * 1 := by
        gcongr
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) hL
    _ = _ := mul_one _

/-- `D^m` of `y ↦ ψ(y, c)` -/
lemma norm_iteratedFDeriv_slice_left {N : WithTop ℕ∞} {ψ : E × E → G} (hψ : ContDiff ℝ N ψ)
    (c y : E) {m : ℕ} (hm : (m : WithTop ℕ∞) ≤ N) :
    ‖iteratedFDeriv ℝ m (fun y => ψ (y, c)) y‖ ≤ ‖iteratedFDeriv ℝ m ψ (y, c)‖ := by
  have h1 : (fun y => ψ (y, c)) = (fun q => ψ (q + (0, c))) ∘ (ContinuousLinearMap.inl ℝ E E) := by
    funext y; simp
  have hψ' : ContDiff ℝ N (fun q => ψ (q + (0, c))) := hψ.comp (contDiff_id.add contDiff_const)
  rw [h1]
  refine (norm_iteratedFDeriv_comp_contraction hψ' _ (ContinuousLinearMap.norm_inl_le_one _ _ _)
    y hm).trans ?_
  rw [iteratedFDeriv_comp_add_right]
  simp

/-- a smooth compactly supported function has uniformly bounded derivatives up to order `K` -/
lemma exists_bound_iteratedFDeriv {K : ℕ} {f : E → G} (hf : ContDiff ℝ K f)
    (hs : HasCompactSupport f) : ∃ B, 0 ≤ B ∧ ∀ i ≤ K, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ B := by
  induction K with
  | zero =>
    obtain ⟨B, hB⟩ := ((hf.continuous_iteratedFDeriv (m := 0) (by simp))).bounded_above_of_compact_support
      (hs.iteratedFDeriv 0)
    refine ⟨max B 0, le_max_right _ _, fun i hi z => ?_⟩
    obtain rfl : i = 0 := by omega
    exact (hB z).trans (le_max_left _ _)
  | succ K ih =>
    obtain ⟨B, hB0, hB⟩ := ih (hf.of_le (by exact_mod_cast Nat.le_succ K))
    obtain ⟨B', hB'⟩ := ((hf.continuous_iteratedFDeriv (m := K + 1) le_rfl)).bounded_above_of_compact_support
      (hs.iteratedFDeriv (K + 1))
    refine ⟨max B B', hB0.trans (le_max_left _ _), fun i hi z => ?_⟩
    rcases Nat.lt_or_ge i (K + 1) with h | h
    · exact (hB i (by omega) z).trans (le_max_left _ _)
    · obtain rfl : i = K + 1 := by omega
      exact (hB' z).trans (le_max_right _ _)

/-- `Σᵢ C(n,i) aᵢ bᵢ ≤ 2ⁿ A B` -/
lemma sum_choose_le {n : ℕ} {a b : ℕ → ℝ} {A B : ℝ} (ha : ∀ i ≤ n, 0 ≤ a i ∧ a i ≤ A)
    (hb : ∀ i ≤ n, 0 ≤ b i ∧ b i ≤ B) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b i ≤ 2 ^ n * (A * B) := by
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b i
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (ha i hi').2 (hb i hi').2 (hb i hi').1
          ((ha i hi').1.trans (ha i hi').2)) (Nat.cast_nonneg _)
    _ = 2 ^ n * (A * B) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n

/-- **derivative bounds for the augmented field** -/
lemma augV_bound {k : ℕ} {V : E → E} (hV : ContDiff ℝ ((k : WithTop ℕ∞) + 2) V) {M : ℝ}
    (hM : 0 ≤ M) (hVb : ∀ i ≤ k + 2, ∀ z, ‖iteratedFDeriv ℝ i V z‖ ≤ M)
    {β : E → ℝ} (hβ : ContDiff ℝ ((k : WithTop ℕ∞) + 1) β) {Bβ : ℝ} (hBβ : 0 ≤ Bβ)
    (hβb : ∀ i ≤ k + 1, ∀ z, ‖iteratedFDeriv ℝ i β z‖ ≤ Bβ)
    (hβs : ∀ z : E, 2 < ‖z‖ → β =ᶠ[𝓝 z] fun _ => 0) :
    ∀ n ≤ k + 1, ∀ q, ‖iteratedFDeriv ℝ n (augV V β) q‖ ≤
      2 ^ (k + 1) * (Bβ * (2 ^ (k + 2) * M)) := by
  intro n hn q
  have hB0 : 0 ≤ 2 ^ (k + 1) * (Bβ * (2 ^ (k + 2) * M)) := by positivity
  by_cases hq : 2 < ‖q.2‖
  · -- the field vanishes near `q`
    have hz : augV V β =ᶠ[𝓝 q] fun _ => 0 := by
      have : ∀ᶠ q' in 𝓝 q, β q'.2 = 0 :=
        (continuous_snd.continuousAt.tendsto).eventually (hβs _ hq)
      filter_upwards [this] with q' hq'
      simp [augV, hq']
    rw [(hz.iteratedFDeriv ℝ n).self_of_nhds]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp [hB0]
    · rw [iteratedFDeriv_const_of_ne h0.ne', Pi.zero_apply, norm_zero]; exact hB0
  push_neg at hq
  have hfst1 : ‖ContinuousLinearMap.fst ℝ E E‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simpa using norm_fst_le q
  have hsnd1 : ‖ContinuousLinearMap.snd ℝ E E‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simpa using norm_snd_le q
  have hnk : (n : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) + 1 := by exact_mod_cast hn
  have hV1 : ContDiff ℝ ((k : WithTop ℕ∞) + 1) V := hV.of_le (by gcongr; norm_num)
  have hDV : ContDiff ℝ ((k : WithTop ℕ∞) + 1) (fderiv ℝ V) := hV.fderiv_right (by
    rw [add_assoc]; norm_num)
  set P : E × E → E × E := fun q => (V q.1, fderiv ℝ V q.1 q.2) with hP
  have hPc : ContDiff ℝ ((k : WithTop ℕ∞) + 1) P :=
    (hV1.comp contDiff_fst).prodMk ((hDV.comp contDiff_fst).clm_apply contDiff_snd)
  have hβc : ContDiff ℝ ((k : WithTop ℕ∞) + 1) (fun q : E × E => β q.2) :=
    hβ.comp contDiff_snd
  have hW : augV V β = fun q => β q.2 • P q := rfl
  rw [hW]
  refine (norm_iteratedFDeriv_smul_le hβc hPc q hnk).trans ?_
  have hBP : ∀ j ≤ n, ‖iteratedFDeriv ℝ j P q‖ ≤ 2 ^ (k + 2) * M := by
    intro j hj
    have hjk : (j : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) + 1 := by exact_mod_cast (hj.trans hn)
    show ‖iteratedFDeriv ℝ j (fun x => ((V ∘ Prod.fst) x, ((fderiv ℝ V ∘ Prod.fst) x) x.2)) q‖ ≤ _
    rw [iteratedFDeriv_prodMk (hV1.comp contDiff_fst).contDiffAt
      ((hDV.comp contDiff_fst).clm_apply contDiff_snd).contDiffAt hjk,
      ContinuousMultilinearMap.opNorm_prod]
    refine max_le ?_ ?_
    · have h1 := norm_iteratedFDeriv_comp_contraction hV1 (ContinuousLinearMap.fst ℝ E E)
        (hfst1) q hjk
      refine h1.trans ((hVb j (by omega) _).trans ?_)
      exact le_mul_of_one_le_left hM (one_le_pow₀ (by norm_num))
    · have h2 := ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear
        (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (hDV.comp contDiff_fst) contDiff_snd q hjk
      refine h2.trans ?_
      have hs := sum_choose_le (n := j) (A := M) (B := 2)
        (a := fun i => ‖iteratedFDeriv ℝ i (fderiv ℝ V ∘ Prod.fst) q‖)
        (b := fun i => ‖iteratedFDeriv ℝ (j - i) (fun q : E × E => q.2) q‖)
        (fun i hi => ⟨norm_nonneg _, by
          have hik : (i : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) + 1 := by exact_mod_cast (by omega)
          refine (norm_iteratedFDeriv_comp_contraction hDV (ContinuousLinearMap.fst ℝ E E)
            (hfst1) q hik).trans ?_
          rw [show (ContinuousLinearMap.fst ℝ E E) q = q.1 from rfl, norm_iteratedFDeriv_fderiv]
          exact hVb (i + 1) (by omega) _⟩)
        (fun i hi => ⟨norm_nonneg _, by
          refine (norm_iteratedFDeriv_clm_le (ContinuousLinearMap.snd ℝ E E) q (j - i)).trans ?_
          refine max_le (by simpa using hq) ((hsnd1).trans
            (by norm_num))⟩)
      have hid : ‖ContinuousLinearMap.id ℝ (E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      calc ‖ContinuousLinearMap.id ℝ (E →L[ℝ] E)‖ * ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fderiv ℝ V ∘ Prod.fst) q‖ *
              ‖iteratedFDeriv ℝ (j - i) (fun q : E × E => q.2) q‖
          ≤ 1 * (2 ^ j * (M * 2)) := by
            gcongr
        _ ≤ 2 ^ (k + 2) * M := by
            rw [one_mul, mul_comm M 2, ← mul_assoc, ← pow_succ]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hM
  have hs := sum_choose_le (n := n) (A := Bβ) (B := 2 ^ (k + 2) * M)
    (a := fun i => ‖iteratedFDeriv ℝ i (fun q : E × E => β q.2) q‖)
    (b := fun i => ‖iteratedFDeriv ℝ (n - i) P q‖)
    (fun i hi => ⟨norm_nonneg _, by
      have hik : (i : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) + 1 := by exact_mod_cast (by omega)
      exact (norm_iteratedFDeriv_comp_contraction hβ (ContinuousLinearMap.snd ℝ E E)
        (hsnd1) q hik).trans (hβb i (by omega) _)⟩)
    (fun i hi => ⟨norm_nonneg _, hBP (n - i) (by omega)⟩)
  refine hs.trans ?_
  gcongr <;> first | norm_num | omega

end

/-- **uniform bounds for the derivatives of flows**: `‖D^iV‖ ≤ M` for `i ≤ k + 1` gives
`‖D^iφ_t‖ ≤ C(k, M)` for `1 ≤ i ≤ k`, `t ∈ [0, 1]` -/
theorem flow_bound (k : ℕ) : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : ℝ), ∃ C : ℝ, ∀ {V : E → E},
    ContDiff ℝ ((k : WithTop ℕ∞) + 1) V → HasCompactSupport V →
    (∀ i ≤ k + 1, ∀ z, ‖iteratedFDeriv ℝ i V z‖ ≤ M) →
    ∀ {φ : ℝ → E → E}, (∀ a, φ 0 a = a) → (∀ a, Continuous fun t => φ t a) →
    (∀ a, ∀ t ∈ Ico (0:ℝ) 1, HasDerivWithinAt (fun t => φ t a) (V (φ t a)) (Ici t) t) →
    ∀ t ∈ Icc (0:ℝ) 1, ∀ i, 1 ≤ i → i ≤ k → ∀ a, ‖iteratedFDeriv ℝ i (φ t) a‖ ≤ C := by
  induction k with
  | zero =>
    intro E _ _ _ M
    exact ⟨0, fun _ _ _ _ _ _ _ t _ i h1 h2 => by omega⟩
  | succ k ih =>
    intro E _ _ _ M
    set L := max M 0 with hLd
    have hL0 : 0 ≤ L := le_max_right _ _
    let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
    obtain ⟨Bb, hBb0, hBb⟩ := exists_bound_iteratedFDeriv (K := k + 1) (f := (b : E → ℝ))
      b.contDiff b.hasCompactSupport
    set MW := 2 ^ (k + 1) * (Bb * (2 ^ (k + 2) * L)) with hMW
    obtain ⟨CW, hCW⟩ := ih (E := E × E) MW
    set r := exp (-L) with hr
    have hr0 : 0 < r := exp_pos _
    refine ⟨max (exp L) (CW / r), ?_⟩
    intro V hV hs hVb φ hφ0 hφc hφd t ht i hi1 hik a
    have hVb' : ∀ i ≤ k + 2, ∀ z, ‖iteratedFDeriv ℝ i V z‖ ≤ L :=
      fun i hi z => (hVb i (by omega) z).trans (le_max_left _ _)
    have hk2 : (2 : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) + 1 := by
      push_cast
      exact_mod_cast (by omega : (2 : ℕ) ≤ k + 1 + 1)
    have hV2 : ContDiff ℝ 2 V := hV.of_le hk2
    have hL : ∀ z, ‖fderiv ℝ V z‖ ≤ L := fun z => by
      rw [← norm_iteratedFDeriv_one]; exact hVb' 1 (by omega) z
    have hT : (0:ℝ) ≤ 1 := zero_le_one
    -- `i = 1`
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · obtain rfl : i = 1 := by omega
      obtain ⟨J, hJ0, hJc, hJd, hJ⟩ := flow_deriv hV2 hs hT hφ0 hφc hφd a
      rw [norm_iteratedFDeriv_one, (hJ t ht).fderiv]
      refine le_trans ?_ (le_max_left _ _)
      refine ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le fun δ => ?_
      have := var_bound hL hJc hJd δ t ht
      rw [hJ0, ContinuousLinearMap.id_apply] at this
      refine this.trans ?_
      rw [mul_comm]
      gcongr
      nlinarith [ht.2]
    -- `i ≥ 2`: the augmented system
    set W := augV V b with hW
    have e1 : ((k + 1 : ℕ) : WithTop ℕ∞) + 1 = (k : WithTop ℕ∞) + 2 := by
      push_cast; rw [add_assoc]; norm_num
    have hVk : ContDiff ℝ ((k : WithTop ℕ∞) + 2) V := e1 ▸ hV
    have hVk' : ContDiff ℝ ((k : WithTop ℕ∞) + 1 + 1) V := by
      have e2 : ((k + 1 : ℕ) : WithTop ℕ∞) + 1 = (k : WithTop ℕ∞) + 1 + 1 := by push_cast; rfl
      exact e2 ▸ hV
    have hWc : ContDiff ℝ ((k : WithTop ℕ∞) + 1) W := contDiff_augV hVk' b.contDiff
    have hWs : HasCompactSupport W := hasCompactSupport_augV hs b.hasCompactSupport
    have hβs : ∀ z : E, 2 < ‖z‖ → (b : E → ℝ) =ᶠ[𝓝 z] fun _ => 0 := by
      intro z hz
      have hopen : IsOpen {z' : E | 2 < ‖z'‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hz] with z' hz'
      exact b.zero_of_le_dist (by simp; exact hz'.le)
    have hWb := augV_bound hVk hL0 hVb' (β := (b : E → ℝ)) b.contDiff hBb0 hBb hβs
    have hW1 : ContDiff ℝ 1 W := hWc.of_le le_add_self
    obtain ⟨LW, hLW⟩ := (hW1.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
      (hWs.fderiv (𝕜 := ℝ))
    have hLW0 : 0 ≤ LW := (norm_nonneg _).trans (hLW 0)
    obtain ⟨KW, hKW⟩ := hW1.lipschitzWith_of_hasCompactSupport hWs (by norm_num)
    obtain ⟨ψ, hψ0, hψc, hψd⟩ := flow_exists (V := W) (DV := fderiv ℝ W) (L := ⟨LW, hLW0⟩)
      (fun x => ((hW1.differentiable (by norm_num)) x).hasFDerivAt) (fun x => hLW x) hT
    have hψk := flow_contDiff k hWc hWs hT hψ0 hψc hψd t ht
    have hψb := hCW hWc hWs hWb hψ0 hψc hψd t ht
    have hpair : ∀ a δ, ‖δ‖ ≤ r → ψ t (a, δ) = (φ t a, fderiv ℝ (φ t) a δ) := by
      intro a δ hδ
      obtain ⟨J, hJ0, hJc, hJd, hJ⟩ := flow_deriv hV2 hs hT hφ0 hφc hφd a
      have hJb := var_bound hL hJc hJd δ
      have hsmall : ∀ s ∈ Icc (0:ℝ) 1, ‖J s δ‖ ≤ 1 := by
        intro s hs'
        refine (hJb s hs').trans ?_
        rw [hJ0, ContinuousLinearMap.id_apply]
        calc ‖δ‖ * exp (L * s) ≤ r * exp (L * 1) := by
              gcongr
              exact hs'.2
          _ = 1 := by rw [hr, ← exp_add]; simp
      have hsol : ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt (fun s => ((φ s a, J s δ) : E × E))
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
    -- qualitative regularity of `φ t`
    have hφk : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (φ t) :=
      flow_contDiff (k + 1) hV hs hT hφ0 hφc hφd t ht
    have hDφ : ContDiff ℝ (k : WithTop ℕ∞) (fderiv ℝ (φ t)) := by
      have := hφk.fderiv_right (m := (k : WithTop ℕ∞)) (by push_cast; exact le_rfl)
      exact this
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj1 : 1 ≤ j := by omega
    have hjk : j ≤ k := by omega
    rw [← norm_iteratedFDeriv_fderiv]
    refine le_trans ?_ (le_max_right _ _)
    have hCW0 : 0 ≤ CW := (norm_nonneg _).trans (hψb j hj1 hjk (a, 0))
    refine ContinuousMultilinearMap.opNorm_le_bound (div_nonneg hCW0 hr0.le) fun m => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have hjk' : (j : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hjk
    rw [← iteratedFDeriv_clm_apply_const_apply hDφ hjk']
    by_cases hw : w = 0
    · subst hw
      have : (fun y => fderiv ℝ (φ t) y 0) = fun _ => (0 : E) := by funext y; simp
      rw [this]
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · omega
      · rw [iteratedFDeriv_const_of_ne h0.ne']; simp
    set c := r / ‖w‖ with hc
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hc0 : 0 < c := div_pos hr0 hw0
    have hcw : ‖c • w‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0, hc, div_mul_cancel₀ _ hw0.ne']
    have heq : (fun y => fderiv ℝ (φ t) y w) = fun y => c⁻¹ • (ψ t (y, c • w)).2 := by
      funext y
      rw [hpair y _ hcw, map_smul, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
    rw [heq]
    have hjt : (j : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := hjk'
    have hsl : ContDiff ℝ k (fun y => (ψ t (y, c • w)).2) :=
      contDiff_snd.comp (hψk.comp (contDiff_id.prodMk contDiff_const))
    rw [show (fun y => c⁻¹ • (ψ t (y, c • w)).2) = c⁻¹ • (fun y => (ψ t (y, c • w)).2) from rfl,
      iteratedFDeriv_const_smul_apply ((hsl.of_le hjt).contDiffAt)]
    have h1 : ‖iteratedFDeriv ℝ j (fun y => (ψ t (y, c • w)).2) a‖ ≤
        ‖iteratedFDeriv ℝ j (fun y => ψ t (y, c • w)) a‖ := by
      have := ContinuousLinearMap.norm_iteratedFDeriv_comp_left
        (L := ContinuousLinearMap.snd ℝ E E) (f := fun y => ψ t (y, c • w)) (x := a)
        ((hψk.comp (contDiff_id.prodMk contDiff_const)).contDiffAt) hjt
      refine this.trans ?_
      have hsnd1 : ‖ContinuousLinearMap.snd ℝ E E‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simpa using norm_snd_le q
      exact (mul_le_of_le_one_left (norm_nonneg _) hsnd1)
    have h2 := norm_iteratedFDeriv_slice_left hψk (c • w) a hjt
    have h3 := hψb j hj1 hjk (a, c • w)
    calc ‖(c⁻¹ • iteratedFDeriv ℝ j (fun y => (ψ t (y, c • w)).2) a) m‖
        ≤ ‖c⁻¹ • iteratedFDeriv ℝ j (fun y => (ψ t (y, c • w)).2) a‖ * ∏ i, ‖m i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ c⁻¹ * CW * (∏ i, ‖m i‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc0)]
          gcongr
          exact h1.trans (h2.trans h3)
      _ = (CW / r * ∏ i, ‖m i‖) * ‖w‖ := by
          rw [hc]; field_simp

end InverseProblemsLean.ODE
