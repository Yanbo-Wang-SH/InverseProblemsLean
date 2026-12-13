import InverseProblemsLean.FIO.NonStat

/-!
# Symbol bounds for sums of homogeneous amplitudes, uniformly in parameters

`partial_iter_cont`: for `F` smooth on an open `S ⊆ P × E`, `(p, ξ) ↦ D^k_ξ F(p, ξ)` is continuous
on `S`.  `homog_symbol`: if `a(p, ·)` is smooth and `a(p, tη) = Σⱼ t^{μⱼ} Hⱼ(p, η)` for `t ≥ T₀`,
`1/2 < |η| < 2` (`Hⱼ` smooth), then `|D^k_ξ a(p, ξ)| ≤ A (1 + |ξ|)^{μ − k}` for `p` in a compact set
(`μ ≥ μⱼ`).
-/

open Set Filter Topology Metric
open scoped ContDiff

set_option linter.unusedSectionVars false

universe u

namespace InverseProblemsLean.FIO

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `D^k_ξ` of a partial map is continuous in both variables -/
theorem partial_iter_cont {S : Set (P × E)} (hS : IsOpen S) (k : ℕ) :
    ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : P × E → G}, ContDiffOn ℝ ∞ F S →
      ContinuousOn (fun q : P × E => iteratedFDeriv ℝ k (fun ξ => F (q.1, ξ)) q.2) S := by
  induction k with
  | zero =>
    intro G _ _ F hF
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Prod.mk.eta]
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.continuous.comp_continuousOn hF.continuousOn
  | succ k ih =>
    intro G _ _ F hF
    set L : E →L[ℝ] P × E := (0 : E →L[ℝ] P).prod (ContinuousLinearMap.id ℝ E)
    set F1 : P × E → (E →L[ℝ] G) := fun q => (fderiv ℝ F q).comp L
    have hF1 : ContDiffOn ℝ ∞ F1 S :=
      (hF.fderiv_of_isOpen hS (by simp)).clm_comp contDiffOn_const
    have heq : ∀ q ∈ S, iteratedFDeriv ℝ (k + 1) (fun ξ => F (q.1, ξ)) q.2 =
        (continuousMultilinearCurryRightEquiv' ℝ k E G).symm
          (iteratedFDeriv ℝ k (fun ξ => F1 (q.1, ξ)) q.2) := by
      intro q hq
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
      congr 1
      have hc : ContinuousAt (fun ξ : E => ((q.1, ξ) : P × E)) q.2 := by fun_prop
      have hev : (fun y => fderiv ℝ (fun ξ => F (q.1, ξ)) y) =ᶠ[𝓝 q.2] fun y => F1 (q.1, y) := by
        filter_upwards [hc.preimage_mem_nhds (hS.mem_nhds (by simpa using hq))] with y hy
        have hd : DifferentiableAt ℝ F (q.1, y) :=
          (hF.contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)
        have hi : HasFDerivAt (fun ξ : E => ((q.1, ξ) : P × E)) L y :=
          (hasFDerivAt_const q.1 y).prodMk (hasFDerivAt_id y)
        exact (hd.hasFDerivAt.comp y hi).fderiv
      exact (hev.iteratedFDeriv ℝ k).eq_of_nhds
    refine ContinuousOn.congr ?_ heq
    exact (continuousMultilinearCurryRightEquiv' ℝ k E G).symm.continuous.comp_continuousOn (ih hF1)

/-- the norm version for scalar functions (any universe) -/
theorem partial_iter_norm_cont {S : Set (P × E)} (hS : IsOpen S) (k : ℕ) {F : P × E → ℂ}
    (hF : ContDiffOn ℝ ∞ F S) :
    ContinuousOn (fun q : P × E => ‖iteratedFDeriv ℝ k (fun ξ => F (q.1, ξ)) q.2‖) S := by
  set e := (LinearIsometryEquiv.ulift ℝ ℂ : ULift.{u} ℂ ≃ₗᵢ[ℝ] ℂ).symm
  have hF' : ContDiffOn ℝ ∞ (fun q => e (F q)) S := e.contDiff.comp_contDiffOn hF
  have h := (partial_iter_cont hS k hF').norm
  refine h.congr fun q _ => ?_
  simp only
  rw [show (fun ξ => e (F (q.1, ξ))) = e ∘ fun ξ => F (q.1, ξ) from rfl,
    LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]

lemma compCLM_smul_id {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) G) (t : ℝ) :
    M.compContinuousLinearMap (fun _ => t • ContinuousLinearMap.id ℝ E) = t ^ k • M := by
  ext v
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_apply]
  rw [M.map_smul_univ]
  simp [Finset.prod_const]

lemma rpow_le_one_add {t e : ℝ} (ht : 1 ≤ t) : t ^ e ≤ 2 ^ |e| * (1 + t) ^ e := by
  have ht0 : 0 < t := by linarith
  rcases le_total 0 e with he | he
  · calc t ^ e ≤ (1 + t) ^ e := Real.rpow_le_rpow ht0.le (by linarith) he
      _ ≤ 2 ^ |e| * (1 + t) ^ e := le_mul_of_one_le_left (by positivity)
          (Real.one_le_rpow (by norm_num) (abs_nonneg e))
  · have h1 : (1 + t) ^ e ≥ (2 * t) ^ e := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) he
    rw [Real.mul_rpow (by norm_num) ht0.le] at h1
    rw [abs_of_nonpos he]
    have h2 : (2 : ℝ) ^ (-e) * 2 ^ e = 1 := by rw [← Real.rpow_add (by norm_num)]; simp
    calc t ^ e = 2 ^ (-e) * (2 ^ e * t ^ e) := by rw [← mul_assoc, h2, one_mul]
      _ ≤ 2 ^ (-e) * (1 + t) ^ e := by gcongr

variable [FiniteDimensional ℝ E]

/-- **symbol bounds for sums of homogeneous amplitudes** -/
theorem homog_symbol {U : Set P} (hU : IsOpen U) {K : Set P} (hK : IsCompact K) (hKU : K ⊆ U)
    {a : P → E → ℂ} (ha : ContDiffOn ℝ ∞ (fun q : P × E => a q.1 q.2) (U ×ˢ univ))
    {ι : Type*} (s : Finset ι) {μ : ℝ} (μj : ι → ℝ) (hμ : ∀ j ∈ s, μj j ≤ μ)
    (H : ι → P × E → ℂ)
    (hH : ∀ j ∈ s, ContDiffOn ℝ ∞ (H j) (U ×ˢ {η : E | 1 / 2 < ‖η‖ ∧ ‖η‖ < 2}))
    {T0 : ℝ} (hT0 : 1 ≤ T0)
    (hrep : ∀ p ∈ U, ∀ t : ℝ, T0 ≤ t → ∀ η : E, 1 / 2 < ‖η‖ → ‖η‖ < 2 →
      a p (t • η) = ∑ j ∈ s, ((t ^ μj j : ℝ) : ℂ) * H j (p, η)) (k : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ p ∈ K, ∀ ξ, ‖iteratedFDeriv ℝ k (a p) ξ‖ ≤ A * (1 + ‖ξ‖) ^ (μ - k) := by
  set Ann : Set E := {η : E | 1 / 2 < ‖η‖ ∧ ‖η‖ < 2}
  have hAnn : IsOpen Ann := show IsOpen ({η : E | 1 / 2 < ‖η‖} ∩ {η : E | ‖η‖ < 2}) from
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsph : IsCompact (sphere (0 : E) 1) := isCompact_sphere 0 1
  have hsphA : sphere (0 : E) 1 ⊆ Ann := fun η hη => by
    rw [mem_sphere_zero_iff_norm] at hη; simp only [Ann, mem_setOf_eq, hη]; norm_num
  -- bounds on the pieces
  have hMj : ∀ j ∈ s, ∃ M, ∀ q ∈ K ×ˢ sphere (0 : E) 1,
      ‖iteratedFDeriv ℝ k (fun η => H j (q.1, η)) q.2‖ ≤ M := fun j hj => by
    obtain ⟨M, hM⟩ := (hK.prod hsph).exists_bound_of_continuousOn
      ((partial_iter_norm_cont (hU.prod hAnn) k (hH j hj)).mono (prod_mono hKU hsphA))
    exact ⟨M, fun q hq => (le_abs_self _).trans (by simpa using hM q hq)⟩
  choose! M hM using hMj
  obtain ⟨M0, hM0'⟩ := (hK.prod (isCompact_closedBall (0 : E) (2 * T0))).exists_bound_of_continuousOn
    ((partial_iter_norm_cont (hU.prod isOpen_univ) k ha).mono (prod_mono hKU (subset_univ _)))
  have hM0 : ∀ q ∈ K ×ˢ closedBall (0 : E) (2 * T0),
      ‖iteratedFDeriv ℝ k (fun ξ => a q.1 ξ) q.2‖ ≤ M0 := fun q hq =>
    (le_abs_self _).trans (by simpa using hM0' q hq)
  set Mt := ∑ j ∈ s, max (M j) 0
  have hMt : 0 ≤ Mt := Finset.sum_nonneg fun j _ => le_max_right _ _
  refine ⟨max M0 0 * (1 + 2 * T0) ^ |μ - k| + Mt * 2 ^ |μ - k|, by positivity, fun p hp ξ => ?_⟩
  have hpU := hKU hp
  have hap : ContDiff ℝ ∞ (a p) := by
    rw [contDiff_iff_contDiffAt]; intro ξ
    have h1 := ha.contDiffAt ((hU.prod isOpen_univ).mem_nhds (show (p, ξ) ∈ U ×ˢ univ from ⟨hpU, mem_univ ξ⟩))
    exact h1.comp ξ (by fun_prop : ContDiffAt ℝ ∞ (fun ξ : E => ((p, ξ) : P × E)) ξ)
  rcases le_or_gt ‖ξ‖ (2 * T0) with hξ | hξ
  · -- small frequencies
    have h1 := hM0 (p, ξ) ⟨hp, by rwa [mem_closedBall, dist_zero_right]⟩
    have h2 : 1 ≤ (1 + 2 * T0) ^ |μ - k| * (1 + ‖ξ‖) ^ (μ - k) := by
      rcases le_total 0 (μ - k) with he | he
      · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) (abs_nonneg _))
          (Real.one_le_rpow (by linarith [norm_nonneg ξ]) he)
      · rw [abs_of_nonpos he]
        have h3 : (1 + ‖ξ‖) ^ (μ - k) ≥ (1 + 2 * T0) ^ (μ - k) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) he
        have h4 : (1 + 2 * T0) ^ (-(μ - k)) * (1 + 2 * T0) ^ (μ - k) = 1 := by
          rw [← Real.rpow_add (by linarith)]; simp
        calc (1 : ℝ) = (1 + 2 * T0) ^ (-(μ - k)) * (1 + 2 * T0) ^ (μ - k) := h4.symm
          _ ≤ _ := by gcongr
    have h5 : 0 ≤ Mt * 2 ^ |μ - k| * (1 + ‖ξ‖) ^ (μ - k) := by positivity
    calc ‖iteratedFDeriv ℝ k (a p) ξ‖ ≤ max M0 0 := h1.trans (le_max_left _ _)
      _ ≤ max M0 0 * ((1 + 2 * T0) ^ |μ - k| * (1 + ‖ξ‖) ^ (μ - k)) :=
          le_mul_of_one_le_right (le_max_right _ _) h2
      _ ≤ _ := by nlinarith
  · -- large frequencies: scaling
    set t := ‖ξ‖ with htdef
    have ht0 : 0 < t := by linarith
    have ht1 : 1 ≤ t := by linarith
    set η : E := t⁻¹ • ξ with hηdef
    have hη1 : ‖η‖ = 1 := by
      rw [hηdef, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht0, inv_mul_cancel₀ ht0.ne']
    have hξη : ξ = t • η := by rw [hηdef, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    set g : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
    have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right g hap η (i := k) (by simp)
    have hgη : g η = ξ := by simp [g, hξη]
    rw [hgη, compCLM_smul_id] at hcomp
    -- local representation near `η`
    have hloc : (a p ∘ ⇑g) =ᶠ[𝓝 η] fun η' => ∑ j ∈ s, ((t ^ μj j : ℝ) : ℂ) * H j (p, η') := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))]
        with η' hη'
      rw [mem_ball, dist_eq_norm] at hη'
      have h1 : 1 / 2 < ‖η'‖ := by
        have := norm_sub_norm_le η η'; rw [norm_sub_rev] at hη'; linarith
      have h2 : ‖η'‖ < 2 := by have := norm_le_insert' η' η; linarith
      simp only [Function.comp_apply, g, smul_apply, ContinuousLinearMap.id_apply]
      exact hrep p hpU t (by linarith) η' h1 h2
    rw [(hloc.iteratedFDeriv ℝ k).eq_of_nhds] at hcomp
    have hsum : iteratedFDeriv ℝ k (fun η' => ∑ j ∈ s, ((t ^ μj j : ℝ) : ℂ) * H j (p, η')) η =
        ∑ j ∈ s, ((t ^ μj j : ℝ) : ℂ) • iteratedFDeriv ℝ k (fun η' => H j (p, η')) η := by
      have hHd : ∀ j ∈ s, ContDiffAt ℝ k (fun η' => H j (p, η')) η := fun j hj =>
        ((hH j hj).contDiffAt ((hU.prod hAnn).mem_nhds ⟨hpU, hsphA (by
          rw [mem_sphere_zero_iff_norm]; exact hη1)⟩)).of_le (by simp) |>.comp η (by fun_prop)
      set B : Set E := ball η (1 / 2)
      have hB : IsOpen B := isOpen_ball
      have hηB : η ∈ B := mem_ball_self (by norm_num)
      have hcw : ∀ j ∈ s, ContDiffWithinAt ℝ k
          (fun η' => ((t ^ μj j : ℝ) : ℂ) • H j (p, η')) B η := fun j hj =>
        ((hHd j hj).const_smul ((t ^ μj j : ℝ) : ℂ)).contDiffWithinAt
      rw [← iteratedFDerivWithin_of_isOpen k hB hηB,
        show (fun η' => ∑ j ∈ s, ((t ^ μj j : ℝ) : ℂ) * H j (p, η')) =
          ∑ j ∈ s, (fun η' => ((t ^ μj j : ℝ) : ℂ) • H j (p, η')) by
            funext η'; simp [Finset.sum_apply, smul_eq_mul],
        iteratedFDerivWithin_sum_apply hB.uniqueDiffOn hηB hcw]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [iteratedFDerivWithin_of_isOpen k hB hηB]
      exact iteratedFDeriv_const_smul_apply' (hHd j hj)
    rw [hsum] at hcomp
    have htk : t ^ μ = t ^ k * t ^ (μ - k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; congr 1; ring
    have hnorm : t ^ k * ‖iteratedFDeriv ℝ k (a p) ξ‖ ≤ t ^ μ * Mt := by
      have := congrArg norm hcomp
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
      rw [← this]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hb := (hM j hj (p, η) ⟨hp, by rw [mem_sphere_zero_iff_norm]; exact hη1⟩).trans
        (le_max_left _ (0 : ℝ))
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le ht1 (hμ j hj)) hb (norm_nonneg _)
        (by positivity)
    rw [htk, mul_assoc] at hnorm
    have hle := le_of_mul_le_mul_left hnorm (by positivity)
    have h6 := rpow_le_one_add (e := μ - k) ht1
    have h7 : 0 ≤ max M0 0 * (1 + 2 * T0) ^ |μ - k| * (1 + ‖ξ‖) ^ (μ - k) := by positivity
    calc ‖iteratedFDeriv ℝ k (a p) ξ‖ ≤ t ^ (μ - k) * Mt := hle
      _ ≤ 2 ^ |μ - k| * (1 + t) ^ (μ - k) * Mt := by gcongr
      _ ≤ _ := by nlinarith

end InverseProblemsLean.FIO
