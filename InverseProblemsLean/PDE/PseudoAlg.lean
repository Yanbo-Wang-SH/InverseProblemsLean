import InverseProblemsLean.PDE.Carleman

/-!
# Strong pseudoconvexity of the convexified weight

From condition (PC) at `q` for `φ` — `p(q, ∇φ) ≠ 0` and `{p, {p, φ}}(q, ζ) > 0` on
`{p(q, ζ) = 0, {p, φ}(q, ζ) = 0, ζ ≠ 0}` — the weight `Ψ = e^{λ(φ − ε|x−q|²)}` satisfies the
hypothesis `hpc` of `carleman` for `ε` small and `λ` large (`hpc_of_PC`).
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- the exponential weight: gradient -/
lemma gradv_exp {φ1 : E → ℝ} (hφ : ContDiff ℝ 2 φ1) (lam : ℝ) (x : E) :
    gradv (fun y => Real.exp (lam * φ1 y)) x = (lam * Real.exp (lam * φ1 x)) • gradv φ1 x := by
  apply gradv_eq_of_fderiv
  intro v
  have h := (((hφ.differentiable (by norm_num)) x).hasFDerivAt.const_mul lam).exp
  rw [h.fderiv]
  simp [inner_smul_left, gradv_inner]; ring

/-- the exponential weight: Hessian -/
lemma hess_exp {φ1 : E → ℝ} (hφ : ContDiff ℝ 2 φ1) (lam : ℝ) (x h k : E) :
    fderiv ℝ (fderiv ℝ fun y => Real.exp (lam * φ1 y)) x h k =
      lam * Real.exp (lam * φ1 x) * (fderiv ℝ (fderiv ℝ φ1) x h k +
        lam * (fderiv ℝ φ1 x h * fderiv ℝ φ1 x k)) := by
  have hd : Differentiable ℝ φ1 := hφ.differentiable (by norm_num)
  have hdd : Differentiable ℝ (fderiv ℝ φ1) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : fderiv ℝ (fun y => Real.exp (lam * φ1 y)) =
      fun y => (lam * Real.exp (lam * φ1 y)) • fderiv ℝ φ1 y := by
    funext y
    rw [((hd y).hasFDerivAt.const_mul lam).exp.fderiv]
    ext v; simp; ring
  rw [e]
  have hs : HasFDerivAt (fun y => lam * Real.exp (lam * φ1 y))
      (lam • (Real.exp (lam * φ1 x) • (lam • fderiv ℝ φ1 x))) x :=
    (((hd x).hasFDerivAt.const_mul lam).exp).const_mul lam
  rw [show fderiv ℝ (fun y => (lam * Real.exp (lam * φ1 y)) • fderiv ℝ φ1 y) x = _ from
    (hs.smul (hdd x).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply]
  ring

/-- `G` for the exponential weight -/
lemma Gf_exp {a : E → E →L[ℝ] E} {φ1 : E → ℝ} (hφ : ContDiff ℝ 2 φ1) (lam : ℝ) (x ζ : E) :
    Gf a (fun y => Real.exp (lam * φ1 y)) x ζ = lam * Real.exp (lam * φ1 x) *
      (Gf a φ1 x ζ + 4 * lam * ⟪gradv φ1 x, a x ζ⟫_ℝ ^ 2) := by
  simp only [Gf, gradv_exp hφ, hess_exp hφ, map_smul, inner_smul_right, inner_smul_left,
    ContinuousLinearMap.smul_apply, RCLike.conj_to_real, ← gradv_inner]
  ring

lemma qf_exp {a : E → E →L[ℝ] E} {φ1 : E → ℝ} (hφ : ContDiff ℝ 2 φ1) (lam : ℝ) (x : E) :
    qf a (fun y => Real.exp (lam * φ1 y)) x =
      (lam * Real.exp (lam * φ1 x)) ^ 2 * ⟪a x (gradv φ1 x), gradv φ1 x⟫_ℝ := by
  simp only [qf, gradv_exp hφ, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

set_option maxHeartbeats 1000000 in
/-- the algebraic step: for `λ` large the `σ²` term dominates away from the characteristic set -/
lemma alg_pos (A : E →L[ℝ] E) (G : E → ℝ) (hG : Continuous G) (hGs : ∀ ζ (c : ℝ), G (c • ζ) = c ^ 2 * G ζ)
    (g : E) (hP : ⟪A g, g⟫_ℝ ≠ 0)
    (hpos : ∀ ζ, ζ ≠ 0 → ⟪A ζ, ζ⟫_ℝ = 0 → ⟪A g, ζ⟫_ℝ = 0 → 0 < G ζ) :
    ∃ L0 : ℝ, ∀ lam, L0 ≤ lam → ∀ (ζ : E) (σ : ℝ), (ζ ≠ 0 ∨ σ ≠ 0) →
      ⟪A ζ, ζ⟫_ℝ = σ ^ 2 * ⟪A g, g⟫_ℝ → ⟪A g, ζ⟫_ℝ = 0 →
      0 < G ζ + σ ^ 2 * (G g + 4 * lam * ⟪A g, g⟫_ℝ ^ 2) := by
  set P := ⟪A g, g⟫_ℝ with hPdef
  have hP2 : 0 < P ^ 2 := by positivity
  set S := sphere (0 : E) 1 ∩ {ζ | ⟪A g, ζ⟫_ℝ = 0} with hS
  have hpc : Continuous fun ζ : E => ⟪A ζ, ζ⟫_ℝ := (A.continuous.inner continuous_id)
  have hSc : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_eq ((innerSL ℝ (A g)).continuous) continuous_const)
  have hS0 : ∀ ζ ∈ S, ζ ≠ 0 := fun ζ hζ h0 => by
    have := hζ.1; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at this; norm_num at this
  obtain ⟨K, hK0, hK⟩ := LinAlg.pos_add_K hSc hG.continuousOn (g := fun ζ => ⟪A ζ, ζ⟫_ℝ ^ 2)
    (hpc.pow 2).continuousOn (fun _ _ => sq_nonneg _)
    (fun ζ hζ h0 => hpos ζ (hS0 ζ hζ) (pow_eq_zero_iff two_ne_zero |>.1 h0) hζ.2)
  -- constants on `S`
  rcases S.eq_empty_or_nonempty with hSe | hSn
  · refine ⟨0, fun lam _ ζ σ hne hp hl => ?_⟩
    exfalso
    by_cases hζ : ζ = 0
    · subst hζ
      have : σ ^ 2 * P = 0 := by simpa using hp.symm
      rcases mul_eq_zero.1 this with h | h
      · exact (hne.resolve_left (fun h' => h' rfl)) (pow_eq_zero_iff two_ne_zero |>.1 h)
      · exact hP h
    · have hu : ‖ζ‖⁻¹ • ζ ∈ S := ⟨by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hζ)], by
          show ⟪A g, ‖ζ‖⁻¹ • ζ⟫_ℝ = 0; rw [inner_smul_right, hl, mul_zero]⟩
      rw [hSe] at hu; exact hu
  obtain ⟨z0, hz0, hmin⟩ := hSc.exists_isMinOn hSn (f := fun ζ => G ζ + K * ⟪A ζ, ζ⟫_ℝ ^ 2)
    ((hG.add (continuous_const.mul (hpc.pow 2))).continuousOn)
  set m := G z0 + K * ⟪A z0, z0⟫_ℝ ^ 2 with hm
  have hm0 : 0 < m := hK z0 hz0
  obtain ⟨M, hM⟩ := hSc.exists_bound_of_continuousOn hG.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z0 hz0)
  set δ := min 1 (m / (2 * (K * P ^ 2 + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ m / (2 * (K * P ^ 2 + 1)) := min_le_right _ _
  refine ⟨(M / δ + |G g| + 1) / (4 * P ^ 2), fun lam hlam ζ σ hne hp hl => ?_⟩
  have hlam' : M / δ + |G g| + 1 ≤ 4 * lam * P ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hlam; linarith
  have hbr : 0 ≤ G g + 4 * lam * P ^ 2 := by
    have := neg_abs_le (G g); have : 0 ≤ M / δ := by positivity
    linarith
  -- reduce to unit `ζ`
  by_cases hζ : ζ = 0
  · subst hζ
    have : σ ^ 2 * P = 0 := by simpa using hp.symm
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) (hne.resolve_left (fun h' => h' rfl))
    · exact absurd h hP
  set n := ‖ζ‖
  have hn : 0 < n := norm_pos_iff.2 hζ
  set u := n⁻¹ • ζ
  set σ' := σ / n
  have hu : u ∈ S := ⟨by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ hn.ne'], by show ⟪A g, n⁻¹ • ζ⟫_ℝ = 0; rw [inner_smul_right, hl, mul_zero]⟩
  have hpu : ⟪A u, u⟫_ℝ = σ' ^ 2 * P := by
    simp only [u, σ', map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hp]
    field_simp
  have hGu : G ζ = n ^ 2 * G u := by
    rw [show ζ = n • u by simp only [u, smul_smul, mul_inv_cancel₀ hn.ne', one_smul], hGs]
  have hσ : σ ^ 2 = n ^ 2 * σ' ^ 2 := by simp only [σ']; field_simp
  rw [hGu, hσ]
  suffices h : 0 < G u + σ' ^ 2 * (G g + 4 * lam * P ^ 2) by
    have := mul_pos (pow_pos hn 2) h; linarith
  have hKu : G z0 + K * ⟪A z0, z0⟫_ℝ ^ 2 ≤ G u + K * ⟪A u, u⟫_ℝ ^ 2 := hmin hu
  rw [hpu] at hKu
  by_cases hs : σ' ^ 2 ≤ δ
  · have h1 : K * (σ' ^ 2 * P) ^ 2 ≤ m / 2 := by
      have e : (σ' ^ 2 * P) ^ 2 = (σ' ^ 2) ^ 2 * P ^ 2 := by ring
      rw [e]
      have : (σ' ^ 2) ^ 2 ≤ δ := by
        have h0 := sq_nonneg σ'
        calc (σ' ^ 2) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ h0 hs 2
          _ ≤ δ := by nlinarith
      have : K * ((σ' ^ 2) ^ 2 * P ^ 2) ≤ K * (δ * P ^ 2) := by gcongr
      have h3 : K * (δ * P ^ 2) ≤ m / 2 := by
        have h5 := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * (K * P ^ 2 + 1))).1 hδ2
        have h6 : δ * (K * P ^ 2) ≤ δ * (K * P ^ 2 + 1) := by nlinarith
        nlinarith
      linarith
    have : 0 ≤ σ' ^ 2 * (G g + 4 * lam * P ^ 2) := mul_nonneg (sq_nonneg _) hbr
    have hm' : m ≤ G u + K * (σ' ^ 2 * P) ^ 2 := hKu
    linarith
  · push_neg at hs
    have hGu' : -M ≤ G u := by
      have := hM u hu; rw [Real.norm_eq_abs] at this; linarith [neg_abs_le (G u)]
    have h2 : δ * (G g + 4 * lam * P ^ 2) ≤ σ' ^ 2 * (G g + 4 * lam * P ^ 2) :=
      mul_le_mul_of_nonneg_right hs.le hbr
    have h3 : M < δ * (G g + 4 * lam * P ^ 2) := by
      have : M / δ + 1 ≤ G g + 4 * lam * P ^ 2 := by linarith [neg_abs_le (G g)]
      have h5 := mul_le_mul_of_nonneg_left this hδ0.le
      have h4 : δ * (M / δ) = M := by field_simp
      nlinarith
    linarith

end InverseProblemsLean.PDE
