import InverseProblemsLean.PDE.PseudoAlg

/-!
# From condition (PC) to the hypothesis of the Carleman estimate

`hpc_of_PC`: if `p(q, ∇φ(q)) ≠ 0` and `{p,{p,φ}}(q, ζ) > 0` whenever `ζ ≠ 0`, `p(q, ζ) = 0`,
`{p, φ}(q, ζ) = 0`, then for some `ε, λ > 0` the weight `Ψ = e^{λ(φ − ε|x−q|²)}` satisfies the
hypothesis `hpc` of `carleman`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma fderiv_nsq (q : E) : fderiv ℝ (fun y => ‖y - q‖ ^ 2) = fun y => (2 : ℝ) • innerSL ℝ (y - q) := by
  funext y
  have h : HasFDerivAt (fun y => ‖y - q‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (y - q)).comp (ContinuousLinearMap.id ℝ E)) y :=
    ((hasFDerivAt_id y).sub_const q).norm_sq
  rw [h.fderiv]
  ext v; simp [two_smul]

lemma hess_nsq (q y h k : E) : fderiv ℝ (fderiv ℝ fun y => ‖y - q‖ ^ 2) y h k = 2 * ⟪h, k⟫_ℝ := by
  rw [fderiv_nsq]
  have h1 : HasFDerivAt (fun y : E => (2 : ℝ) • innerSL ℝ (y - q))
      ((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp (ContinuousLinearMap.id ℝ E)) y :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const q)).const_smul (2 : ℝ)
  rw [h1.fderiv]; simp; rfl

lemma contDiff_nsq (q : E) {n : WithTop ℕ∞} : ContDiff ℝ n fun y : E => ‖y - q‖ ^ 2 :=
  (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)

/-- the perturbed weight at `q` -/
lemma gradv_pert {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (ε : ℝ) (q : E) :
    gradv (fun y => φ y - ε * ‖y - q‖ ^ 2) q = gradv φ q := by
  apply gradv_eq_of_fderiv
  intro v
  have hn1 : Differentiable ℝ fun y : E => ‖y - q‖ ^ 2 := (contDiff_nsq q (n := 1)).differentiable one_ne_zero
  rw [fderiv_fun_sub ((hφ.differentiable (by norm_num)) q) ((hn1 q).const_mul ε),
    fderiv_const_mul (hn1 q), fderiv_nsq]
  simp [gradv_inner]

lemma Gf_pert {a : E → E →L[ℝ] E} {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (ε : ℝ) (q ζ : E) :
    Gf a (fun y => φ y - ε * ‖y - q‖ ^ 2) q ζ = Gf a φ q ζ - 8 * ε * ‖a q ζ‖ ^ 2 := by
  have hd1 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hn1 : Differentiable ℝ fun y : E => ‖y - q‖ ^ 2 := (contDiff_nsq q (n := 1)).differentiable one_ne_zero
  have hdn : Differentiable ℝ (fderiv ℝ fun y : E => ‖y - q‖ ^ 2) := by
    rw [fderiv_nsq]
    exact (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).differentiable.comp
      (differentiable_id.sub_const q)).const_smul (2 : ℝ))
  have e : fderiv ℝ (fun y => φ y - ε * ‖y - q‖ ^ 2) =
      fun y => fderiv ℝ φ y - ε • fderiv ℝ (fun y : E => ‖y - q‖ ^ 2) y := by
    funext y
    rw [fderiv_fun_sub ((hφ.differentiable (by norm_num)) y) ((hn1 y).const_mul ε),
      fderiv_const_mul (hn1 y)]
  have hH : ∀ h k, fderiv ℝ (fderiv ℝ fun y => φ y - ε * ‖y - q‖ ^ 2) q h k =
      fderiv ℝ (fderiv ℝ φ) q h k - 2 * ε * ⟪h, k⟫_ℝ := by
    intro h k
    have hdn' : HasFDerivAt (fun y => ε • fderiv ℝ (fun y : E => ‖y - q‖ ^ 2) y)
        (ε • fderiv ℝ (fderiv ℝ fun y : E => ‖y - q‖ ^ 2) q) q := (hdn q).hasFDerivAt.const_smul ε
    have hsub : HasFDerivAt (fun y => fderiv ℝ φ y - ε • fderiv ℝ (fun y : E => ‖y - q‖ ^ 2) y)
        (fderiv ℝ (fderiv ℝ φ) q - ε • fderiv ℝ (fderiv ℝ fun y : E => ‖y - q‖ ^ 2) q) q :=
      (hd1 q).hasFDerivAt.sub hdn'
    rw [e, hsub.fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hess_nsq]
    ring
  simp only [Gf, gradv_pert hφ, hH, real_inner_self_eq_norm_sq]
  ring

lemma Gf_continuous (a : E → E →L[ℝ] E) (Ψ : E → ℝ) (x : E) : Continuous fun ζ => Gf a Ψ x ζ := by
  unfold Gf; fun_prop

/-- choice of `ε`: positivity of `G_φ` on the characteristic set survives the perturbation -/
lemma eps_choice {a : E → E →L[ℝ] E} {φ : E → ℝ} (q : E)
    (hPC : ∀ ζ : E, ζ ≠ 0 → ⟪a q ζ, ζ⟫_ℝ = 0 → ⟪a q (gradv φ q), ζ⟫_ℝ = 0 → 0 < Gf a φ q ζ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ζ : E, ζ ≠ 0 → ⟪a q ζ, ζ⟫_ℝ = 0 → ⟪a q (gradv φ q), ζ⟫_ℝ = 0 →
      0 < Gf a φ q ζ - 8 * ε * ‖a q ζ‖ ^ 2 := by
  set S := sphere (0 : E) 1 ∩ {ζ | ⟪a q ζ, ζ⟫_ℝ = 0} ∩ {ζ | ⟪a q (gradv φ q), ζ⟫_ℝ = 0} with hS
  have hSc : IsCompact S := ((isCompact_sphere _ _).inter_right
    (isClosed_eq ((a q).continuous.inner continuous_id) continuous_const)).inter_right
    (isClosed_eq ((innerSL ℝ (a q (gradv φ q))).continuous) continuous_const)
  have hS0 : ∀ ζ ∈ S, ζ ≠ 0 := fun ζ hζ h0 => by
    have := hζ.1.1; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at this; norm_num at this
  obtain ⟨m, hm, hmS⟩ : ∃ m : ℝ, 0 < m ∧ ∀ ζ ∈ S, m ≤ Gf a φ q ζ := by
    rcases S.eq_empty_or_nonempty with hSe | hSn
    · exact ⟨1, one_pos, fun ζ hζ => by rw [hSe] at hζ; exact absurd hζ (notMem_empty _)⟩
    · obtain ⟨z, hz, hzmin⟩ := hSc.exists_isMinOn hSn (Gf_continuous a φ q).continuousOn
      exact ⟨_, hPC z (hS0 z hz) hz.1.2 hz.2, fun ζ hζ => hzmin hζ⟩
  set M := ‖a q‖ with hM
  refine ⟨m / (16 * (M ^ 2 + 1)), by positivity, fun ζ hζ hp hl => ?_⟩
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  set u := ‖ζ‖⁻¹ • ζ with hu
  have huS : u ∈ S := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · show ⟪a q u, u⟫_ℝ = 0
      rw [hu, map_smul, inner_smul_left, inner_smul_right, hp]; simp
    · show ⟪a q (gradv φ q), u⟫_ℝ = 0
      rw [hu, inner_smul_right, hl, mul_zero]
  have hζu : ζ = ‖ζ‖ • u := by rw [hu, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hG : ‖ζ‖ ^ 2 * m ≤ Gf a φ q ζ := by
    conv_rhs => rw [hζu, Gf_smul]
    exact mul_le_mul_of_nonneg_left (hmS u huS) (by positivity)
  have hA : ‖a q ζ‖ ^ 2 ≤ M ^ 2 * ‖ζ‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((a q).le_opNorm ζ) 2
  have hM0 : 0 ≤ M := norm_nonneg _
  have h8 : 8 * (m / (16 * (M ^ 2 + 1))) * ‖a q ζ‖ ^ 2 ≤ ‖ζ‖ ^ 2 * m / 2 := by
    have hq : 8 * (m / (16 * (M ^ 2 + 1))) * (M ^ 2 * ‖ζ‖ ^ 2) ≤ ‖ζ‖ ^ 2 * m / 2 := by
      rw [show 8 * (m / (16 * (M ^ 2 + 1))) * (M ^ 2 * ‖ζ‖ ^ 2) =
        ‖ζ‖ ^ 2 * m / 2 * (M ^ 2 / (M ^ 2 + 1)) by field_simp; ring]
      have : M ^ 2 / (M ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      have h0 : 0 ≤ ‖ζ‖ ^ 2 * m / 2 := by positivity
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left hA (by positivity)) hq
  have : 0 < ‖ζ‖ ^ 2 * m := by positivity
  linarith

/-- condition (PC) gives the hypothesis of `carleman` for `Ψ = e^{λ(φ − ε|x−q|²)}` -/
theorem hpc_of_PC {a : E → E →L[ℝ] E} (hsym : ∀ x u v, ⟪a x u, v⟫_ℝ = ⟪u, a x v⟫_ℝ)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (q : E)
    (hP : ⟪a q (gradv φ q), gradv φ q⟫_ℝ ≠ 0)
    (hPC : ∀ ζ : E, ζ ≠ 0 → ⟪a q ζ, ζ⟫_ℝ = 0 → ⟪a q (gradv φ q), ζ⟫_ℝ = 0 → 0 < Gf a φ q ζ) :
    ∃ ε L0 : ℝ, 0 < ε ∧ 0 < L0 ∧ ∀ lam : ℝ, L0 ≤ lam → ∀ (ζ : E) (t : ℝ), (ζ, t) ≠ 0 →
      ⟪a q ζ, ζ⟫_ℝ - t ^ 2 * qf a (fun y => Real.exp (lam * (φ y - ε * ‖y - q‖ ^ 2))) q = 0 →
      ⟪a q (gradv (fun y => Real.exp (lam * (φ y - ε * ‖y - q‖ ^ 2))) q), ζ⟫_ℝ = 0 →
      0 < Gf a (fun y => Real.exp (lam * (φ y - ε * ‖y - q‖ ^ 2))) q ζ +
        t ^ 2 * Gf a (fun y => Real.exp (lam * (φ y - ε * ‖y - q‖ ^ 2))) q
          (gradv (fun y => Real.exp (lam * (φ y - ε * ‖y - q‖ ^ 2))) q) := by
  obtain ⟨ε, hε, hεpos⟩ := eps_choice q hPC
  set g := gradv φ q with hg
  set φ1 : E → ℝ := fun y => φ y - ε * ‖y - q‖ ^ 2 with hφ1
  have hφ1c : ContDiff ℝ 2 φ1 := hφ.sub (contDiff_const.mul (contDiff_nsq q))
  have hg1 : gradv φ1 q = g := gradv_pert hφ ε q
  have hG1 : ∀ ζ, Gf a φ1 q ζ = Gf a φ q ζ - 8 * ε * ‖a q ζ‖ ^ 2 := fun ζ => Gf_pert hφ ε q ζ
  obtain ⟨L1, hL1⟩ := alg_pos (a q) (fun ζ => Gf a φ1 q ζ) (Gf_continuous a φ1 q)
    (fun ζ c => Gf_smul a φ1 q ζ c) g hP
    (fun ζ hζ hp hl => by simp only [hG1]; exact hεpos ζ hζ hp hl)
  refine ⟨ε, max L1 1, hε, lt_of_lt_of_le one_pos (le_max_right _ _), fun lam hlam ζ t hne hp hl => ?_⟩
  have hlam0 : 0 < lam := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hlam)
  set s := lam * Real.exp (lam * φ1 q) with hs
  have hs0 : 0 < s := mul_pos hlam0 (Real.exp_pos _)
  have hgr : gradv (fun y => Real.exp (lam * φ1 y)) q = s • g := by rw [gradv_exp hφ1c, hg1]
  have hqf : qf a (fun y => Real.exp (lam * φ1 y)) q = s ^ 2 * ⟪a q g, g⟫_ℝ := by
    rw [qf_exp hφ1c, hg1]
  change ⟪a q ζ, ζ⟫_ℝ - t ^ 2 * qf a (fun y => Real.exp (lam * φ1 y)) q = 0 at hp
  change ⟪a q (gradv (fun y => Real.exp (lam * φ1 y)) q), ζ⟫_ℝ = 0 at hl
  change 0 < Gf a (fun y => Real.exp (lam * φ1 y)) q ζ +
    t ^ 2 * Gf a (fun y => Real.exp (lam * φ1 y)) q (gradv (fun y => Real.exp (lam * φ1 y)) q)
  rw [hqf] at hp
  rw [hgr, map_smul, inner_smul_left, RCLike.conj_to_real] at hl
  have hl' : ⟪a q g, ζ⟫_ℝ = 0 := (mul_eq_zero.1 hl).resolve_left hs0.ne'
  rw [hgr, Gf_smul, Gf_exp hφ1c, Gf_exp hφ1c, hg1, ← hsym q g ζ, hl']
  have key := hL1 lam (le_trans (le_max_left _ _) hlam) ζ (t * s)
    (by
      by_cases hζ : ζ = 0
      · right
        have ht : t ≠ 0 := by
          intro ht; apply hne; rw [hζ, ht]; rfl
        exact mul_ne_zero ht hs0.ne'
      · exact Or.inl hζ)
    (by rw [mul_pow]; linarith [hp]) hl'
  have e : lam * Real.exp (lam * φ1 q) * (Gf a φ1 q ζ + 4 * lam * 0 ^ 2) +
      t ^ 2 * (s ^ 2 * (lam * Real.exp (lam * φ1 q) *
        (Gf a φ1 q g + 4 * lam * ⟪g, a q g⟫_ℝ ^ 2))) =
      s * (Gf a φ1 q ζ + (t * s) ^ 2 * (Gf a φ1 q g + 4 * lam * ⟪a q g, g⟫_ℝ ^ 2)) := by
    rw [hs, hsym q g g]; ring
  rw [e]; exact mul_pos hs0 key

end InverseProblemsLean.PDE
