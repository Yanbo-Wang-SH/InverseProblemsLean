import InverseProblemsLean.FIO.Duhamel

/-!
# One-dimensional non-stationary phase with parameters

For `g, θ` smooth on `U × I` (`U` open in a parameter space, `I` an open interval), `g` vanishing for
`τ ∉ [a, b] ⊆ I` and `∂_τθ ≠ 0`:  `|∫ₐᵇ g(p,τ) e^{iλθ(p,τ)} dτ| ≤ C_N λ^{-N}` uniformly for `p` in
a compact `K ⊆ U` (`nonstat`).  Proof: `N` integrations by parts with `h ↦ ∂_τ(h/∂_τθ)`.
-/

open Set Filter Topology Complex intervalIntegral
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `∂_τ F` on `P × ℝ` -/
noncomputable def dτ (F : P × ℝ → G) (q : P × ℝ) : G := fderiv ℝ F q (0, 1)

variable {D : Set (P × ℝ)}

lemma dτ_contDiffOn (hD : IsOpen D) {F : P × ℝ → G} (hF : ContDiffOn ℝ ∞ F D) :
    ContDiffOn ℝ ∞ (dτ F) D :=
  (hF.fderiv_of_isOpen hD (by simp)).clm_apply contDiffOn_const

lemma diffAt_of_mem (hD : IsOpen D) {F : P × ℝ → G} (hF : ContDiffOn ℝ ∞ F D) {q : P × ℝ}
    (hq : q ∈ D) : DifferentiableAt ℝ F q :=
  (hF.contDiffAt (hD.mem_nhds hq)).differentiableAt (by simp)

lemma slice_τ {F : P × ℝ → G} {p : P} {τ : ℝ} (h : DifferentiableAt ℝ F (p, τ)) :
    HasDerivAt (fun s => F (p, s)) (dτ F (p, τ)) τ := by
  have hi : HasDerivAt (fun s : ℝ => ((p, s) : P × ℝ)) ((0 : P), (1 : ℝ)) τ :=
    (hasDerivAt_const τ p).prodMk (hasDerivAt_id τ)
  exact h.hasFDerivAt.comp_hasDerivAt τ hi

/-- the integration-by-parts operator `h ↦ ∂_τ(h / ∂_τθ)` -/
noncomputable def nsOp (θ : P × ℝ → ℝ) (h : P × ℝ → ℂ) : P × ℝ → ℂ :=
  dτ fun q => h q * (((dτ θ q)⁻¹ : ℝ) : ℂ)

noncomputable def nsIter (θ : P × ℝ → ℝ) (g : P × ℝ → ℂ) (n : ℕ) : P × ℝ → ℂ := (nsOp θ)^[n] g

variable {θ : P × ℝ → ℝ}

lemma inv_dτ_contDiffOn (hD : IsOpen D) (hθ : ContDiffOn ℝ ∞ θ D) (hθ' : ∀ q ∈ D, dτ θ q ≠ 0) :
    ContDiffOn ℝ ∞ (fun q => (((dτ θ q)⁻¹ : ℝ) : ℂ)) D :=
  ofRealCLM.contDiff.comp_contDiffOn ((dτ_contDiffOn hD hθ).inv hθ')

lemma nsOp_contDiffOn (hD : IsOpen D) (hθ : ContDiffOn ℝ ∞ θ D) (hθ' : ∀ q ∈ D, dτ θ q ≠ 0)
    {h : P × ℝ → ℂ} (hh : ContDiffOn ℝ ∞ h D) : ContDiffOn ℝ ∞ (nsOp θ h) D :=
  dτ_contDiffOn hD (hh.mul (inv_dτ_contDiffOn hD hθ hθ'))

lemma nsOp_vanish (hD : IsOpen D) {a b : ℝ} {h : P × ℝ → ℂ}
    (hv : ∀ q ∈ D, q.2 ∉ Icc a b → h q = 0) : ∀ q ∈ D, q.2 ∉ Icc a b → nsOp θ h q = 0 := by
  intro q hq hqab
  have hopen : IsOpen (D ∩ {q : P × ℝ | q.2 ∉ Icc a b}) :=
    hD.inter (isClosed_Icc.preimage continuous_snd).isOpen_compl
  have hev : (fun q => h q * (((dτ θ q)⁻¹ : ℝ) : ℂ)) =ᶠ[𝓝 q] fun _ => (0 : ℂ) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨hq, hqab⟩) fun q' hq' => by simp [hv q' hq'.1 hq'.2]
  simp only [nsOp]
  rw [dτ, hev.fderiv_eq]; simp

lemma nsIter_props (hD : IsOpen D) (hθ : ContDiffOn ℝ ∞ θ D) (hθ' : ∀ q ∈ D, dτ θ q ≠ 0)
    {a b : ℝ} {g : P × ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g D) (hv : ∀ q ∈ D, q.2 ∉ Icc a b → g q = 0)
    (n : ℕ) : ContDiffOn ℝ ∞ (nsIter θ g n) D ∧ ∀ q ∈ D, q.2 ∉ Icc a b → nsIter θ g n q = 0 := by
  induction n with
  | zero => exact ⟨hg, hv⟩
  | succ n ih =>
    simp only [nsIter, Function.iterate_succ_apply']
    exact ⟨nsOp_contDiffOn hD hθ hθ' ih.1, nsOp_vanish hD ih.2⟩

variable {U : Set P} {Iv : Set ℝ}

/-- one integration by parts -/
lemma ibp_step (hU : IsOpen U) (hI : IsOpen Iv) {a b : ℝ} (hab : a ≤ b) (habI : Icc a b ⊆ Iv)
    (hθ : ContDiffOn ℝ ∞ θ (U ×ˢ Iv)) (hθ' : ∀ q ∈ U ×ˢ Iv, dτ θ q ≠ 0) {h : P × ℝ → ℂ}
    (hh : ContDiffOn ℝ ∞ h (U ×ˢ Iv)) (hv : ∀ q ∈ U ×ˢ Iv, q.2 ∉ Icc a b → h q = 0)
    {p : P} (hp : p ∈ U) {lam : ℝ} (hl : 0 < lam) :
    ∫ τ in a..b, h (p, τ) * cexp (I * lam * θ (p, τ)) =
      (I / lam) * ∫ τ in a..b, nsOp θ h (p, τ) * cexp (I * lam * θ (p, τ)) := by
  have hD : IsOpen (U ×ˢ Iv) := hU.prod hI
  have hmem : ∀ τ ∈ uIcc a b, (p, τ) ∈ U ×ˢ Iv := fun τ hτ => ⟨hp, habI (by rwa [uIcc_of_le hab] at hτ)⟩
  set w : P × ℝ → ℂ := fun q => h q * (((dτ θ q)⁻¹ : ℝ) : ℂ) with hw
  have hws : ContDiffOn ℝ ∞ w (U ×ˢ Iv) := hh.mul (inv_dτ_contDiffOn hD hθ hθ')
  have hlc : (lam : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  -- `u = w/(iλ)`, `v = e^{iλθ}`
  have hu : ∀ τ ∈ uIcc a b, HasDerivAt (fun s => w (p, s) / (I * lam)) (nsOp θ h (p, τ) / (I * lam)) τ :=
    fun τ hτ => (slice_τ (diffAt_of_mem hD hws (hmem τ hτ))).div_const _
  have hvd : ∀ τ ∈ uIcc a b, HasDerivAt (fun s => cexp (I * lam * θ (p, s)))
      (cexp (I * lam * θ (p, τ)) * (I * lam * dτ θ (p, τ))) τ := fun τ hτ => by
    have h1 := (slice_τ (diffAt_of_mem hD hθ (hmem τ hτ))).ofReal_comp
    have h2 := (h1.const_mul (I * lam)).cexp
    simpa [mul_comm] using h2
  have hcont : ∀ {F : P × ℝ → ℂ}, ContDiffOn ℝ ∞ F (U ×ˢ Iv) →
      ContinuousOn (fun τ => F (p, τ)) (uIcc a b) := fun {F} hF =>
    (hF.continuousOn.comp (Continuous.continuousOn (by fun_prop)) (fun τ hτ => hmem τ hτ))
  have hcθ := hcont (ofRealCLM.contDiff.comp_contDiffOn hθ)
  have hparts := integral_mul_deriv_eq_deriv_mul hu hvd
    ((hcont (nsOp_contDiffOn hD hθ hθ' hh)).div_const _).intervalIntegrable
    (((hcont (ofRealCLM.contDiff.comp_contDiffOn hθ)).const_mul (I * lam)).cexp.mul
      (continuousOn_const.mul (hcont (ofRealCLM.contDiff.comp_contDiffOn (dτ_contDiffOn hD hθ))))).intervalIntegrable
  -- boundary terms vanish
  have hcl : ∀ τ ∈ Icc a b, ContinuousAt (fun s => h (p, s)) τ := fun τ hτ =>
    (hh.continuousOn.continuousAt (hD.mem_nhds ⟨hp, habI hτ⟩)).comp (by fun_prop)
  have hba : h (p, a) = 0 := by
    have hseq : Tendsto (fun s => h (p, s)) (𝓝[<] a) (𝓝 (h (p, a))) :=
      (hcl a ⟨le_rfl, hab⟩).tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun s => h (p, s)) =ᶠ[𝓝[<] a] fun _ => 0 := by
      have hIo : Iv ∈ 𝓝 a := hI.mem_nhds (habI ⟨le_rfl, hab⟩)
      filter_upwards [nhdsWithin_le_nhds hIo, self_mem_nhdsWithin] with s hs hs'
      exact hv (p, s) ⟨hp, hs⟩ fun h' => absurd h'.1 (not_le.2 hs')
    exact tendsto_nhds_unique hseq (tendsto_const_nhds.congr' hev.symm)
  have hbb : h (p, b) = 0 := by
    have hseq : Tendsto (fun s => h (p, s)) (𝓝[>] b) (𝓝 (h (p, b))) :=
      (hcl b ⟨hab, le_rfl⟩).tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun s => h (p, s)) =ᶠ[𝓝[>] b] fun _ => 0 := by
      have hIo : Iv ∈ 𝓝 b := hI.mem_nhds (habI ⟨hab, le_rfl⟩)
      filter_upwards [nhdsWithin_le_nhds hIo, self_mem_nhdsWithin] with s hs hs'
      exact hv (p, s) ⟨hp, hs⟩ fun h' => absurd h'.2 (not_le.2 hs')
    exact tendsto_nhds_unique hseq (tendsto_const_nhds.congr' hev.symm)
  have hwa : w (p, a) = 0 := by simp [hw, hba]
  have hwb : w (p, b) = 0 := by simp [hw, hbb]
  simp only [hwa, hwb, zero_div, zero_mul, sub_zero] at hparts
  have hlhs : ∀ τ ∈ uIcc a b, w (p, τ) / (I * lam) * (cexp (I * lam * θ (p, τ)) * (I * lam * dτ θ (p, τ))) =
      h (p, τ) * cexp (I * lam * θ (p, τ)) := by
    intro τ hτ
    have hne : ((dτ θ (p, τ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hθ' _ (hmem τ hτ)
    simp only [hw]; push_cast; field_simp
  rw [integral_congr hlhs] at hparts
  rw [hparts, ← intervalIntegral.integral_const_mul]
  have hz : ∀ τ ∈ uIcc a b, -(nsOp θ h (p, τ) / (I * lam) * cexp (I * lam * θ (p, τ))) =
      I / lam * (nsOp θ h (p, τ) * cexp (I * lam * θ (p, τ))) := fun τ _ => by
    field_simp; ring_nf; rw [I_sq]; ring
  rw [zero_sub, ← intervalIntegral.integral_neg, integral_congr hz]

lemma ibp_iter (hU : IsOpen U) (hI : IsOpen Iv) {a b : ℝ} (hab : a ≤ b) (habI : Icc a b ⊆ Iv)
    (hθ : ContDiffOn ℝ ∞ θ (U ×ˢ Iv)) (hθ' : ∀ q ∈ U ×ˢ Iv, dτ θ q ≠ 0) {g : P × ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ Iv)) (hv : ∀ q ∈ U ×ˢ Iv, q.2 ∉ Icc a b → g q = 0)
    {p : P} (hp : p ∈ U) {lam : ℝ} (hl : 0 < lam) (n : ℕ) :
    ∫ τ in a..b, g (p, τ) * cexp (I * lam * θ (p, τ)) =
      (I / lam) ^ n * ∫ τ in a..b, nsIter θ g n (p, τ) * cexp (I * lam * θ (p, τ)) := by
  induction n with
  | zero => simp [nsIter]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := nsIter_props (hU.prod hI) hθ hθ' hg hv n
    rw [ih, ibp_step hU hI hab habI hθ hθ' h1 h2 hp hl, pow_succ, mul_assoc]
    simp only [nsIter, Function.iterate_succ_apply']

/-- **non-stationary phase with parameters** -/
theorem nonstat (hU : IsOpen U) (hI : IsOpen Iv) {a b : ℝ} (hab : a ≤ b) (habI : Icc a b ⊆ Iv)
    (hθ : ContDiffOn ℝ ∞ θ (U ×ˢ Iv)) (hθ' : ∀ q ∈ U ×ˢ Iv, dτ θ q ≠ 0) {g : P × ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ Iv)) (hv : ∀ q ∈ U ×ˢ Iv, q.2 ∉ Icc a b → g q = 0)
    {K : Set P} (hK : IsCompact K) (hKU : K ⊆ U) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ K, ∀ lam : ℝ, 0 < lam →
      ‖∫ τ in a..b, g (p, τ) * cexp (I * lam * θ (p, τ))‖ ≤ C / lam ^ N := by
  obtain ⟨h1, -⟩ := nsIter_props (hU.prod hI) hθ hθ' hg hv N
  obtain ⟨M, hM⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
    (h1.continuousOn.mono (prod_mono hKU habI))
  refine ⟨max M 0 * (b - a), mul_nonneg (le_max_right _ _) (by linarith), fun p hp lam hl => ?_⟩
  rw [ibp_iter hU hI hab habI hθ hθ' hg hv (hKU hp) hl N, norm_mul, norm_pow, norm_div, norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl, div_pow, one_pow]
  have hb : ‖∫ τ in a..b, nsIter θ g N (p, τ) * cexp (I * lam * θ (p, τ))‖ ≤ max M 0 * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
    rw [uIoc_of_le hab] at hτ
    rw [norm_mul, show (I * (lam : ℂ) * (θ (p, τ) : ℂ)) = ((lam * θ (p, τ) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (hM (p, τ) ⟨hp, Ioc_subset_Icc_self hτ⟩).trans (le_max_left _ _)
  rw [abs_of_nonneg (by linarith : 0 ≤ b - a)] at hb
  calc 1 / lam ^ N * ‖∫ τ in a..b, nsIter θ g N (p, τ) * cexp (I * lam * θ (p, τ))‖
      ≤ 1 / lam ^ N * (max M 0 * (b - a)) := by gcongr
    _ = max M 0 * (b - a) / lam ^ N := by ring

end InverseProblemsLean.FIO
