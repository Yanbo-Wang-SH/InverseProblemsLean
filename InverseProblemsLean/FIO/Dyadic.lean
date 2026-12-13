import InverseProblemsLean.PDE.NonStat
import InverseProblemsLean.FIO.Fourier

/-!
# Dyadic decomposition of oscillatory integrals with symbol amplitudes

`χ₀` a bump (`= 1` on `|ξ| ≤ 1`, supported in `|ξ| < 2`), `β(η) = χ₀(η) − χ₀(2η)` supported in the
annulus `1/2 ≤ |η| ≤ 2`; `χ₀(ξ) + Σ_{j=1}^J β(2^{-j}ξ) = χ₀(2^{-J}ξ)`.  For a phase `Θ` homogeneous
of degree one, non-stationary on the annulus, and an amplitude `a` of order `μ`,
`|∫ e^{iΘ} a β(2^{-j}·)| ≤ C 2^{j(m+μ−M)}` (`dyadic_piece`), by scaling and `nonstat_bound`.
-/

open MeasureTheory Complex Metric Set Filter
open scoped Real InnerProductSpace ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

open LinAlg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- the bump `χ₀`: `1` on the closed unit ball, supported in the open ball of radius `2` -/
noncomputable def chi0 : E → ℝ := (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E))

lemma chi0_contDiff : ContDiff ℝ ∞ (chi0 : E → ℝ) :=
  (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)).contDiff

lemma chi0_one {ξ : E} (h : ‖ξ‖ ≤ 1) : chi0 ξ = 1 :=
  (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)).one_of_mem_closedBall
    (by rw [mem_closedBall, dist_zero_right]; exact h)

lemma chi0_zero {ξ : E} (h : 2 ≤ ‖ξ‖) : chi0 ξ = 0 := by
  have hs := (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)).support_eq
  by_contra h0
  have : ξ ∈ Function.support (chi0 : E → ℝ) := h0
  unfold chi0 at this
  rw [hs, mem_ball, dist_zero_right] at this
  simp at this; linarith

/-- `β(η) = χ₀(η) − χ₀(2η)` -/
noncomputable def beta (η : E) : ℝ := chi0 η - chi0 ((2 : ℝ) • η)

lemma beta_contDiff : ContDiff ℝ ∞ (beta : E → ℝ) :=
  chi0_contDiff.sub (chi0_contDiff.comp (contDiff_const_smul _))

/-- the closed annulus `1/2 ≤ |η| ≤ 2` -/
def annK : Set E := {η | 1 / 2 ≤ ‖η‖ ∧ ‖η‖ ≤ 2}

/-- the open annulus `1/4 < |η| < 4` -/
def annS : Set E := {η | 1 / 4 < ‖η‖ ∧ ‖η‖ < 4}

lemma isOpen_annS : IsOpen (annS : Set E) := by
  show IsOpen ({η : E | (1 : ℝ) / 4 < ‖η‖} ∩ {η : E | ‖η‖ < 4})
  exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma isCompact_annK : IsCompact (annK : Set E) :=
  (isCompact_closedBall (0 : E) 2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun η h => by rw [mem_closedBall, dist_zero_right]; exact h.2)

lemma annK_sub_annS : (annK : Set E) ⊆ annS := fun η h => ⟨by linarith [h.1], by linarith [h.2]⟩

lemma beta_support : Function.support (beta : E → ℝ) ⊆ annK := by
  intro η hη
  by_contra hn
  apply hη
  simp only [annK, mem_ofPred_eq, not_and_or, not_le] at hn
  rcases hn with h | h
  · have h1 : ‖η‖ ≤ 1 := by linarith
    have h2 : ‖(2 : ℝ) • η‖ ≤ 1 := by rw [norm_smul]; norm_num; linarith
    simp [beta, chi0_one h1, chi0_one h2]
  · have h2 : 2 ≤ ‖(2 : ℝ) • η‖ := by rw [norm_smul]; norm_num; linarith
    simp [beta, chi0_zero h.le, chi0_zero h2]

lemma beta_tsupport : tsupport (beta : E → ℝ) ⊆ annK :=
  closure_minimal beta_support isCompact_annK.isClosed

/-- telescoping: `χ₀(ξ) + Σ_{j=1}^{J} β(2^{-j}ξ) = χ₀(2^{-J}ξ)` -/
lemma partition_sum (ξ : E) (J : ℕ) :
    chi0 ξ + ∑ j ∈ Finset.range J, beta (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) = chi0 (((2 : ℝ) ^ J)⁻¹ • ξ) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, beta, smul_smul]
    have : (2 : ℝ) * ((2 : ℝ) ^ (J + 1))⁻¹ = ((2 : ℝ) ^ J)⁻¹ := by
      rw [pow_succ]; field_simp
    rw [this]; ring

/-- the partial sums tend to `1` -/
lemma partition_eventually (ξ : E) :
    ∀ᶠ J in atTop, chi0 ξ + ∑ j ∈ Finset.range J, beta (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) = 1 := by
  obtain ⟨J0, hJ0⟩ := pow_unbounded_of_one_lt ‖ξ‖ (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop J0] with J hJ
  rw [partition_sum]
  apply chi0_one
  rw [norm_smul, norm_inv, norm_pow, Real.norm_two, inv_mul_le_iff₀ (by positivity), mul_one]
  exact hJ0.le.trans (pow_le_pow_right₀ (by norm_num) hJ)

/-- `x^e ≤ t^e 20^{|e|}` for `t/4 ≤ x ≤ 5t` -/
lemma rpow_between {x t e : ℝ} (ht : 0 < t) (h1 : t / 4 ≤ x) (h2 : x ≤ 5 * t) :
    x ^ e ≤ t ^ e * 20 ^ |e| := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) h1
  rcases le_or_gt 0 e with he | he
  · rw [abs_of_nonneg he]
    calc x ^ e ≤ (5 * t) ^ e := Real.rpow_le_rpow hx.le h2 he
      _ = t ^ e * 5 ^ e := by rw [Real.mul_rpow (by norm_num) ht.le]; ring
      _ ≤ t ^ e * 20 ^ e :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) (by norm_num) he) (by positivity)
  · rw [abs_of_neg he]
    calc x ^ e ≤ (t / 4) ^ e := Real.rpow_le_rpow_of_nonpos (by positivity) h1 he.le
      _ = t ^ e * 4 ^ (-e) := by
          rw [Real.div_rpow ht.le (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv]
      _ ≤ t ^ e * 20 ^ (-e) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith))
            (by positivity)

lemma symb_nonneg {a : E → ℂ} {M : ℕ} {A μ : ℝ}
    (hsym : ∀ k ≤ M, ∀ ξ, ‖iteratedFDeriv ℝ k a ξ‖ ≤ A * (1 + ‖ξ‖) ^ (μ - k)) : 0 ≤ A := by
  have h := (norm_nonneg _).trans (hsym 0 (Nat.zero_le _) 0)
  simp at h; exact h

/-- **scaled symbol bounds**: `η ↦ a(tη)` on the annulus has `C^M` bounds `≲ A t^μ` -/
lemma scaled_bdOn {a : E → ℂ} {M : ℕ} (ha : ContDiff ℝ M a) {A μ : ℝ}
    (hsym : ∀ k ≤ M, ∀ ξ, ‖iteratedFDeriv ℝ k a ξ‖ ≤ A * (1 + ‖ξ‖) ^ (μ - k)) {t : ℝ} (ht : 1 ≤ t) :
    BdOn annS M (A * 20 ^ (|μ| + M) * t ^ μ) (fun η => a (t • η)) := by
  have hA := symb_nonneg hsym
  have ht0 : 0 < t := by linarith
  set g : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
  have hgn : ‖g‖ ≤ t := by
    simp only [g]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le ht0.le).trans (by rw [mul_one])
  have hfg : (fun η => a (t • η)) = a ∘ ⇑g := by funext η; simp [g]
  refine ⟨(ha.comp (contDiff_const_smul t)).contDiffOn, fun i hi η hη => ?_⟩
  rw [iteratedFDerivWithin_of_isOpen i isOpen_annS hη, hfg,
    ContinuousLinearMap.iteratedFDeriv_comp_right g ha η (by exact_mod_cast hi)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 := hsym i hi (g η)
  have hgη : g η = t • η := by simp [g]
  rw [hgη, norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at h1
  have hη1 : 1 / 4 < ‖η‖ := hη.1
  have hη2 : ‖η‖ < 4 := hη.2
  have hb1 : t / 4 ≤ 1 + t * ‖η‖ := by nlinarith
  have hb2 : 1 + t * ‖η‖ ≤ 5 * t := by nlinarith
  have hr := rpow_between (e := μ - i) ht0 hb1 hb2
  have h20 : (20 : ℝ) ^ |μ - i| ≤ 20 ^ (|μ| + M) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : |(i : ℝ)| ≤ M := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hi
    linarith [abs_sub (μ) (i : ℝ)]
  have hti : t ^ (i : ℕ) * t ^ (μ - i) = t ^ μ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; ring_nf
  calc ‖iteratedFDeriv ℝ i a (g η)‖ * ‖g‖ ^ i
      ≤ (A * (1 + t * ‖η‖) ^ (μ - i)) * t ^ i := by
        rw [hgη]; exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hgn i) (by positivity)
          (by positivity)
    _ ≤ (A * (t ^ (μ - i) * 20 ^ (|μ| + M))) * t ^ i := by
        gcongr
        exact hr.trans (mul_le_mul_of_nonneg_left h20 (by positivity))
    _ = A * 20 ^ (|μ| + M) * (t ^ (i : ℕ) * t ^ (μ - i)) := by ring
    _ = _ := by rw [hti]

lemma beta_bdOn (M : ℕ) : ∃ C, BdOn annS M C (fun η : E => ((beta η : ℝ) : ℂ)) := by
  have hc : ContDiff ℝ ∞ (fun η : E => ((beta η : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp beta_contDiff
  refine BdOn.of_compact isOpen_univ isOpen_annS ?_ (subset_univ _) hc.contDiffOn M
  refine (isCompact_closedBall (0 : E) 4).of_isClosed_subset isClosed_closure ?_
  refine closure_minimal (fun η h => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_zero_right]; exact h.2.le

/-- the `C^M` bound of `β` on the annulus -/
noncomputable def Cbeta (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (M : ℕ) : ℝ := max 0 (Classical.choose (beta_bdOn (E := E) M))

lemma beta_bdOn' (M : ℕ) : BdOn annS M (Cbeta E M) (fun η : E => ((beta η : ℝ) : ℂ)) :=
  (Classical.choose_spec (beta_bdOn (E := E) M)).mono (le_max_right _ _)

lemma Cbeta_nonneg (M : ℕ) : 0 ≤ Cbeta E M := le_max_left _ _

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- the constant of `dyadic_piece` -/
noncomputable def dyC (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (M : ℕ) (CV A μ : ℝ) : ℝ :=
  (2 * Module.finrank ℝ E * 2 ^ M * CV) ^ M * (2 ^ M * ((A * 20 ^ (|μ| + M)) * Cbeta E M)) *
    (volume : Measure E).real annK

/-- **one dyadic piece**: `|∫ e^{iΘ} a β(t^{-1}·)| ≤ C t^{m+μ−M}` -/
theorem dyadic_piece {Θ : E → ℝ} (hhom : ∀ t : ℝ, 0 < t → ∀ η, Θ (t • η) = t * Θ η)
    (hΘ : ContDiffOn ℝ 1 Θ annS) {V : E → E} (hΘV : ∀ z ∈ annS, fderiv ℝ Θ z (V z) = 1)
    {M : ℕ} {CV : ℝ} (hCV : 0 ≤ CV) (hV : BdOn annS M CV V) {a : E → ℂ} (ha : ContDiff ℝ M a)
    {A μ : ℝ} (hsym : ∀ k ≤ M, ∀ ξ, ‖iteratedFDeriv ℝ k a ξ‖ ≤ A * (1 + ‖ξ‖) ^ (μ - k)) :
    ∀ t : ℝ, 1 ≤ t →
      ‖∫ ξ, cexp (I * Θ ξ) * (a ξ * beta (t⁻¹ • ξ))‖ ≤
        dyC E M CV A μ * t ^ ((Module.finrank ℝ E : ℝ) + μ - M) := by
  have hA := symb_nonneg hsym
  have hβ := beta_bdOn' (E := E) M
  have hCβ := Cbeta_nonneg (E := E) M
  set Cβ := Cbeta E M
  set d := Module.finrank ℝ E
  set C := dyC E M CV A μ
  intro t ht
  have ht0 : 0 < t := by linarith
  set f : E → ℂ := fun ξ => cexp (I * Θ ξ) * (a ξ * beta (t⁻¹ • ξ))
  set b : E → ℂ := fun η => a (t • η) * ((beta η : ℝ) : ℂ)
  have hsub := MeasureTheory.Measure.integral_comp_smul (μ := volume) f t
  have hf : ∀ η, f (t • η) = cexp (I * t * Θ η) * b η := fun η => by
    simp only [f, b, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul, hhom t ht0]
    push_cast; ring_nf
  simp_rw [hf] at hsub
  have hb : ContDiff ℝ M b := (ha.comp (contDiff_const_smul t)).mul
    ((ofRealCLM.contDiff.comp beta_contDiff).of_le (by exact_mod_cast le_top))
  have hbK : tsupport b ⊆ annK := by
    refine (tsupport_mul_subset_right).trans ?_
    refine (tsupport_comp_subset (g := ofReal) ofReal_zero beta).trans beta_tsupport
  have hbB : BdOn annS M (2 ^ M * ((A * 20 ^ (|μ| + M) * t ^ μ) * Cβ)) b :=
    (scaled_bdOn ha hsym ht).cmul hβ (by positivity) hCβ isOpen_annS.uniqueDiffOn
  have hns := PDE.nonstat_bound annS isOpen_annS isCompact_annK annK_sub_annS hΘ hΘV ht0 M
    (by positivity) hCV hV hb hbK hbB
  have hdpos : (0 : ℝ) < t ^ d := by positivity
  have hint : ∫ ξ, f ξ = (t ^ d : ℝ) • ∫ η, cexp (I * t * Θ η) * b η := by
    rw [hsub, smul_smul, abs_of_pos (by positivity : (0:ℝ) < (t ^ d)⁻¹), mul_inv_cancel₀ hdpos.ne',
      one_smul]
  show ‖∫ ξ, f ξ‖ ≤ _
  rw [hint, norm_smul, Real.norm_eq_abs, abs_of_pos hdpos]
  have hexp : t ^ d * (t⁻¹ ^ M * t ^ μ) = t ^ ((d : ℝ) + μ - M) := by
    rw [Real.rpow_sub ht0, Real.rpow_add ht0, Real.rpow_natCast, Real.rpow_natCast, inv_pow]
    field_simp
  calc t ^ d * ‖∫ η, cexp (I * t * Θ η) * b η‖
      ≤ t ^ d * (t⁻¹ ^ M * ((2 * d * 2 ^ M * CV) ^ M * (2 ^ M * ((A * 20 ^ (|μ| + M) * t ^ μ) * Cβ)) *
          (volume : Measure E).real annK)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hns) hdpos.le
    _ = C * (t ^ d * (t⁻¹ ^ M * t ^ μ)) := by simp only [C, dyC]; ring
    _ = _ := by rw [hexp]

end InverseProblemsLean.FIO
