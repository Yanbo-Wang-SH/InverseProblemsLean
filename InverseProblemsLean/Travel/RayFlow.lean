import InverseProblemsLean.Travel.RayField
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Conservation of the Hamiltonian along the (cut-off) ray flow
-/

open Set Filter Topology InnerProductSpace
open scoped NNReal Gradient

namespace InverseProblemsLean.Travel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {n : F → ℝ} (hn : ContDiff ℝ 3 n) (hpos : ∀ x, 0 < n x)
include hn hpos

lemma inner_grad (x v : F) : ⟪v, ∇ n x⟫_ℝ = fderiv ℝ n x v := by
  rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply

/-- the differential of `H` -/
noncomputable def hamD (n : F → ℝ) (z δ : F × F) : ℝ :=
  ⟪z.2, δ.2⟫_ℝ / n z.1 ^ 2 - ‖z.2‖ ^ 2 * fderiv ℝ n z.1 δ.1 / n z.1 ^ 3

/-- chain rule for `H` along a curve -/
lemma ham_hasDerivWithinAt {γ : ℝ → F × F} {γ' : F × F} {s : Set ℝ} {t : ℝ}
    (hd : HasDerivWithinAt γ γ' s t) :
    HasDerivWithinAt (fun u => ham n (γ u)) (hamD n (γ t) γ') s t := by
  have hx : HasDerivWithinAt (fun u => (γ u).1) γ'.1 s t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := F) (F := F)).comp_hasDerivWithinAt t hd
  have hp : HasDerivWithinAt (fun u => (γ u).2) γ'.2 s t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := F) (F := F)).comp_hasDerivWithinAt t hd
  have hD : HasFDerivAt n (fderiv ℝ n (γ t).1) (γ t).1 :=
    ((hn.differentiable (by norm_num)) _).hasFDerivAt
  have hnx := hD.comp_hasDerivWithinAt t hx
  have hp2 : HasDerivWithinAt (fun u => ‖(γ u).2‖ ^ 2)
      (2 * ⟪(γ t).2, γ'.2⟫_ℝ) s t := HasDerivWithinAt.norm_sq hp
  have hn2 : HasDerivWithinAt (fun u => 2 * n (γ u).1 ^ 2)
      (2 * ((2 : ℕ) * n (γ t).1 ^ 1 * fderiv ℝ n (γ t).1 γ'.1)) s t := by
    have := (hnx.pow 2).const_mul 2
    simpa [Function.comp_def] using this
  have hq := hp2.div hn2 (by have := hpos (γ t).1; positivity)
  unfold ham
  refine hq.congr_deriv ?_
  unfold hamD
  have := (hpos (γ t).1).ne'
  field_simp
  ring

lemma hamD_rayV (z : F × F) : hamD n z (rayV n z) = 0 := by
  unfold hamD rayV
  simp only [map_smul, inner_smul_right, smul_eq_mul]
  rw [inner_grad hn hpos]
  have := (hpos z.1).ne'
  field_simp
  ring

/-- `H` has zero derivative along any trajectory of `c • V`. -/
lemma ham_deriv_zero (c : F × F → ℝ) {γ : ℝ → F × F} {s : Set ℝ} {t : ℝ}
    (hd : HasDerivWithinAt γ (rayVc n c (γ t)) s t) :
    HasDerivWithinAt (fun u => ham n (γ u)) 0 s t := by
  refine (ham_hasDerivWithinAt hn hpos hd).congr_deriv ?_
  have : hamD n (γ t) (rayVc n c (γ t)) = c (γ t) * hamD n (γ t) (rayV n (γ t)) := by
    unfold hamD rayVc
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, inner_smul_right, smul_eq_mul]
    ring
  rw [this, hamD_rayV hn hpos, mul_zero]

lemma continuous_ham : Continuous (ham n) := by
  unfold ham
  exact (continuous_snd.norm.pow 2).div (continuous_const.mul
    ((hn.continuous.comp continuous_fst).pow 2))
    fun z => by have := hpos z.1; positivity

lemma differentiable_ham : Differentiable ℝ (ham n) := by
  unfold ham
  have h1 : Differentiable ℝ n := hn.differentiable (by norm_num)
  intro z
  have h2 : DifferentiableAt ℝ (fun z : F × F => ‖z.2‖ ^ 2) z :=
    (differentiableAt_snd.norm_sq ℝ)
  have h3 : DifferentiableAt ℝ (fun z : F × F => 2 * n z.1 ^ 2) z :=
    (differentiableAt_const _).mul (((h1 _).comp z differentiableAt_fst).pow 2)
  have h4 : (2 * n z.1 ^ 2 : ℝ) ≠ 0 := by have := hpos z.1; positivity
  simp only [div_eq_mul_inv]
  exact h2.mul (h3.inv h4)

lemma fderiv_ham (z δ : F × F) : fderiv ℝ (ham n) z δ = hamD n z δ := by
  have hγ : HasDerivAt (fun s : ℝ => z + s • δ) δ 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const δ).const_add z
  have h1 : HasFDerivAt (ham n) (fderiv ℝ (ham n) z) (z + (0:ℝ) • δ) := by
    simpa using ((differentiable_ham hn hpos) z).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => ham n (z + s • δ)) (fderiv ℝ (ham n) z δ) 0 := by
    exact h1.comp_hasDerivAt (0:ℝ) hγ
  have h3 := ham_hasDerivWithinAt hn hpos (s := univ) hγ.hasDerivWithinAt
  rw [hasDerivWithinAt_univ] at h3
  simpa using h2.unique h3

/-- conservation of `H` along the flow -/
lemma ham_const (c : F × F → ℝ) {T : ℝ} {γ : ℝ → F × F}
    (hc : ContinuousOn γ (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (rayVc n c (γ t)) (Ici t) t) :
    ∀ t ∈ Icc 0 T, ham n (γ t) = ham n (γ 0) := by
  have hH := continuous_ham hn hpos
  have hcont : ContinuousOn (fun u => ham n (γ u)) (Icc 0 T) := hH.comp_continuousOn hc
  exact constant_of_has_deriv_right_zero hcont fun t ht => ham_deriv_zero hn hpos c (hd t ht)

end InverseProblemsLean.Travel
