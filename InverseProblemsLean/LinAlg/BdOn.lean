import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import InverseProblemsLean.ODE.CkBound

/-!
# Uniformly bounded derivatives on a set

`BdOn s K C f`: `f` is `C^K` on `s` and `‖D^i f‖ ≤ C` on `s` for `i ≤ K` (derivatives within `s`).
Closure under pairing, composition (Faà di Bruno), continuous linear maps, and bounds for a
*fixed* smooth function on a set with compact closure (`BdOn.of_compact`).  Used to make the
regularity of the ray flow, the amplitudes and their recursion quantitative.
-/

open Set Filter Topology
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.LinAlg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- uniform bounds for the derivatives up to order `K` on `s` -/
def BdOn (s : Set E) (K : ℕ) (C : ℝ) (f : E → F) : Prop :=
  ContDiffOn ℝ K f s ∧ ∀ i ≤ K, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ i f s x‖ ≤ C

namespace BdOn

variable {s : Set E} {K : ℕ} {C D : ℝ} {f : E → F}

lemma mono (hf : BdOn s K C f) (hC : C ≤ D) : BdOn s K D f :=
  ⟨hf.1, fun i hi x hx => (hf.2 i hi x hx).trans hC⟩

lemma mono_K {K' : ℕ} (hf : BdOn s K C f) (hK : K' ≤ K) : BdOn s K' C f :=
  ⟨hf.1.of_le (by exact_mod_cast hK), fun i hi x hx => hf.2 i (hi.trans hK) x hx⟩

lemma nonneg (hf : BdOn s K C f) {x : E} (hx : x ∈ s) : 0 ≤ C :=
  (norm_nonneg _).trans (hf.2 0 (Nat.zero_le _) x hx)

lemma congr (hf : BdOn s K C f) {g : E → F} (hs : UniqueDiffOn ℝ s) (h : EqOn g f s) :
    BdOn s K C g := by
  refine ⟨hf.1.congr h, fun i hi x hx => ?_⟩
  rw [iteratedFDerivWithin_congr h hx]
  exact hf.2 i hi x hx

lemma subset {t : Set E} (hf : BdOn s K C f) (hts : t ⊆ s) (ho : IsOpen t) (hso : IsOpen s) :
    BdOn t K C f := by
  refine ⟨hf.1.mono hts, fun i hi x hx => ?_⟩
  rw [iteratedFDerivWithin_of_isOpen i ho hx, ← iteratedFDerivWithin_of_isOpen i hso (hts hx)]
  exact hf.2 i hi x (hts hx)

/-- pairing -/
lemma prodMk {g : E → G} (hf : BdOn s K C f) (hg : BdOn s K D g) (hs : UniqueDiffOn ℝ s) :
    BdOn s K (max C D) (fun x => (f x, g x)) := by
  refine ⟨hf.1.prodMk hg.1, fun i hi x hx => ?_⟩
  rw [iteratedFDerivWithin_prodMk (hf.1.contDiffWithinAt hx) (hg.1.contDiffWithinAt hx) hs hx
    (by exact_mod_cast hi), ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hf.2 i hi x hx) (hg.2 i hi x hx)

/-- composition with a continuous linear map on the left -/
lemma clm_comp (L : F →L[ℝ] G) (hf : BdOn s K C f) (hs : UniqueDiffOn ℝ s) :
    BdOn s K (‖L‖ * C) (fun x => L (f x)) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun i hi x hx => ?_⟩
  rw [show (fun x => L (f x)) = L ∘ f from rfl,
    L.iteratedFDerivWithin_comp_left (hf.1.contDiffWithinAt hx) hs hx (by exact_mod_cast hi)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hf.2 i hi x hx) (norm_nonneg _))

/-- **composition** (Faà di Bruno): `g` bounded by `C` on `t`, the derivatives of `f` of order
`1, …, K` bounded by `D` on `s`, `f(s) ⊆ t` -/
lemma comp {t : Set F} {g : F → G} (hg : BdOn t K C g) (hC : 0 ≤ C)
    (hfc : ContDiffOn ℝ K f s) (hfD : ∀ i, 1 ≤ i → i ≤ K → ∀ x ∈ s,
      ‖iteratedFDerivWithin ℝ i f s x‖ ≤ D)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hst : MapsTo f s t) :
    BdOn s K (K.factorial * C * max 1 D ^ K) (g ∘ f) := by
  refine ⟨hg.1.comp hfc hst, fun n hn x hx => ?_⟩
  have h := norm_iteratedFDerivWithin_comp_le hg.1 hfc (by exact_mod_cast hn) ht hs hst hx
    (C := C) (D := max 1 D) (fun i hi => hg.2 i (hi.trans hn) (f x) (hst hx))
    (fun i hi1 hi2 => (hfD i hi1 (hi2.trans hn) x hx).trans (by
      calc D ≤ max 1 D := le_max_right _ _
        _ = max 1 D ^ 1 := (pow_one _).symm
        _ ≤ max 1 D ^ i := pow_le_pow_right₀ (le_max_left _ _) hi1))
  refine h.trans ?_
  have h1 : (n.factorial : ℝ) ≤ K.factorial := by exact_mod_cast Nat.factorial_le hn
  have h2 : max 1 D ^ n ≤ max 1 D ^ K := pow_le_pow_right₀ (le_max_left _ _) hn
  have h3 : 0 ≤ max 1 D ^ n := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  calc (n.factorial : ℝ) * C * max 1 D ^ n ≤ K.factorial * C * max 1 D ^ n := by gcongr
    _ ≤ K.factorial * C * max 1 D ^ K := by gcongr

/-- **a fixed smooth function** has bounded derivatives on an open set with compact closure
inside its domain of smoothness -/
lemma of_compact [FiniteDimensional ℝ E] {u t : Set E} (hu : IsOpen u) (ht : IsOpen t)
    (hct : IsCompact (closure t)) (htu : closure t ⊆ u) {g : E → F} (hg : ContDiffOn ℝ ∞ g u)
    (K : ℕ) : ∃ C, BdOn t K C g := by
  have hcont : ∀ i : ℕ, ContinuousOn (iteratedFDeriv ℝ i g) u := fun i => by
    have := hg.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top) hu.uniqueDiffOn
    exact this.congr fun x hx => (iteratedFDerivWithin_of_isOpen i hu hx).symm
  have hb : ∀ i : ℕ, ∃ B, ∀ x ∈ closure t, ‖iteratedFDeriv ℝ i g x‖ ≤ B := fun i => by
    obtain ⟨B, hB⟩ := hct.exists_bound_of_continuousOn ((hcont i).mono htu)
    exact ⟨B, hB⟩
  choose B hB using hb
  refine ⟨∑ i ∈ Finset.range (K + 1), |B i|, (hg.mono (subset_closure.trans htu)).of_le (by exact_mod_cast le_top),
    fun i hi x hx => ?_⟩
  rw [iteratedFDerivWithin_of_isOpen i ht hx]
  refine (hB i x (subset_closure hx)).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

lemma add {g : E → F} (hf : BdOn s K C f) (hg : BdOn s K D g) (hs : UniqueDiffOn ℝ s) :
    BdOn s K (C + D) (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun i hi x hx => ?_⟩
  have h := iteratedFDerivWithin_add_apply (hf.1.contDiffWithinAt hx |>.of_le (by exact_mod_cast hi))
    (hg.1.contDiffWithinAt hx |>.of_le (by exact_mod_cast hi)) hs hx
  rw [show (fun x => f x + g x) = f + g from rfl, h]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 i hi x hx) (hg.2 i hi x hx))

lemma bilinear {g : E → G} {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℝ H']
    (B : F →L[ℝ] G →L[ℝ] H') (hf : BdOn s K C f) (hg : BdOn s K D g) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hs : UniqueDiffOn ℝ s) : BdOn s K (‖B‖ * (2 ^ K * (C * D))) (fun x => B (f x) (g x)) := by
  refine ⟨B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.1.prodMk hg.1), fun i hi x hx => ?_⟩
  refine (B.norm_iteratedFDerivWithin_le_of_bilinear hf.1 hg.1 hs hx (by exact_mod_cast hi)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg B)
  have hs' := ODE.sum_choose_le (n := i) (A := C) (B := D)
    (a := fun j => ‖iteratedFDerivWithin ℝ j f s x‖)
    (b := fun j => ‖iteratedFDerivWithin ℝ (i - j) g s x‖)
    (fun j hj => ⟨norm_nonneg _, hf.2 j (by omega) x hx⟩)
    (fun j hj => ⟨norm_nonneg _, hg.2 (i - j) (by omega) x hx⟩)
  refine hs'.trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)

lemma mul {f g : E → ℝ} (hf : BdOn s K C f) (hg : BdOn s K D g) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hs : UniqueDiffOn ℝ s) : BdOn s K (2 ^ K * (C * D)) (fun x => f x * g x) := by
  have h := bilinear (ContinuousLinearMap.mul ℝ ℝ) hf hg hC hD hs
  refine (h.mono ?_)
  calc ‖ContinuousLinearMap.mul ℝ ℝ‖ * (2 ^ K * (C * D)) ≤ 1 * (2 ^ K * (C * D)) := by
        gcongr; exact ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    _ = _ := one_mul _

/-- directional derivative -/
lemma dir (hs : IsOpen s) (hf : BdOn s (K + 1) C f) (e : E) :
    BdOn s K (C * ‖e‖) (fun p => fderiv ℝ f p e) := by
  have hc : ContDiffOn ℝ K (fderivWithin ℝ f s) s :=
    hf.1.fderivWithin hs.uniqueDiffOn (by push_cast; exact le_rfl)
  have heq : EqOn (fun p => fderiv ℝ f p e) (fun p => fderivWithin ℝ f s p e) s := fun p hp => by
    simp only [fderivWithin_of_isOpen hs hp]
  have hB : BdOn s K (C * ‖e‖) (fun p => fderivWithin ℝ f s p e) := by
    refine ⟨hc.clm_apply contDiffOn_const, fun i hi x hx => ?_⟩
    refine ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg ((norm_nonneg _).trans (hf.2 0 (by omega) x hx)) (norm_nonneg _)) fun m => ?_
    rw [iteratedFDerivWithin_clm_apply_const_apply hs.uniqueDiffOn hc (by exact_mod_cast hi) hx]
    have h1 := ((iteratedFDerivWithin ℝ i (fderivWithin ℝ f s) s x) m).le_opNorm e
    have h2 := (iteratedFDerivWithin ℝ i (fderivWithin ℝ f s) s x).le_opNorm m
    have h3 : ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ f s) s x‖ ≤ C := by
      rw [norm_iteratedFDerivWithin_fderivWithin hs.uniqueDiffOn hx]
      exact hf.2 (i + 1) (by omega) x hx
    calc ‖((iteratedFDerivWithin ℝ i (fderivWithin ℝ f s) s x) m) e‖
        ≤ ‖(iteratedFDerivWithin ℝ i (fderivWithin ℝ f s) s x) m‖ * ‖e‖ := h1
      _ ≤ (‖iteratedFDerivWithin ℝ i (fderivWithin ℝ f s) s x‖ * ∏ j, ‖m j‖) * ‖e‖ := by
          gcongr
      _ ≤ (C * ∏ j, ‖m j‖) * ‖e‖ := by gcongr
      _ = C * ‖e‖ * ∏ j, ‖m j‖ := by ring
  exact hB.congr hs.uniqueDiffOn heq

lemma sum {ι : Type*} (I : Finset ι) {f : ι → E → F} (hf : ∀ j ∈ I, BdOn s K C (f j))
    (hs : UniqueDiffOn ℝ s) : BdOn s K (I.card * C) (fun x => ∑ j ∈ I, f j x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨contDiffOn_const, fun i hi x hx => ?_⟩
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simp
    · rw [iteratedFDerivWithin_const_of_ne h0.ne'] <;> simp
  | insert a I ha ih =>
    have h1 := hf a (Finset.mem_insert_self _ _)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have := add h1 h2 hs
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    refine (this.mono ?_)
    push_cast; linarith

end BdOn

end InverseProblemsLean.LinAlg
