import InverseProblemsLean.LinAlg.BdOn

/-!
# Faà di Bruno with bounds on derivatives of order `≥ 1` only
-/

open Set

namespace InverseProblemsLean.LinAlg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma iteratedFDerivWithin_add_const_of_pos {K : ℕ} {s : Set E} {g : E → G} (hg : ContDiffOn ℝ K g s)
    (hs : UniqueDiffOn ℝ s) (c : G) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ K) {x : E} (hx : x ∈ s) :
    iteratedFDerivWithin ℝ i (fun y => g y + c) s x = iteratedFDerivWithin ℝ i g s x := by
  have h := iteratedFDerivWithin_add_apply (f := g) (g := fun _ => c)
    ((hg.contDiffWithinAt hx).of_le (by exact_mod_cast hi)) contDiffWithinAt_const hs hx
  rw [show (fun y => g y + c) = g + fun _ => c from rfl, h,
    iteratedFDerivWithin_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, add_zero]

/-- derivative bounds of order `1, …, K` of `g ∘ f` from those of `g` and `f` -/
lemma norm_iteratedFDerivWithin_comp_le1 {K : ℕ} {s : Set E} {t : Set F} {g : F → G} {f : E → F}
    {C D : ℝ} (hg : ContDiffOn ℝ K g t) (hC : 0 ≤ C)
    (hgC : ∀ i, 1 ≤ i → i ≤ K → ∀ y ∈ t, ‖iteratedFDerivWithin ℝ i g t y‖ ≤ C)
    (hfc : ContDiffOn ℝ K f s)
    (hfD : ∀ i, 1 ≤ i → i ≤ K → ∀ x ∈ s, ‖iteratedFDerivWithin ℝ i f s x‖ ≤ D)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hst : MapsTo f s t) :
    ∀ i, 1 ≤ i → i ≤ K → ∀ x ∈ s,
      ‖iteratedFDerivWithin ℝ i (g ∘ f) s x‖ ≤ K.factorial * C * max 1 D ^ K := by
  intro n hn1 hn x hx
  set c := g (f x) with hc
  set g' : F → G := fun y => g y + (-c) with hg'
  have hg'c : ContDiffOn ℝ K g' t := hg.add contDiffOn_const
  have hnK : ((n : ℕ) : WithTop ℕ∞) ≤ (K : WithTop ℕ∞) := by exact_mod_cast hn
  have h := norm_iteratedFDerivWithin_comp_le hg'c hfc hnK ht hs hst hx (C := C) (D := max 1 D)
    (fun i hi => by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        rw [norm_iteratedFDerivWithin_zero]
        simp [hg', hc, hC]
      · rw [iteratedFDerivWithin_add_const_of_pos hg ht (-c) h0 (hi.trans hn) (hst hx)]
        exact hgC i h0 (hi.trans hn) _ (hst hx))
    (fun i hi1 hi2 => (hfD i hi1 (hi2.trans hn) x hx).trans (by
      calc D ≤ max 1 D := le_max_right _ _
        _ = max 1 D ^ 1 := (pow_one _).symm
        _ ≤ max 1 D ^ i := pow_le_pow_right₀ (le_max_left _ _) hi1))
  have heq : iteratedFDerivWithin ℝ n (g' ∘ f) s x = iteratedFDerivWithin ℝ n (g ∘ f) s x :=
    iteratedFDerivWithin_add_const_of_pos (g := g ∘ f) (hg.comp hfc hst) hs (-c) hn1 hn hx
  rw [heq] at h
  refine h.trans ?_
  have h1 : (n.factorial : ℝ) ≤ K.factorial := by exact_mod_cast Nat.factorial_le hn
  have h2 : max 1 D ^ n ≤ max 1 D ^ K := pow_le_pow_right₀ (le_max_left _ _) hn
  have h3 : 0 ≤ max 1 D ^ n := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  calc (n.factorial : ℝ) * C * max 1 D ^ n ≤ K.factorial * C * max 1 D ^ n := by gcongr
    _ ≤ K.factorial * C * max 1 D ^ K := by gcongr

end InverseProblemsLean.LinAlg
