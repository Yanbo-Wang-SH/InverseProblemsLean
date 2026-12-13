import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Non-stationarity of the phase outside the medium

After its last exit from the unit ball a ray is a straight line `z = p + t e`.  If `|z| ≥ 1 + ρ`,
`t ∈ [ρ, 2 + 2ρ]` and `p, x` lie in the closed unit ball, then the direction `ω` from `z` to `x`
satisfies `e · ω ≤ 1 - c` with `c > 0` depending only on `ρ` (compactness and convexity).
-/

open Set Filter Topology Metric InnerProductSpace

namespace InverseProblemsLean.Travel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem nonstat {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c > 0, ∀ p ∈ closedBall (0 : F) 1, ∀ x ∈ closedBall (0 : F) 1, ∀ e : F, ‖e‖ = 1 →
      ∀ t ∈ Icc ρ (2 + 2 * ρ), 1 + ρ ≤ ‖p + t • e‖ →
        ⟪e, (‖x - (p + t • e)‖)⁻¹ • (x - (p + t • e))⟫_ℝ ≤ 1 - c := by
  set K : Set (F × F × F × ℝ) := {k | k.1 ∈ closedBall (0 : F) 1 ∧ k.2.1 ∈ closedBall (0 : F) 1 ∧
    ‖k.2.2.1‖ = 1 ∧ k.2.2.2 ∈ Icc ρ (2 + 2 * ρ) ∧ 1 + ρ ≤ ‖k.1 + k.2.2.2 • k.2.2.1‖}
  set w : F × F × F × ℝ → F := fun k => k.2.1 - (k.1 + k.2.2.2 • k.2.2.1)
  set φ : F × F × F × ℝ → ℝ := fun k => 1 - ⟪k.2.2.1, (‖w k‖)⁻¹ • w k⟫_ℝ
  have hwc : Continuous w := (continuous_fst.comp continuous_snd).sub
    (continuous_fst.add ((continuous_snd.comp (continuous_snd.comp continuous_snd)).smul
      (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have hw0 : ∀ k ∈ K, w k ≠ 0 := by
    rintro k ⟨hp, hx, he, ht, hz⟩ h0
    have : k.2.1 = k.1 + k.2.2.2 • k.2.2.1 := sub_eq_zero.mp h0
    rw [mem_closedBall, dist_zero_right] at hx
    rw [← this] at hz
    linarith
  -- compactness of `K`
  have hK : IsCompact K := by
    have hB : IsCompact (closedBall (0 : F) 1 ×ˢ closedBall (0 : F) 1 ×ˢ closedBall (0 : F) 1 ×ˢ
        Icc ρ (2 + 2 * ρ)) :=
      (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
        ((isCompact_closedBall _ _).prod isCompact_Icc))
    refine hB.of_isClosed_subset ?_ ?_
    · have h1 : IsClosed {k : F × F × F × ℝ | ‖k.2.2.1‖ = 1} :=
        isClosed_eq (continuous_norm.comp (continuous_fst.comp (continuous_snd.comp
          continuous_snd))) continuous_const
      have h2 : IsClosed {k : F × F × F × ℝ | 1 + ρ ≤ ‖k.1 + k.2.2.2 • k.2.2.1‖} :=
        isClosed_le continuous_const (continuous_norm.comp (continuous_fst.add
          ((continuous_snd.comp (continuous_snd.comp continuous_snd)).smul
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))))
      have e : K = (Prod.fst ⁻¹' closedBall (0 : F) 1) ∩
          ((fun k : F × F × F × ℝ => k.2.1) ⁻¹' closedBall (0 : F) 1) ∩
          {k : F × F × F × ℝ | ‖k.2.2.1‖ = 1} ∩
          ((fun k : F × F × F × ℝ => k.2.2.2) ⁻¹' Icc ρ (2 + 2 * ρ)) ∩
          {k : F × F × F × ℝ | 1 + ρ ≤ ‖k.1 + k.2.2.2 • k.2.2.1‖} := by
        ext k; simp only [K, mem_setOf_eq, mem_inter_iff, mem_preimage, and_assoc]
      rw [e]
      exact ((((isClosed_closedBall.preimage continuous_fst).inter
        (isClosed_closedBall.preimage (continuous_fst.comp continuous_snd))).inter h1).inter
        (isClosed_Icc.preimage (continuous_snd.comp (continuous_snd.comp continuous_snd)))).inter h2
    · rintro k ⟨hp, hx, he, ht, -⟩
      exact ⟨hp, hx, by rw [mem_closedBall, dist_zero_right, he], ht⟩
  -- positivity of `φ` on `K`
  have hpos : ∀ k ∈ K, 0 < φ k := by
    intro k hk
    obtain ⟨hp, hx, he, ht, hz⟩ := hk
    have hw := hw0 k ⟨hp, hx, he, ht, hz⟩
    have hwn : 0 < ‖w k‖ := norm_pos_iff.mpr hw
    simp only [φ, inner_smul_right, sub_pos]
    have hcs : ⟪k.2.2.1, w k⟫_ℝ ≤ ‖w k‖ := by
      have := real_inner_le_norm k.2.2.1 (w k); rwa [he, one_mul] at this
    rcases lt_or_eq_of_le hcs with h | h
    · rw [inv_mul_lt_iff₀ hwn, mul_one]; exact h
    · exfalso
      -- equality in Cauchy–Schwarz: `w = ‖w‖ e`
      have heq : ‖w k‖ • k.2.2.1 = ‖k.2.2.1‖ • w k :=
        inner_eq_norm_mul_iff_real.mp (by rw [he, one_mul]; exact h)
      rw [he, one_smul] at heq
      -- `z = p + t e` lies on the segment `[p, x]`
      set t := k.2.2.2
      set s := ‖w k‖
      have ht0 : 0 < t := hρ.trans_le ht.1
      have hx' : k.2.1 = k.1 + (t + s) • k.2.2.1 := by
        have : k.2.1 = w k + (k.1 + t • k.2.2.1) := (sub_add_cancel _ _).symm
        rw [this, ← heq, add_smul]; abel
      have hz' : k.1 + t • k.2.2.1 = (s / (t + s)) • k.1 + (t / (t + s)) • k.2.1 := by
        rw [hx', smul_add, smul_smul, ← add_assoc, ← add_smul]
        have hts : 0 < t + s := by positivity
        rw [← add_div, add_comm s t, div_self hts.ne', one_smul, div_mul_cancel₀ _ hts.ne']
      have hmem : k.1 + t • k.2.2.1 ∈ closedBall (0 : F) 1 := by
        rw [hz']
        exact (convex_closedBall (0 : F) 1) hp hx (by positivity) (by positivity)
          (by rw [← add_div, add_comm, div_self (by positivity)])
      rw [mem_closedBall, dist_zero_right] at hmem
      linarith
  have hφc : ContinuousOn φ K := by
    intro k hk
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_const.sub (ContinuousAt.inner ?_ ?_)
    · exact (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt
    · exact ((continuous_norm.comp hwc).continuousAt.inv₀ (norm_ne_zero_iff.mpr (hw0 k hk))).smul
        hwc.continuousAt
  obtain ⟨c, hc0, hc⟩ := hK.exists_forall_le' hφc hpos
  refine ⟨c, hc0, fun p hp x hx e he t ht hz => ?_⟩
  have := hc (p, x, e, t) ⟨hp, hx, he, ht, hz⟩
  simp only [φ, w] at this
  linarith

end InverseProblemsLean.Travel
