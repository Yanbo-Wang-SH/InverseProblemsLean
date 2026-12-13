import InverseProblemsLean.Cert.GammaSer

/-!
# Verified point enclosures of `Γ(s)`, `1 ≤ s ≤ 2`

`T = 64`, `T^s = exp(6 s log 2)`; the partial sums `∑_{k<n} (-1)^k T^{s+k}/(k!(s+k))` are
computed with intervals, `n = 200`; by `gamma_bounds` the enclosure is
`[A_{200}, A_{201} + 2e^{-32}]`.
-/

open Finset Real

namespace InverseProblemsLean.Cert
namespace I

structure GS where
  sum : I
  c : I

/-- the sum without the factor `T^s` -/
noncomputable def gB (x : ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, (-64 : ℝ) ^ k / k.factorial * (x + k)⁻¹

lemma gA_eq (x : ℝ) (n : ℕ) : gA x 64 n = (64:ℝ) ^ x * gB x n := by
  unfold gA gB; rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Real.rpow_add (by norm_num), Real.rpow_natCast, neg_pow (64:ℝ)]; field_simp

/-- `k` steps: `sum ∋ ∑_{j<k} c_j/(s+j)`, `c ∋ (-64)^k/k!` -/
def gSteps (s : I) : ℕ → GS
  | 0 => ⟨⟨0, 0⟩, ofInt 1⟩
  | k + 1 =>
    let r := gSteps s k
    ⟨r.sum + r.c * (s + ofInt k).inv, (r.c * ofInt (-64)).divInt ((k : ℤ) + 1)⟩

theorem gSteps_sound {s : I} {x : ℝ} (hs : s.mem x)
    (hpos : ∀ k : ℕ, 0 < (s + ofInt k).lo) (k : ℕ) :
    (gSteps s k).sum.mem (gB x k) ∧
      (gSteps s k).c.mem ((-64 : ℝ) ^ k / k.factorial) := by
  induction k with
  | zero =>
    refine ⟨?_, by simpa [gSteps] using mem_ofInt 1⟩
    simp only [gSteps, gB, range_zero, sum_empty]; unfold mem val; simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · show ((gSteps s k).sum + (gSteps s k).c * (s + ofInt k).inv).mem _
      unfold gB; rw [sum_range_succ]
      have hsk : (s + ofInt k).mem (x + k) := by
        have := mem_add hs (mem_ofInt k); push_cast at this; exact this
      exact mem_add h1 (mem_mul h2 (mem_inv hsk (hpos k)))
    · show (((gSteps s k).c * ofInt (-64)).divInt ((k : ℤ) + 1)).mem _
      have e : (-64 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) =
          (-64 : ℝ) ^ k / k.factorial * ((-64 : ℤ) : ℝ) / (((k : ℤ) + 1 : ℤ) : ℝ) := by
        rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp
      rw [e]; exact mem_divInt (mem_mul h2 (mem_ofInt _)) (by positivity)

/-- `2 e^{-32}` -/
def tailI : I := ofInt 2 * expPt (ofInt (-32))

/-- `Γ` at a point `s ∈ [1, 2]` -/
def gamPt (s : I) : I :=
  let Ts := expPt (s * (ofInt 6 * log2I))
  let r := gSteps s 200
  ⟨(r.sum * Ts).lo, ((r.sum + r.c * (s + ofInt 200).inv) * Ts + tailI).hi⟩

set_option maxRecDepth 100000 in
theorem mem_gamPt {s : I} {x : ℝ} (hs : s.mem x) (h1 : S ≤ s.lo) (h2 : s.hi ≤ 2 * S)
    (hmag : (s * (ofInt 6 * log2I)).mag ≤ 256 * S) :
    (gamPt s).mem (Real.Gamma x) := by
  have hS := S_real_pos
  have hx1 : 1 ≤ x := by
    refine le_trans ?_ hs.1; unfold val; rw [le_div_iff₀ hS]; simpa using (by exact_mod_cast h1 :
      ((S : ℤ) : ℝ) ≤ s.lo)
  have hx2 : x ≤ 2 := by
    refine hs.2.trans ?_; unfold val; rw [div_le_iff₀ hS]; exact_mod_cast h2
  -- `T^x = exp(6 x log 2)`
  have harg : (s * (ofInt 6 * log2I)).mem (x * (6 * Real.log 2)) := by
    have := mem_mul hs (mem_mul (mem_ofInt 6) mem_log2I); push_cast at this; exact this
  have hTs : (expPt (s * (ofInt 6 * log2I))).mem ((64:ℝ) ^ x) := by
    have := mem_expPt harg hmag
    rw [Real.rpow_def_of_pos (by norm_num), show Real.log 64 = 6 * Real.log 2 by
      rw [show (64:ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num]
    rw [mul_comm]; exact this
  have hpos : ∀ k : ℕ, 0 < (s + ofInt k).lo := fun k => by
    show 0 < s.lo + (k : ℤ) * S
    have := S_pos; have : (0:ℤ) ≤ k := by positivity
    nlinarith
  obtain ⟨hB, hc⟩ := gSteps_sound hs hpos 200
  obtain ⟨hlo, hhi⟩ := gamma_bounds hx1 hx2 (T := 64) (by norm_num) 100
  have hsk : (s + ofInt 200).mem (x + 200) := by
    have := mem_add hs (mem_ofInt 200); push_cast at this; exact this
  have hnext := mem_mul hc (mem_inv hsk (hpos 200))
  have htail : tailI.mem (2 * Real.exp (-(64 / 2))) := by
    have := mem_mul (mem_ofInt 2) (mem_expPt (mem_ofInt (-32)) (by decide +kernel))
    push_cast at this; norm_num at this ⊢; exact this
  have hlow := mem_mul hB hTs
  have hup := mem_add (mem_mul (mem_add hB hnext) hTs) htail
  have e : gA x 64 (2 * 100 + 1) = (gB x 200 + (-64 : ℝ) ^ 200 / (200 : ℕ).factorial *
      (x + 200)⁻¹) * 64 ^ x := by
    rw [gA_eq]; unfold gB; rw [show 2 * 100 + 1 = 200 + 1 by norm_num, sum_range_succ]; ring
  have e0 : gA x 64 (2 * 100) = gB x 200 * 64 ^ x := by rw [gA_eq]; ring
  unfold gamPt mem
  refine ⟨hlow.1.trans (by rw [← e0]; exact hlo), ?_⟩
  refine hhi.trans ?_
  rw [e]; exact hup.2

end I
end InverseProblemsLean.Cert
