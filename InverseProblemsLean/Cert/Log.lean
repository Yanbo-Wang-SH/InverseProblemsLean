import InverseProblemsLean.Cert.CExp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Verified enclosures of `π`, `log 2` and `log`

`log r = 2 ∑ t^{2k+1}/(2k+1)`, `t = (r-1)/(r+1)` (`Real.hasSum_log_sub_log_of_abs_lt_one`), with the
geometric tail bound for `0 ≤ t ≤ 1/2`; `log v = K log 2 + log (v/2^K)`.
-/

open Finset Real

namespace InverseProblemsLean.Cert
namespace I

/-- `π` -/
def piI : I := ⟨1069028584064966747858780876442842309226, 1069028584064966747862183700112051693862⟩

theorem mem_piI : piI.mem π := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hS : (S : ℝ) = 2 ^ 128 := by unfold S P; push_cast; ring
  unfold piI mem val
  rw [hS]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have : (1069028584064966747858780876442842309226 : ℝ) ≤ 3.14159265358979323846 * 2 ^ 128 := by
      norm_num
    push_cast; nlinarith
  · rw [le_div_iff₀ (by positivity)]
    have : (3.14159265358979323847 : ℝ) * 2 ^ 128 ≤ 1069028584064966747862183700112051693862 := by
      norm_num
    push_cast; nlinarith

/-- the series state: partial sum and `t^{2k+1}` -/
structure LS where
  sum : I
  pw : I

def logSteps (t t2 : I) : ℕ → LS
  | 0 => ⟨⟨0, 0⟩, t⟩
  | k + 1 =>
    let r := logSteps t t2 k
    ⟨r.sum + (r.pw * ofInt 2).divInt (2 * (k : ℤ) + 1), r.pw * t2⟩

theorem logSteps_sound {t t2 : I} {x : ℝ} (ht : t.mem x) (ht2 : t2.mem (x ^ 2)) (k : ℕ) :
    (logSteps t t2 k).sum.mem (∑ i ∈ range k, 2 * (1 / (2 * (i : ℝ) + 1)) * x ^ (2 * i + 1)) ∧
      (logSteps t t2 k).pw.mem (x ^ (2 * k + 1)) := by
  induction k with
  | zero => exact ⟨by simp [logSteps]; unfold mem val; simp, by simpa [logSteps] using ht⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [sum_range_succ]
      show ((logSteps t t2 k).sum + ((logSteps t t2 k).pw * ofInt 2).divInt (2 * (k : ℤ) + 1)).mem _
      have := mem_divInt (mem_mul h2 (mem_ofInt 2)) (d := 2 * (k : ℤ) + 1) (by positivity)
      have e : 2 * (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1) =
          x ^ (2 * k + 1) * ((2 : ℤ) : ℝ) / ((2 * (k : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [e]; exact mem_add h1 this
    · show ((logSteps t t2 k).pw * t2).mem _
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add]
      exact mem_mul h2 ht2

/-- the tail of the series -/
lemma log_tail {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (n : ℕ) :
    0 ≤ (log (1 + x) - log (1 - x)) - ∑ i ∈ range n, 2 * (1 / (2 * (i : ℝ) + 1)) * x ^ (2 * i + 1) ∧
    (log (1 + x) - log (1 - x)) - ∑ i ∈ range n, 2 * (1 / (2 * (i : ℝ) + 1)) * x ^ (2 * i + 1) ≤
      8 / 3 * x ^ (2 * n + 1) / (2 * n + 1) := by
  have habs : |x| < 1 := by rw [abs_of_nonneg hx0]; linarith
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
  set f : ℕ → ℝ := fun i => 2 * (1 / (2 * (i : ℝ) + 1)) * x ^ (2 * i + 1) with hf
  have ht : HasSum (fun i => f (i + n)) ((log (1 + x) - log (1 - x)) - ∑ i ∈ range n, f i) :=
    (hasSum_nat_add_iff' n).mpr hs
  have hpos : ∀ i, 0 ≤ f (i + n) := fun i => by positivity
  refine ⟨ht.nonneg hpos, ?_⟩
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hg := (hasSum_geometric_of_lt_one (by positivity) hx2).mul_left
    (2 * x ^ (2 * n + 1) / (2 * n + 1))
  refine (hasSum_le (fun i => ?_) ht hg).trans ?_
  · simp only [hf]
    have h1 : (1 : ℝ) / (2 * ((i + n : ℕ) : ℝ) + 1) ≤ 1 / (2 * n + 1) := by
      apply one_div_le_one_div_of_le (by positivity); push_cast; linarith [(i.cast_nonneg : (0:ℝ) ≤ i)]
    have h2 : x ^ (2 * (i + n) + 1) = x ^ (2 * n + 1) * (x ^ 2) ^ i := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [h2]
    have h3 : 0 ≤ x ^ (2 * n + 1) * (x ^ 2) ^ i := by positivity
    calc 2 * (1 / (2 * ((i + n : ℕ) : ℝ) + 1)) * (x ^ (2 * n + 1) * (x ^ 2) ^ i)
        ≤ 2 * (1 / (2 * n + 1)) * (x ^ (2 * n + 1) * (x ^ 2) ^ i) := by gcongr
      _ = _ := by ring
  · have h4 : 1 / (1 - x ^ 2) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    have h5 : 0 ≤ 2 * x ^ (2 * n + 1) / (2 * n + 1) := by positivity
    calc 2 * x ^ (2 * n + 1) / (2 * n + 1) * (1 - x ^ 2)⁻¹
        = 2 * x ^ (2 * n + 1) / (2 * n + 1) * (1 / (1 - x ^ 2)) := by rw [one_div]
      _ ≤ 2 * x ^ (2 * n + 1) / (2 * n + 1) * (4 / 3) := by gcongr
      _ = _ := by ring

/-- `log(1+x) - log(1-x)` for `x ∈ t ⊆ [0, 1/2]` -/
def logR (t : I) (n : ℕ) : I :=
  let r := logSteps t (t * t) n
  ⟨r.sum.lo, r.sum.hi + cdiv (r.pw.mag * 8) (3 * (2 * n + 1))⟩

theorem mem_logR {t : I} {x : ℝ} (ht : t.mem x) (h0 : 0 ≤ t.lo) (h1 : 2 * t.hi ≤ S) (n : ℕ) :
    (logR t n).mem (log (1 + x) - log (1 - x)) := by
  have hS := S_real_pos
  have hx0 : 0 ≤ x := le_trans (div_nonneg (by exact_mod_cast h0) hS.le) ht.1
  have hx1 : x ≤ 1 / 2 := by
    refine ht.2.trans ?_
    unfold val; rw [div_le_iff₀ hS]; have : (2 * t.hi : ℝ) ≤ S := by exact_mod_cast h1
    linarith
  have ht2 : (t * t).mem (x ^ 2) := by rw [sq]; exact mem_mul ht ht
  obtain ⟨hs, hp⟩ := logSteps_sound ht ht2 n
  obtain ⟨ta, tb⟩ := log_tail hx0 hx1 n
  set R := logSteps t (t * t) n
  have hpm := abs_le_mag hp
  have herr : 8 / 3 * x ^ (2 * n + 1) / (2 * n + 1) ≤
      val (cdiv (R.pw.mag * 8) (3 * (2 * n + 1))) := by
    refine le_trans ?_ (le_val_cdiv _ (by positivity))
    have e2 : val (R.pw.mag * 8) / ((3 * (2 * (n : ℤ) + 1) : ℤ) : ℝ) =
        8 / 3 * val R.pw.mag / (2 * n + 1) := by unfold val; push_cast; field_simp
    rw [e2]
    have : x ^ (2 * n + 1) ≤ val R.pw.mag := (le_abs_self _).trans hpm
    gcongr
  unfold logR mem
  simp only
  rw [val_add]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

lemma mem_of_sub {a b : I} {x : ℝ} (ha : a.mem x) (h1 : b.lo ≤ a.lo) (h2 : a.hi ≤ b.hi) :
    b.mem x := by
  have m1 : Monotone val := fun m n h => div_le_div_of_nonneg_right (by exact_mod_cast h)
    S_real_pos.le
  exact ⟨(m1 h1).trans ha.1, ha.2.trans (m1 h2)⟩

/-- `log 2` -/
def log2I : I := ⟨235865763225513294137944142764154474397, 235865763225513294137944142764154494402⟩

theorem mem_log2I : log2I.mem (log 2) := by
  have h := mem_logR (mem_ofFrac 1 (by norm_num : (0:ℤ) < 3)) (by decide +kernel)
    (by decide +kernel) 45
  have e : log (1 + (1:ℤ) / (3:ℤ)) - log (1 - (1:ℤ) / (3:ℤ)) = log 2 := by
    push_cast
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [e] at h
  exact mem_of_sub h (by decide +kernel) (by decide +kernel)

/-- `log` of a positive point `m / 2^P` -/
def logPt (m : ℤ) : I :=
  let K := Nat.log2 m.toNat
  let B : ℤ := 2 ^ K
  ofInt ((K : ℤ) - P) * log2I + logR (ofFrac (m - B) (m + B)) 45

theorem mem_logPt {m : ℤ} (hm : 0 < m) : (logPt m).mem (log (val m)) := by
  set K := Nat.log2 m.toNat with hK
  set B : ℤ := 2 ^ K with hB
  have hmn : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.le
  have hBle : B ≤ m := by
    have := Nat.log2_self_le (n := m.toNat) (by omega)
    rw [hB, ← hmn]; exact_mod_cast this
  have hlt : m < 2 * B := by
    have := Nat.lt_log2_self (n := m.toNat)
    rw [hB, ← hmn]; rw [pow_succ] at this; push_cast; linarith [(by exact_mod_cast this :
      ((m.toNat : ℤ)) < 2 ^ K * 2)]
  have hBpos : (0:ℤ) < B := by positivity
  have hd : (0:ℤ) < m + B := by omega
  have ht := mem_ofFrac (m - B) hd
  -- `t ∈ [0, 1/3)`
  have h0 : 0 ≤ (ofFrac (m - B) (m + B)).lo := by
    unfold ofFrac fdiv; exact Int.ediv_nonneg (by have := S_pos; positivity) hd.le
  have h1 : 2 * (ofFrac (m - B) (m + B)).hi ≤ S := by
    unfold ofFrac cdiv
    set a := (m - B) * S
    have hS := S_pos
    have hS6 : (6:ℤ) ≤ S := by unfold S P; norm_num
    have key := Int.lt_ediv_add_one_mul_self (-a) hd
    -- `q < a/d + 1`, i.e. `q * d < a + d`
    have hq : (-(-a / (m + B))) * (m + B) < a + (m + B) := by nlinarith
    have ha : 3 * a < S * (m + B) := by
      have : 3 * (m - B) < m + B := by omega
      calc 3 * a = (3 * (m - B)) * S := by ring
        _ < (m + B) * S := by exact mul_lt_mul_of_pos_right this hS
        _ = S * (m + B) := by ring
    by_contra hc; push_neg at hc
    have : S * (m + B) < 2 * (-(-a / (m + B))) * (m + B) := by
      exact mul_lt_mul_of_pos_right hc hd
    nlinarith
  have hsum := mem_add (mem_mul (mem_ofInt ((K : ℤ) - P)) mem_log2I) (mem_logR ht h0 h1 45)
  have e : log (val m) = (((K : ℤ) - P : ℤ) : ℝ) * log 2 +
      (log (1 + ((m - B : ℤ) : ℝ) / ((m + B : ℤ) : ℝ)) - log (1 - ((m - B : ℤ) : ℝ) / ((m + B : ℤ) : ℝ))) := by
    have hBr : (0:ℝ) < B := by exact_mod_cast hBpos
    have hmr : (0:ℝ) < m := by exact_mod_cast hm
    have hd' : (0:ℝ) < m + B := by linarith
    have e1 : 1 + ((m - B : ℤ) : ℝ) / ((m + B : ℤ) : ℝ) = 2 * m / (m + B) := by
      push_cast; field_simp; ring
    have e2 : 1 - ((m - B : ℤ) : ℝ) / ((m + B : ℤ) : ℝ) = 2 * B / (m + B) := by
      push_cast; field_simp; ring
    rw [e1, e2, ← Real.log_div (by positivity) (by positivity)]
    have e3 : 2 * (m : ℝ) / (m + B) / (2 * B / (m + B)) = m / B := by field_simp
    rw [e3]
    have hBK : (B : ℝ) = 2 ^ K := by rw [hB]; push_cast; ring
    have hSP : (S : ℝ) = 2 ^ P := by unfold S; push_cast; ring
    unfold val
    rw [hSP, Real.log_div hmr.ne' (by positivity), Real.log_div hmr.ne' hBr.ne', hBK,
      Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [e]; exact hsum

/-- `log` on a positive interval, by monotonicity -/
def logI (a : I) : I := ⟨(logPt a.lo).lo, (logPt a.hi).hi⟩

theorem mem_logI {a : I} {x : ℝ} (ha : a.mem x) (hpos : 0 < a.lo) : (logI a).mem (log x) := by
  have hS := S_real_pos
  have hlo : 0 < val a.lo := div_pos (by exact_mod_cast hpos) hS
  have hhi : 0 < a.hi := by
    by_contra h; push_neg at h
    have : val a.hi ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hS.le
    linarith [ha.1, ha.2]
  unfold logI mem
  exact ⟨(mem_logPt hpos).1.trans (Real.log_le_log hlo ha.1),
    (Real.log_le_log (hlo.trans_le ha.1) ha.2).trans (mem_logPt hhi).2⟩

end I
end InverseProblemsLean.Cert
