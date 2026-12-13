import InverseProblemsLean.Cert.Log

/-!
# Faster (shorter) series for `exp`, complex `exp` and `log`

Same constructions as in `Exp`, `CExp`, `Log` with stronger argument reduction and fewer terms
(relative accuracy about `1e-12`), for the bulk certificates.
-/

open Finset Real

namespace InverseProblemsLean.Cert
namespace I

/-- `exp` on `[-256, 256]`: `exp x = (exp (x/2^10))^(2^10)`, 12 Taylor terms -/
def expF (a : I) : I := sqN (expTay (a.divInt 1024) 12) 10

theorem mem_expF {a : I} {x : ℝ} (ha : a.mem x) (hm : a.mag ≤ 256 * S) :
    (expF a).mem (Real.exp x) := by
  have hx : |x| ≤ 256 := by
    have h := abs_le_mag ha
    have : val a.mag ≤ val (256 * S) := div_le_div_of_nonneg_right (by exact_mod_cast hm)
      S_real_pos.le
    rw [val_mul_S] at this; push_cast at this; linarith
  have hy : |x / ((1024 : ℤ) : ℝ)| ≤ 1 := by
    rw [abs_div]; push_cast; rw [abs_of_pos (by norm_num : (0:ℝ) < 1024)]
    rw [div_le_one (by norm_num)]; linarith
  have h1 := mem_expTay (mem_divInt ha (by norm_num : (0:ℤ) < 1024)) hy (n := 12) (by norm_num)
  have := mem_sqN h1 10
  unfold expF
  convert this using 2; push_cast; ring

def expIF (a : I) : I :=
  ⟨if -(256 * S) ≤ a.lo then (expF ⟨a.lo, a.lo⟩).lo else 0,
   (expF ⟨max a.hi (-(256 * S)), max a.hi (-(256 * S))⟩).hi⟩

theorem mem_expIF {a : I} {x : ℝ} (ha : a.mem x) (hm : a.hi ≤ 256 * S) :
    (expIF a).mem (Real.exp x) := by
  have hS := S_pos
  have hlh : a.lo ≤ a.hi := by
    have := ha.1.trans ha.2
    unfold val at this
    exact_mod_cast (div_le_div_iff_of_pos_right S_real_pos).mp this
  unfold expIF mem
  constructor
  · split_ifs with h
    · have hp : (⟨a.lo, a.lo⟩ : I).mem (val a.lo) := ⟨le_rfl, le_rfl⟩
      have hmag : (⟨a.lo, a.lo⟩ : I).mag ≤ 256 * S := by
        unfold mag; simp only [max_le_iff]; constructor <;> omega
      exact ((mem_expF hp hmag).1).trans (Real.exp_le_exp.mpr ha.1)
    · unfold val; simp; exact (Real.exp_pos x).le
  · set m := max a.hi (-(256 * S))
    have hp : (⟨m, m⟩ : I).mem (val m) := ⟨le_rfl, le_rfl⟩
    have hmag : (⟨m, m⟩ : I).mag ≤ 256 * S := by
      unfold mag; simp only [max_le_iff]; constructor <;> omega
    refine le_trans ?_ (mem_expF hp hmag).2
    refine Real.exp_le_exp.mpr (ha.2.trans ?_)
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) S_real_pos.le

def logPtN (n : ℕ) (m : ℤ) : I :=
  let K := Nat.log2 m.toNat
  let B : ℤ := 2 ^ K
  ofInt ((K : ℤ) - P) * log2I + logR (ofFrac (m - B) (m + B)) n

theorem mem_logPtN (n : ℕ) {m : ℤ} (hm : 0 < m) : (logPtN n m).mem (log (val m)) := by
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
  have hsum := mem_add (mem_mul (mem_ofInt ((K : ℤ) - P)) mem_log2I) (mem_logR ht h0 h1 n)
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
def logIF (a : I) : I := ⟨(logPtN 14 a.lo).lo, (logPtN 14 a.hi).hi⟩

theorem mem_logIF {a : I} {x : ℝ} (ha : a.mem x) (hpos : 0 < a.lo) : (logIF a).mem (log x) := by
  have hS := S_real_pos
  have hlo : 0 < val a.lo := div_pos (by exact_mod_cast hpos) hS
  have hhi : 0 < a.hi := by
    by_contra h; push_neg at h
    have : val a.hi ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hS.le
    linarith [ha.1, ha.2]
  unfold logIF mem
  exact ⟨(mem_logPtN 14 hpos).1.trans (Real.log_le_log hlo ha.1),
    (Real.log_le_log (hlo.trans_le ha.1) ha.2).trans (mem_logPtN 14 hhi).2⟩
end I

namespace CI

/-- complex `exp` for `‖z‖ ≤ 8`: `(exp (z/128))^128`, 8 Taylor terms -/
def cexpF (a : CI) : CI := sqN (cexpTay (a.divInt 128) 8) 7

theorem mem_cexpF {a : CI} {z : ℂ} (ha : a.mem z) (hm : a.magSum ≤ 8 * S) :
    (cexpF a).mem (Complex.exp z) := by
  have hz : ‖z‖ ≤ 8 := by
    have h := norm_le_magSum ha
    have : val a.magSum ≤ val (8 * S) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hm) S_real_pos.le
    rw [I.val_mul_S] at this; push_cast at this; linarith
  have hy : ‖z / ((128 : ℤ) : ℂ)‖ ≤ 1 := by
    rw [norm_div]; push_cast; rw [Complex.norm_ofNat, div_le_one (by norm_num)]; linarith
  have h1 := mem_cexpTay (mem_divInt ha (by norm_num : (0:ℤ) < 128)) hy (n := 8) (by norm_num)
  have := mem_sqN h1 7
  unfold cexpF
  convert this using 2; push_cast; ring

end CI
end InverseProblemsLean.Cert
