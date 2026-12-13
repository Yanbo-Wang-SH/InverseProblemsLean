import InverseProblemsLean.Cert.Interval

/-!
# Verified enclosures of `exp`

`expTay y n`: `∑_{k<n} y^k/k!` plus the Taylor remainder of `Real.exp_bound` (valid for
`|y| ≤ 1`); `expPt q`: `exp q = (exp (q/2^8))^(2^8)`; `expI`: monotone extension to intervals.
-/

open Finset

namespace InverseProblemsLean.Cert
namespace I

/-- state: enclosures of the partial sum `∑_{i<k} y^i/i!` and of the term `y^k/k!` -/
structure TS where
  sum : I
  term : I

/-- `k` steps of the Taylor sum -/
def taySteps (y : I) : ℕ → TS
  | 0 => ⟨⟨0, 0⟩, ofInt 1⟩
  | k + 1 =>
    let r := taySteps y k
    ⟨r.sum + r.term, (r.term * y).divInt ((k : ℤ) + 1)⟩

theorem taySteps_sound {y : I} {x : ℝ} (hy : y.mem x) (k : ℕ) :
    (taySteps y k).sum.mem (∑ i ∈ range k, x ^ i / i.factorial) ∧
      (taySteps y k).term.mem (x ^ k / k.factorial) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [taySteps, range_zero, sum_empty]
      unfold mem val; simp
    · simpa [taySteps] using mem_ofInt 1
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [sum_range_succ]; exact mem_add h1 h2
    · show (((taySteps y k).term * y).divInt ((k : ℤ) + 1)).mem _
      have e : x ^ (k + 1) / ((k + 1).factorial : ℝ) =
          x ^ k / (k.factorial : ℝ) * x / (((k : ℤ) + 1 : ℤ) : ℝ) := by
        rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp
      rw [e]
      exact mem_divInt (mem_mul h2 hy) (by positivity)

/-- `exp y` for `|y| ≤ 1`: the Taylor sum widened by the remainder bound
`|y|^n (n+1)/(n! n) ≤ |term_n| (n+1)/n` -/
def expTay (y : I) (n : ℕ) : I :=
  let r := taySteps y n
  r.sum.widen (cdiv (r.term.mag * ((n : ℤ) + 1)) n)

theorem mem_expTay {y : I} {x : ℝ} (hy : y.mem x) (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    (expTay y n).mem (Real.exp x) := by
  obtain ⟨hs, ht⟩ := taySteps_sound hy n
  have hb := Real.exp_bound hx hn
  set T := (taySteps y n).term
  have hmag := abs_le_mag ht
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  -- the remainder is at most `val (cdiv (mag * (n+1)) n)`
  have herr : |x| ^ n * ((n.succ : ℝ) / (n.factorial * n)) ≤
      val (cdiv (T.mag * ((n : ℤ) + 1)) n) := by
    refine le_trans ?_ (le_val_cdiv _ (by exact_mod_cast hn))
    have e1 : |x| ^ n * ((n.succ : ℝ) / (n.factorial * n)) =
        |x ^ n / n.factorial| * ((n : ℝ) + 1) / n := by
      rw [abs_div, abs_pow, Nat.abs_cast]; push_cast; field_simp
    rw [e1]
    have e2 : val (T.mag * ((n : ℤ) + 1)) / (n : ℤ) = val T.mag * ((n : ℝ) + 1) / n := by
      unfold val; push_cast; ring
    rw [e2]
    gcongr
  have hnn : 0 ≤ cdiv (T.mag * ((n : ℤ) + 1)) n := by
    have : (0:ℝ) ≤ val (cdiv (T.mag * ((n : ℤ) + 1)) n) := le_trans (by positivity) herr
    unfold val at this
    exact_mod_cast (div_nonneg_iff.mp this).elim (fun h => by exact_mod_cast h.1)
      (fun h => absurd h.2 (not_le.mpr S_real_pos))
  unfold expTay widen mem
  rw [val_sub, val_add]
  have hab := abs_le.mp (hb.trans herr)
  constructor <;> linarith [hs.1, hs.2, hab.1, hab.2]

/-- repeated squaring -/
def sqN (a : I) : ℕ → I
  | 0 => a
  | n + 1 => sqN (a * a) n

theorem mem_sqN {a : I} {x : ℝ} (ha : a.mem (Real.exp x)) (n : ℕ) :
    (sqN a n).mem (Real.exp (x * 2 ^ n)) := by
  induction n generalizing a x with
  | zero => simpa [sqN] using ha
  | succ n ih =>
    have h2 : (a * a).mem (Real.exp (x * 2)) := by
      rw [show x * 2 = x + x by ring, Real.exp_add]; exact mem_mul ha ha
    have := ih h2
    simp only [sqN]
    rw [show x * 2 ^ (n + 1) = x * 2 * 2 ^ n by ring]; exact this

/-- `exp` on an interval contained in `[-256, 256]`, by `exp x = (exp (x/256))^256` -/
def expPt (a : I) : I := sqN (expTay (a.divInt 256) 30) 8

lemma val_mul_S (n : ℤ) : val (n * S) = n := by
  unfold val; push_cast; field_simp [S_real_pos.ne']

theorem mem_expPt {a : I} {x : ℝ} (ha : a.mem x) (hm : a.mag ≤ 256 * S) :
    (expPt a).mem (Real.exp x) := by
  have hx : |x| ≤ 256 := by
    have h := abs_le_mag ha
    have : val a.mag ≤ val (256 * S) := div_le_div_of_nonneg_right (by exact_mod_cast hm)
      S_real_pos.le
    rw [val_mul_S] at this; push_cast at this; linarith
  have hy : |x / ((256 : ℤ) : ℝ)| ≤ 1 := by
    rw [abs_div]; push_cast; rw [abs_of_pos (by norm_num : (0:ℝ) < 256)]
    rw [div_le_one (by norm_num)]; exact hx
  have h1 := mem_expTay (mem_divInt ha (by norm_num : (0:ℤ) < 256)) hy (n := 30) (by norm_num)
  have := mem_sqN h1 8
  unfold expPt
  convert this using 2; push_cast; ring

/-- `exp` on an interval with `hi ≤ 256`, by monotonicity (endpoints below `-256` clamp) -/
def expI (a : I) : I :=
  ⟨if -(256 * S) ≤ a.lo then (expPt ⟨a.lo, a.lo⟩).lo else 0,
   (expPt ⟨max a.hi (-(256 * S)), max a.hi (-(256 * S))⟩).hi⟩

theorem mem_expI {a : I} {x : ℝ} (ha : a.mem x) (hm : a.hi ≤ 256 * S) :
    (expI a).mem (Real.exp x) := by
  have hS := S_pos
  have hlh : a.lo ≤ a.hi := by
    have := ha.1.trans ha.2
    unfold val at this
    exact_mod_cast (div_le_div_iff_of_pos_right S_real_pos).mp this
  unfold expI mem
  constructor
  · split_ifs with h
    · have hp : (⟨a.lo, a.lo⟩ : I).mem (val a.lo) := ⟨le_rfl, le_rfl⟩
      have hmag : (⟨a.lo, a.lo⟩ : I).mag ≤ 256 * S := by
        unfold mag; simp only [max_le_iff]; constructor <;> omega
      exact ((mem_expPt hp hmag).1).trans (Real.exp_le_exp.mpr ha.1)
    · unfold val; simp; exact (Real.exp_pos x).le
  · set m := max a.hi (-(256 * S))
    have hp : (⟨m, m⟩ : I).mem (val m) := ⟨le_rfl, le_rfl⟩
    have hmag : (⟨m, m⟩ : I).mag ≤ 256 * S := by
      unfold mag; simp only [max_le_iff]; constructor <;> omega
    refine le_trans ?_ (mem_expPt hp hmag).2
    refine Real.exp_le_exp.mpr (ha.2.trans ?_)
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) S_real_pos.le

end I
end InverseProblemsLean.Cert
