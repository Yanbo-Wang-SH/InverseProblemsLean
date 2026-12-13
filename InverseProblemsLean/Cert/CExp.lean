import InverseProblemsLean.Cert.Exp

/-!
# Complex intervals and verified `exp` of complex arguments

`CI`: rectangles `re × im`.  `cexpTay`: Taylor sum with the remainder of `Complex.exp_bound`
(`‖z‖ ≤ 1`); `cexpPt`: `exp z = (exp (z/8))^8`.
-/

open Finset Complex

namespace InverseProblemsLean.Cert

structure CI where
  re : I
  im : I

namespace CI

def mem (a : CI) (z : ℂ) : Prop := a.re.mem z.re ∧ a.im.mem z.im

def add (a b : CI) : CI := ⟨a.re + b.re, a.im + b.im⟩
def mul (a b : CI) : CI := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def divInt (a : CI) (d : ℤ) : CI := ⟨a.re.divInt d, a.im.divInt d⟩
def widen (a : CI) (e : ℤ) : CI := ⟨a.re.widen e, a.im.widen e⟩
/-- an upper bound for `‖z‖`: `|re| + |im|` -/
def magSum (a : CI) : ℤ := a.re.mag + a.im.mag

instance : Add CI := ⟨add⟩
instance : Mul CI := ⟨mul⟩

theorem mem_add {a b : CI} {z w : ℂ} (ha : a.mem z) (hb : b.mem w) : (a + b).mem (z + w) := by
  show (add a b).mem _
  exact ⟨by rw [Complex.add_re]; exact I.mem_add ha.1 hb.1,
    by rw [Complex.add_im]; exact I.mem_add ha.2 hb.2⟩

theorem mem_mul {a b : CI} {z w : ℂ} (ha : a.mem z) (hb : b.mem w) : (a * b).mem (z * w) := by
  show (mul a b).mem _
  refine ⟨?_, ?_⟩
  · rw [Complex.mul_re]; exact I.mem_sub (I.mem_mul ha.1 hb.1) (I.mem_mul ha.2 hb.2)
  · rw [Complex.mul_im]; exact I.mem_add (I.mem_mul ha.1 hb.2) (I.mem_mul ha.2 hb.1)

theorem mem_divInt {a : CI} {z : ℂ} (ha : a.mem z) {d : ℤ} (hd : 0 < d) :
    (a.divInt d).mem (z / d) := by
  refine ⟨?_, ?_⟩
  · have := I.mem_divInt ha.1 hd
    simpa [Complex.div_re, Complex.normSq_intCast] using
      (show (a.divInt d).re.mem ((z / d).re) by
        rw [show (z / (d : ℂ)).re = z.re / d by
          rw [Complex.div_intCast_re]]; exact this)
  · have := I.mem_divInt ha.2 hd
    show (a.divInt d).im.mem ((z / d).im)
    rw [Complex.div_intCast_im]; exact this

lemma norm_le_magSum {a : CI} {z : ℂ} (ha : a.mem z) : ‖z‖ ≤ val a.magSum := by
  unfold magSum; rw [I.val_add]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans
    (add_le_add (I.abs_le_mag ha.1) (I.abs_le_mag ha.2))

theorem mem_widen {a : CI} {z w : ℂ} (ha : a.mem z) {e : ℤ} (he : 0 ≤ e)
    (hzw : ‖w - z‖ ≤ val e) : (a.widen e).mem w := by
  have h1 : |w.re - z.re| ≤ val e := by
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hzw
  have h2 : |w.im - z.im| ≤ val e := by
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hzw
  unfold widen I.widen mem I.mem
  rw [I.val_sub, I.val_add, I.val_sub, I.val_add]
  have a1 := abs_le.mp h1; have a2 := abs_le.mp h2
  exact ⟨⟨by linarith [ha.1.1], by linarith [ha.1.2]⟩, ⟨by linarith [ha.2.1], by linarith [ha.2.2]⟩⟩

/-- Taylor state: partial sum and current term -/
structure TS where
  sum : CI
  term : CI

def taySteps (y : CI) : ℕ → TS
  | 0 => ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨I.ofInt 1, ⟨0, 0⟩⟩⟩
  | k + 1 =>
    let r := taySteps y k
    ⟨r.sum + r.term, (r.term * y).divInt ((k : ℤ) + 1)⟩

lemma mem_zero : (⟨⟨0, 0⟩, ⟨0, 0⟩⟩ : CI).mem 0 := by
  unfold mem I.mem val; simp

theorem taySteps_sound {y : CI} {z : ℂ} (hy : y.mem z) (k : ℕ) :
    (taySteps y k).sum.mem (∑ i ∈ range k, z ^ i / i.factorial) ∧
      (taySteps y k).term.mem (z ^ k / k.factorial) := by
  induction k with
  | zero =>
    refine ⟨by simpa [taySteps] using mem_zero, ?_⟩
    simp only [taySteps, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    refine ⟨by simpa using I.mem_ofInt 1, ?_⟩
    unfold I.mem val; simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [sum_range_succ]; exact mem_add h1 h2
    · show (((taySteps y k).term * y).divInt ((k : ℤ) + 1)).mem _
      have e : z ^ (k + 1) / ((k + 1).factorial : ℂ) =
          z ^ k / (k.factorial : ℂ) * z / (((k : ℤ) + 1 : ℤ) : ℂ) := by
        rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp
      rw [e]
      exact mem_divInt (mem_mul h2 hy) (by positivity)

/-- `exp z` for `‖z‖ ≤ 1` -/
def cexpTay (y : CI) (n : ℕ) : CI :=
  let r := taySteps y n
  r.sum.widen (cdiv (r.term.magSum * ((n : ℤ) + 1)) n)

theorem mem_cexpTay {y : CI} {z : ℂ} (hy : y.mem z) (hz : ‖z‖ ≤ 1) {n : ℕ} (hn : 0 < n) :
    (cexpTay y n).mem (Complex.exp z) := by
  obtain ⟨hs, ht⟩ := taySteps_sound hy n
  have hb := Complex.exp_bound hz hn
  set T := (taySteps y n).term
  have hmag := norm_le_magSum ht
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have herr : ‖z‖ ^ n * ((n.succ : ℝ) * (n.factorial * n : ℝ)⁻¹) ≤
      val (cdiv (T.magSum * ((n : ℤ) + 1)) n) := by
    refine le_trans ?_ (I.le_val_cdiv _ (by exact_mod_cast hn))
    have e1 : ‖z‖ ^ n * ((n.succ : ℝ) * (n.factorial * n : ℝ)⁻¹) =
        ‖z ^ n / (n.factorial : ℂ)‖ * ((n : ℝ) + 1) / n := by
      rw [norm_div, norm_pow, Complex.norm_natCast]; push_cast; field_simp
    rw [e1]
    have e2 : val (T.magSum * ((n : ℤ) + 1)) / (n : ℤ) = val T.magSum * ((n : ℝ) + 1) / n := by
      unfold val; push_cast; ring
    rw [e2]
    gcongr
  have hnn : 0 ≤ cdiv (T.magSum * ((n : ℤ) + 1)) n := by
    have : (0:ℝ) ≤ val (cdiv (T.magSum * ((n : ℤ) + 1)) n) := le_trans (by positivity) herr
    unfold val at this
    have h := (div_nonneg_iff.mp this)
    rcases h with h | h
    · exact_mod_cast h.1
    · exact absurd h.2 (not_le.mpr S_real_pos)
  exact mem_widen hs hnn (hb.trans herr)

/-- repeated squaring -/
def sqN (a : CI) : ℕ → CI
  | 0 => a
  | n + 1 => sqN (a * a) n

theorem mem_sqN {a : CI} {z : ℂ} (ha : a.mem (Complex.exp z)) (n : ℕ) :
    (sqN a n).mem (Complex.exp (z * 2 ^ n)) := by
  induction n generalizing a z with
  | zero => simpa [sqN] using ha
  | succ n ih =>
    have h2 : (a * a).mem (Complex.exp (z * 2)) := by
      rw [show z * 2 = z + z by ring, Complex.exp_add]; exact mem_mul ha ha
    have := ih h2
    simp only [sqN]
    rw [show z * 2 ^ (n + 1) = z * 2 * 2 ^ n by ring]; exact this

/-- `exp z` for `‖z‖ ≤ 8` (checked by `magSum ≤ 8`) -/
def cexpPt (a : CI) : CI := sqN (cexpTay (a.divInt 8) 22) 3

theorem mem_cexpPt {a : CI} {z : ℂ} (ha : a.mem z) (hm : a.magSum ≤ 8 * S) :
    (cexpPt a).mem (Complex.exp z) := by
  have hz : ‖z‖ ≤ 8 := by
    have h := norm_le_magSum ha
    have : val a.magSum ≤ val (8 * S) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hm) S_real_pos.le
    rw [I.val_mul_S] at this; push_cast at this; linarith
  have hy : ‖z / ((8 : ℤ) : ℂ)‖ ≤ 1 := by
    rw [norm_div]; push_cast; rw [Complex.norm_ofNat, div_le_one (by norm_num)]; exact hz
  have h1 := mem_cexpTay (mem_divInt ha (by norm_num : (0:ℤ) < 8)) hy (n := 22) (by norm_num)
  have := mem_sqN h1 3
  unfold cexpPt
  convert this using 2; push_cast; ring

end CI
end InverseProblemsLean.Cert
