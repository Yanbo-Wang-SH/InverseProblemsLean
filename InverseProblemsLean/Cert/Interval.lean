import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential

/-!
# Verified fixed-point interval arithmetic (for kernel-checked certificates)

A number is an integer `m` standing for `m / 2^P`.  An interval `⟨lo, hi⟩` contains `x` when
`lo/2^P ≤ x ≤ hi/2^P`.  All operations are computable (`decide +kernel` evaluates them) and round
outward; each has a soundness theorem `mem_*`.
-/

namespace InverseProblemsLean.Cert

/-- the working precision -/
def P : ℕ := 128

/-- `2^P` -/
def S : ℤ := 2 ^ P

lemma S_pos : (0:ℤ) < S := by unfold S; positivity

/-- the value of a fixed-point number -/
noncomputable def val (m : ℤ) : ℝ := (m : ℝ) / (S : ℝ)

lemma S_real_pos : (0:ℝ) < (S : ℝ) := by exact_mod_cast S_pos

/-- floor division by a positive integer -/
lemma ediv_le (m : ℤ) {d : ℤ} (hd : 0 < d) : ((m / d : ℤ) : ℝ) ≤ (m : ℝ) / d := by
  rw [le_div_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast Int.ediv_mul_le m hd.ne'

/-- ceiling division -/
lemma le_cdiv (m : ℤ) {d : ℤ} (hd : 0 < d) : (m : ℝ) / d ≤ ((-((-m) / d) : ℤ) : ℝ) := by
  have := ediv_le (-m) hd
  push_cast at this ⊢
  rw [neg_div] at this
  linarith

/-- floor / ceiling of `m / d` -/
def fdiv (m d : ℤ) : ℤ := m / d
def cdiv (m d : ℤ) : ℤ := -((-m) / d)

/-- intervals -/
structure I where
  lo : ℤ
  hi : ℤ
deriving DecidableEq

namespace I

/-- membership -/
def mem (a : I) (x : ℝ) : Prop := val a.lo ≤ x ∧ x ≤ val a.hi

/-- an exact integer point `n` (value `n`) -/
def ofInt (n : ℤ) : I := ⟨n * S, n * S⟩

/-- `n / d`, `d > 0` -/
def ofFrac (n d : ℤ) : I := ⟨fdiv (n * S) d, cdiv (n * S) d⟩

def add (a b : I) : I := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : I) : I := ⟨-a.hi, -a.lo⟩
def sub (a b : I) : I := ⟨a.lo - b.hi, a.hi - b.lo⟩

/-- product: endpoint products at scale `2^{2P}`, rounded outward -/
def mul (a b : I) : I :=
  let p1 := a.lo * b.lo; let p2 := a.lo * b.hi; let p3 := a.hi * b.lo; let p4 := a.hi * b.hi
  ⟨fdiv (min (min p1 p2) (min p3 p4)) S, cdiv (max (max p1 p2) (max p3 p4)) S⟩

/-- division by a positive integer -/
def divInt (a : I) (d : ℤ) : I := ⟨fdiv a.lo d, cdiv a.hi d⟩

/-- `1/a` for `a > 0` (requires `a.lo > 0`) -/
def inv (a : I) : I := ⟨fdiv (S * S) a.hi, cdiv (S * S) a.lo⟩

/-- the convex hull -/
def join (a b : I) : I := ⟨min a.lo b.lo, max a.hi b.hi⟩

/-- widen by `e ≥ 0` (in units of `2^{-P}`) -/
def widen (a : I) (e : ℤ) : I := ⟨a.lo - e, a.hi + e⟩

/-- the largest absolute value -/
def mag (a : I) : ℤ := max (-a.lo) a.hi

instance : Add I := ⟨add⟩
instance : Mul I := ⟨mul⟩
instance : Sub I := ⟨sub⟩
instance : Neg I := ⟨neg⟩

/-! ### soundness -/

lemma val_add (m n : ℤ) : val (m + n) = val m + val n := by unfold val; push_cast; ring
lemma val_neg (m : ℤ) : val (-m) = -val m := by unfold val; push_cast; ring
lemma val_sub (m n : ℤ) : val (m - n) = val m - val n := by unfold val; push_cast; ring

lemma val_fdiv_le (m : ℤ) {d : ℤ} (hd : 0 < d) : val (fdiv m d) ≤ val m / d := by
  unfold val fdiv
  rw [div_div, mul_comm, ← div_div]
  exact div_le_div_of_nonneg_right (ediv_le m hd) S_real_pos.le

lemma le_val_cdiv (m : ℤ) {d : ℤ} (hd : 0 < d) : val m / d ≤ val (cdiv m d) := by
  unfold val cdiv
  rw [div_div, mul_comm, ← div_div]
  exact div_le_div_of_nonneg_right (le_cdiv m hd) S_real_pos.le

theorem mem_ofInt (n : ℤ) : (ofInt n).mem n := by
  unfold ofInt mem val
  have := S_real_pos
  constructor <;> (push_cast; field_simp; rfl)

theorem mem_ofFrac (n : ℤ) {d : ℤ} (hd : 0 < d) : (ofFrac n d).mem ((n : ℝ) / d) := by
  unfold ofFrac mem
  have h1 := val_fdiv_le (n * S) hd
  have h2 := le_val_cdiv (n * S) hd
  have e : val (n * S) / d = (n : ℝ) / d := by
    unfold val; push_cast; field_simp [S_real_pos.ne']
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

theorem mem_add {a b : I} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) : (a + b).mem (x + y) := by
  show (add a b).mem _
  unfold add mem; simp only [val_add]
  exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

theorem mem_neg {a : I} {x : ℝ} (ha : a.mem x) : (-a).mem (-x) := by
  show (neg a).mem _
  unfold neg mem; simp only [val_neg]
  exact ⟨by linarith [ha.2], by linarith [ha.1]⟩

theorem mem_sub {a b : I} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) : (a - b).mem (x - y) := by
  show (sub a b).mem _
  unfold sub mem; simp only [val_sub]
  exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

/-- the product of two intervals of reals -/
lemma prod_bounds {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hl : ∀ t, min (a * t) (b * t) ≤ x * t ∧ x * t ≤ max (a * t) (b * t) := fun t => by
    rcases le_total 0 t with ht | ht
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 ht),
        (mul_le_mul_of_nonneg_right hx.2 ht).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 ht),
        (mul_le_mul_of_nonpos_right hx.1 ht).trans (le_max_left _ _)⟩
  have hr : ∀ s, min (s * c) (s * d) ≤ s * y ∧ s * y ≤ max (s * c) (s * d) := fun s => by
    rcases le_total 0 s with hs | hs
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 hs),
        (mul_le_mul_of_nonneg_left hy.2 hs).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 hs),
        (mul_le_mul_of_nonpos_left hy.1 hs).trans (le_max_left _ _)⟩
  obtain ⟨h1, h2⟩ := hl y
  obtain ⟨h3, h4⟩ := hr a
  obtain ⟨h5, h6⟩ := hr b
  constructor
  · refine le_trans ?_ h1
    rcases min_choice (a * y) (b * y) with h | h <;> rw [h]
    · exact (min_le_left _ _).trans h3
    · exact (min_le_right _ _).trans h5
  · refine h2.trans ?_
    rcases max_choice (a * y) (b * y) with h | h <;> rw [h]
    · exact h4.trans (le_max_left _ _)
    · exact h6.trans (le_max_right _ _)

lemma val_mul_pair (m n : ℤ) : val m * val n = val (m * n) / S := by
  unfold val; push_cast; field_simp

lemma mono_valS : Monotone (fun m : ℤ => val m / (S : ℝ)) := fun m n h =>
  div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast h) S_real_pos.le)
    S_real_pos.le

theorem mem_mul {a b : I} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) : (a * b).mem (x * y) := by
  show (mul a b).mem _
  obtain ⟨hlo, hhi⟩ := prod_bounds ha hb
  simp only [val_mul_pair] at hlo hhi
  unfold mul mem
  constructor
  · refine (val_fdiv_le _ S_pos).trans ?_
    refine le_trans ?_ hlo
    simp only [le_min_iff]
    refine ⟨⟨mono_valS ?_, mono_valS ?_⟩, ⟨mono_valS ?_, mono_valS ?_⟩⟩ <;> simp
  · refine le_trans ?_ (le_val_cdiv _ S_pos)
    refine le_trans hhi ?_
    simp only [max_le_iff]
    refine ⟨⟨mono_valS ?_, mono_valS ?_⟩, ⟨mono_valS ?_, mono_valS ?_⟩⟩ <;> simp

theorem mem_divInt {a : I} {x : ℝ} (ha : a.mem x) {d : ℤ} (hd : 0 < d) :
    (a.divInt d).mem (x / d) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  unfold divInt mem
  exact ⟨(val_fdiv_le _ hd).trans (div_le_div_of_nonneg_right ha.1 hd'.le),
    (div_le_div_of_nonneg_right ha.2 hd'.le).trans (le_val_cdiv _ hd)⟩

theorem mem_inv {a : I} {x : ℝ} (ha : a.mem x) (hpos : 0 < a.lo) : a.inv.mem x⁻¹ := by
  have hS := S_real_pos
  have hlo : (0:ℝ) < val a.lo := by unfold val; exact div_pos (by exact_mod_cast hpos) hS
  have hx : 0 < x := hlo.trans_le ha.1
  have hhi : 0 < a.hi := by
    by_contra h; push_neg at h
    have : val a.hi ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hS.le
    linarith [ha.1, ha.2]
  have e : ∀ m : ℤ, 0 < m → val (S * S) / m = (val m)⁻¹ := fun m hm => by
    unfold val; push_cast; field_simp
  unfold inv mem
  constructor
  · refine (val_fdiv_le _ hhi).trans ?_
    rw [e _ hhi]; exact inv_anti₀ hx ha.2
  · refine le_trans ?_ (le_val_cdiv _ hpos)
    rw [e _ hpos]; exact inv_anti₀ hlo ha.1

theorem mem_join_left {a b : I} {x : ℝ} (ha : a.mem x) : (a.join b).mem x := by
  unfold join mem
  have m1 : Monotone val := fun m n h => div_le_div_of_nonneg_right (by exact_mod_cast h)
    S_real_pos.le
  rw [m1.map_min, m1.map_max]
  exact ⟨(min_le_left _ _).trans ha.1, ha.2.trans (le_max_left _ _)⟩

theorem mem_join_right {a b : I} {x : ℝ} (hb : b.mem x) : (a.join b).mem x := by
  unfold join mem
  have m1 : Monotone val := fun m n h => div_le_div_of_nonneg_right (by exact_mod_cast h)
    S_real_pos.le
  rw [m1.map_min, m1.map_max]
  exact ⟨(min_le_right _ _).trans hb.1, hb.2.trans (le_max_right _ _)⟩

theorem mem_widen {a : I} {x : ℝ} (ha : a.mem x) {e : ℤ} (he : 0 ≤ e) : (a.widen e).mem x := by
  have : 0 ≤ val e := div_nonneg (by exact_mod_cast he) S_real_pos.le
  unfold widen mem; rw [val_sub, val_add]
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

theorem abs_le_mag {a : I} {x : ℝ} (ha : a.mem x) : |x| ≤ val a.mag := by
  have m1 : Monotone val := fun m n h => div_le_div_of_nonneg_right (by exact_mod_cast h)
    S_real_pos.le
  unfold mag; rw [m1.map_max, val_neg]
  rw [abs_le]; constructor
  · have := le_max_left (-val a.lo) (val a.hi); linarith [ha.1]
  · exact ha.2.trans (le_max_right _ _)

lemma pos_of_mem {a : I} {x : ℝ} (ha : a.mem x) (h : 0 < a.lo) : 0 < x :=
  lt_of_lt_of_le (div_pos (by exact_mod_cast h) S_real_pos) ha.1

lemma neg_of_mem {a : I} {x : ℝ} (ha : a.mem x) (h : a.hi < 0) : x < 0 :=
  lt_of_le_of_lt ha.2 (div_neg_of_neg_of_pos (by exact_mod_cast h) S_real_pos)

end I

end InverseProblemsLean.Cert
