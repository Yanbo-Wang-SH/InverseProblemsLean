import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # A Gagliardo–Nirenberg inequality on `[0,1]` (generic, `H⁴` level)

For `h ∈ C³[0,1]` with `h'''` differentiable on `(0,1)`, `h'''' ∈ L²`, and
`h(0) = h'(0) = h(1) = h'(1) = 0`:
`(∫h'²)⁴ ≤ C (∫h²)³ (∫h² + ∫h'² + ∫h''² + ∫h'''² + ∫h''''²)`,
i.e. `‖h'‖ ≤ C ‖h‖^{3/4} ‖h‖_{H⁴}^{1/4}`.

Proof: extend `h` across each endpoint by `ψ(x)(3h(-x) - ½h(-2x))` (`ψ` a degree-7 smoothstep),
which is `C³` across the junction and vanishes to third order at `-1/2`; integrate by parts on the
three pieces (the boundary terms cancel), Cauchy–Schwarz, and log-convexity
`B_j² ≤ B_{j-1}B_{j+1}` of the squared norms. -/

open MeasureTheory Set intervalIntegral

namespace InverseProblemsLean.Interp

/-! ### the smoothstep `S` and its derivatives -/

def S0 (t : ℝ) : ℝ := 35 * t ^ 4 - 84 * t ^ 5 + 70 * t ^ 6 - 20 * t ^ 7
def S1 (t : ℝ) : ℝ := 140 * t ^ 3 - 420 * t ^ 4 + 420 * t ^ 5 - 140 * t ^ 6
def S2 (t : ℝ) : ℝ := 420 * t ^ 2 - 1680 * t ^ 3 + 2100 * t ^ 4 - 840 * t ^ 5
def S3 (t : ℝ) : ℝ := 840 * t - 5040 * t ^ 2 + 8400 * t ^ 3 - 4200 * t ^ 4
def S4 (t : ℝ) : ℝ := 840 - 10080 * t + 25200 * t ^ 2 - 16800 * t ^ 3

lemma hasDerivAt_S0 (t : ℝ) : HasDerivAt S0 (S1 t) t := by
  have := ((((hasDerivAt_pow 4 t).const_mul 35).sub ((hasDerivAt_pow 5 t).const_mul 84)).add
    ((hasDerivAt_pow 6 t).const_mul 70)).sub ((hasDerivAt_pow 7 t).const_mul 20)
  unfold S0; refine this.congr_deriv ?_; unfold S1; push_cast; ring
lemma hasDerivAt_S1 (t : ℝ) : HasDerivAt S1 (S2 t) t := by
  have := ((((hasDerivAt_pow 3 t).const_mul 140).sub ((hasDerivAt_pow 4 t).const_mul 420)).add
    ((hasDerivAt_pow 5 t).const_mul 420)).sub ((hasDerivAt_pow 6 t).const_mul 140)
  unfold S1; refine this.congr_deriv ?_; unfold S2; push_cast; ring
lemma hasDerivAt_S2 (t : ℝ) : HasDerivAt S2 (S3 t) t := by
  have := ((((hasDerivAt_pow 2 t).const_mul 420).sub ((hasDerivAt_pow 3 t).const_mul 1680)).add
    ((hasDerivAt_pow 4 t).const_mul 2100)).sub ((hasDerivAt_pow 5 t).const_mul 840)
  unfold S2; refine this.congr_deriv ?_; unfold S3; push_cast; ring
lemma hasDerivAt_S3 (t : ℝ) : HasDerivAt S3 (S4 t) t := by
  have := ((((hasDerivAt_id t).const_mul 840).sub ((hasDerivAt_pow 2 t).const_mul 5040)).add
    ((hasDerivAt_pow 3 t).const_mul 8400)).sub ((hasDerivAt_pow 4 t).const_mul 4200)
  unfold S3; refine this.congr_deriv ?_; unfold S4; push_cast; ring

/-- `ψ_i(x) = 2^i S_i(2x+1)` -/
def ψ0 (x : ℝ) : ℝ := S0 (2 * x + 1)
def ψ1 (x : ℝ) : ℝ := 2 * S1 (2 * x + 1)
def ψ2 (x : ℝ) : ℝ := 4 * S2 (2 * x + 1)
def ψ3 (x : ℝ) : ℝ := 8 * S3 (2 * x + 1)
def ψ4 (x : ℝ) : ℝ := 16 * S4 (2 * x + 1)

lemma hasDerivAt_lin (x : ℝ) : HasDerivAt (fun x : ℝ => 2 * x + 1) 2 x := by
  simpa using ((hasDerivAt_id x).const_mul 2).add_const 1

lemma hasDerivAt_ψ0 (x : ℝ) : HasDerivAt ψ0 (ψ1 x) x := by
  have := (hasDerivAt_S0 (2 * x + 1)).comp x (hasDerivAt_lin x)
  unfold ψ0; refine this.congr_deriv ?_; unfold ψ1; ring
lemma hasDerivAt_ψ1 (x : ℝ) : HasDerivAt ψ1 (ψ2 x) x := by
  have := ((hasDerivAt_S1 (2 * x + 1)).comp x (hasDerivAt_lin x)).const_mul 2
  unfold ψ1; refine this.congr_deriv ?_; unfold ψ2; ring
lemma hasDerivAt_ψ2 (x : ℝ) : HasDerivAt ψ2 (ψ3 x) x := by
  have := ((hasDerivAt_S2 (2 * x + 1)).comp x (hasDerivAt_lin x)).const_mul 4
  unfold ψ2; refine this.congr_deriv ?_; unfold ψ3; ring
lemma hasDerivAt_ψ3 (x : ℝ) : HasDerivAt ψ3 (ψ4 x) x := by
  have := ((hasDerivAt_S3 (2 * x + 1)).comp x (hasDerivAt_lin x)).const_mul 8
  unfold ψ3; refine this.congr_deriv ?_; unfold ψ4; ring

lemma ψ_zero : ψ0 0 = 1 ∧ ψ1 0 = 0 ∧ ψ2 0 = 0 ∧ ψ3 0 = 0 := by
  unfold ψ0 ψ1 ψ2 ψ3 S0 S1 S2 S3; norm_num
lemma ψ_neg_half : ψ0 (-1/2) = 0 ∧ ψ1 (-1/2) = 0 ∧ ψ2 (-1/2) = 0 ∧ ψ3 (-1/2) = 0 := by
  unfold ψ0 ψ1 ψ2 ψ3 S0 S1 S2 S3; norm_num

lemma continuous_ψ : Continuous ψ0 ∧ Continuous ψ1 ∧ Continuous ψ2 ∧ Continuous ψ3 ∧
    Continuous ψ4 := by
  unfold ψ0 ψ1 ψ2 ψ3 ψ4 S0 S1 S2 S3 S4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> fun_prop

lemma abs_pow_le_one {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) : |t ^ n| ≤ 1 := by
  rw [abs_pow, abs_of_nonneg ht.1]; exact pow_le_one₀ ht.1 ht.2

/-- crude sup bounds on `[-1/2, 0]` -/
lemma ψ_bound {x : ℝ} (hx : x ∈ Icc (-1/2 : ℝ) 0) :
    |ψ0 x| ≤ 209 ∧ |ψ1 x| ≤ 2240 ∧ |ψ2 x| ≤ 20160 ∧ |ψ3 x| ≤ 147840 ∧ |ψ4 x| ≤ 846720 := by
  have ht : 2 * x + 1 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set t := 2 * x + 1
  have p1 := abs_pow_le_one ht 1
  have p2 := abs_pow_le_one ht 2
  have p3 := abs_pow_le_one ht 3
  have p4 := abs_pow_le_one ht 4
  have p5 := abs_pow_le_one ht 5
  have p6 := abs_pow_le_one ht 6
  have p7 := abs_pow_le_one ht 7
  rw [pow_one] at p1
  unfold ψ0 ψ1 ψ2 ψ3 ψ4 S0 S1 S2 S3 S4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc |35 * t ^ 4 - 84 * t ^ 5 + 70 * t ^ 6 - 20 * t ^ 7|
        ≤ 35 * |t ^ 4| + 84 * |t ^ 5| + 70 * |t ^ 6| + 20 * |t ^ 7| := by
          have := abs_sub (35 * t ^ 4 - 84 * t ^ 5 + 70 * t ^ 6) (20 * t ^ 7)
          have := abs_add_le (35 * t ^ 4 - 84 * t ^ 5) (70 * t ^ 6)
          have := abs_sub (35 * t ^ 4) (84 * t ^ 5)
          simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 35), abs_of_pos (by norm_num : (0:ℝ) < 84),
            abs_of_pos (by norm_num : (0:ℝ) < 70), abs_of_pos (by norm_num : (0:ℝ) < 20)] at *
          linarith
      _ ≤ 209 := by linarith
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have : |140 * t ^ 3 - 420 * t ^ 4 + 420 * t ^ 5 - 140 * t ^ 6| ≤ 1120 := by
      have := abs_sub (140 * t ^ 3 - 420 * t ^ 4 + 420 * t ^ 5) (140 * t ^ 6)
      have := abs_add_le (140 * t ^ 3 - 420 * t ^ 4) (420 * t ^ 5)
      have := abs_sub (140 * t ^ 3) (420 * t ^ 4)
      simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 140), abs_of_pos (by norm_num : (0:ℝ) < 420)] at *
      linarith
    linarith
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have : |420 * t ^ 2 - 1680 * t ^ 3 + 2100 * t ^ 4 - 840 * t ^ 5| ≤ 5040 := by
      have := abs_sub (420 * t ^ 2 - 1680 * t ^ 3 + 2100 * t ^ 4) (840 * t ^ 5)
      have := abs_add_le (420 * t ^ 2 - 1680 * t ^ 3) (2100 * t ^ 4)
      have := abs_sub (420 * t ^ 2) (1680 * t ^ 3)
      simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 420), abs_of_pos (by norm_num : (0:ℝ) < 1680),
        abs_of_pos (by norm_num : (0:ℝ) < 2100), abs_of_pos (by norm_num : (0:ℝ) < 840)] at *
      linarith
    linarith
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)]
    have : |840 * t - 5040 * t ^ 2 + 8400 * t ^ 3 - 4200 * t ^ 4| ≤ 18480 := by
      have := abs_sub (840 * t - 5040 * t ^ 2 + 8400 * t ^ 3) (4200 * t ^ 4)
      have := abs_add_le (840 * t - 5040 * t ^ 2) (8400 * t ^ 3)
      have := abs_sub (840 * t) (5040 * t ^ 2)
      simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 840), abs_of_pos (by norm_num : (0:ℝ) < 5040),
        abs_of_pos (by norm_num : (0:ℝ) < 8400), abs_of_pos (by norm_num : (0:ℝ) < 4200)] at *
      linarith
    linarith
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
    have : |840 - 10080 * t + 25200 * t ^ 2 - 16800 * t ^ 3| ≤ 52920 := by
      have := abs_sub (840 - 10080 * t + 25200 * t ^ 2) (16800 * t ^ 3)
      have := abs_add_le (840 - 10080 * t) (25200 * t ^ 2)
      have := abs_sub (840 : ℝ) (10080 * t)
      simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 840), abs_of_pos (by norm_num : (0:ℝ) < 10080),
        abs_of_pos (by norm_num : (0:ℝ) < 25200), abs_of_pos (by norm_num : (0:ℝ) < 16800)] at *
      linarith
    linarith

/-! ### the data `h` and the left extension -/

/-- `h` with derivatives `h₁,…,h₄` on `(0,1)`. -/
structure Data where
  h0 : ℝ → ℝ
  h1 : ℝ → ℝ
  h2 : ℝ → ℝ
  h3 : ℝ → ℝ
  h4 : ℝ → ℝ
  d0 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt h0 (h1 x) x
  d1 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt h1 (h2 x) x
  d2 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt h2 (h3 x) x
  d3 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt h3 (h4 x) x
  c0 : ContinuousOn h0 (Icc 0 1)
  c1 : ContinuousOn h1 (Icc 0 1)
  c2 : ContinuousOn h2 (Icc 0 1)
  c3 : ContinuousOn h3 (Icc 0 1)
  z0 : h0 0 = 0
  z1 : h1 0 = 0
  i4 : IntervalIntegrable h4 volume 0 1
  i4s : IntervalIntegrable (fun x => h4 x ^ 2) volume 0 1

namespace Data

variable (D : Data)

/-- `u_j = (3h(-x) - ½h(-2x))^{(j)}` -/
noncomputable def u0 (x : ℝ) : ℝ := 3 * D.h0 (-x) - 1 / 2 * D.h0 (-2 * x)
noncomputable def u1 (x : ℝ) : ℝ := -3 * D.h1 (-x) + D.h1 (-2 * x)
noncomputable def u2 (x : ℝ) : ℝ := 3 * D.h2 (-x) - 2 * D.h2 (-2 * x)
noncomputable def u3 (x : ℝ) : ℝ := -3 * D.h3 (-x) + 4 * D.h3 (-2 * x)
noncomputable def u4 (x : ℝ) : ℝ := 3 * D.h4 (-x) - 8 * D.h4 (-2 * x)

/-- the extension `L = ψ u` and its Leibniz derivatives -/
noncomputable def L0 (x : ℝ) : ℝ := ψ0 x * D.u0 x
noncomputable def L1 (x : ℝ) : ℝ := ψ1 x * D.u0 x + ψ0 x * D.u1 x
noncomputable def L2 (x : ℝ) : ℝ := ψ2 x * D.u0 x + 2 * (ψ1 x * D.u1 x) + ψ0 x * D.u2 x
noncomputable def L3 (x : ℝ) : ℝ := ψ3 x * D.u0 x + 3 * (ψ2 x * D.u1 x) + 3 * (ψ1 x * D.u2 x) + ψ0 x * D.u3 x
noncomputable def L4 (x : ℝ) : ℝ := ψ4 x * D.u0 x + 4 * (ψ3 x * D.u1 x) + 6 * (ψ2 x * D.u2 x) +
  4 * (ψ1 x * D.u3 x) + ψ0 x * D.u4 x

lemma comp_aux {f f' : ℝ → ℝ} (hf : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt f (f' y) y) {x : ℝ}
    (hx : x ∈ Ioo (-1/2 : ℝ) 0) :
    HasDerivAt (fun x => f (-x)) (-f' (-x)) x ∧ HasDerivAt (fun x => f (-2 * x)) (-2 * f' (-2 * x)) x := by
  have h1 : -x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h2 : -2 * x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  constructor
  · have := (hf (-x) h1).comp x (hasDerivAt_neg x)
    exact this.congr_deriv (by ring)
  · have hl : HasDerivAt (fun x : ℝ => -2 * x) (-2) x := by
      simpa using (hasDerivAt_id x).const_mul (-2)
    have := (hf (-2 * x) h2).comp x hl
    exact this.congr_deriv (by ring)

lemma hasDerivAt_u {x : ℝ} (hx : x ∈ Ioo (-1/2 : ℝ) 0) :
    HasDerivAt D.u0 (D.u1 x) x ∧ HasDerivAt D.u1 (D.u2 x) x ∧ HasDerivAt D.u2 (D.u3 x) x ∧
      HasDerivAt D.u3 (D.u4 x) x := by
  obtain ⟨a0, b0⟩ := comp_aux D.d0 hx
  obtain ⟨a1, b1⟩ := comp_aux D.d1 hx
  obtain ⟨a2, b2⟩ := comp_aux D.d2 hx
  obtain ⟨a3, b3⟩ := comp_aux D.d3 hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((a0.const_mul 3).sub (b0.const_mul (1/2))).congr_deriv (by unfold u1; ring)
  · exact ((a1.const_mul (-3)).add b1).congr_deriv (by unfold u2; ring)
  · exact ((a2.const_mul 3).sub (b2.const_mul 2)).congr_deriv (by unfold u3; ring)
  · exact ((a3.const_mul (-3)).add (b3.const_mul 4)).congr_deriv (by unfold u4; ring)

lemma hasDerivAt_L {x : ℝ} (hx : x ∈ Ioo (-1/2 : ℝ) 0) :
    HasDerivAt D.L0 (D.L1 x) x ∧ HasDerivAt D.L1 (D.L2 x) x ∧ HasDerivAt D.L2 (D.L3 x) x ∧
      HasDerivAt D.L3 (D.L4 x) x := by
  obtain ⟨e0, e1, e2, e3⟩ := D.hasDerivAt_u hx
  have p0 := hasDerivAt_ψ0 x
  have p1 := hasDerivAt_ψ1 x
  have p2 := hasDerivAt_ψ2 x
  have p3 := hasDerivAt_ψ3 x
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (p0.mul e0).congr_deriv (by unfold L1; ring)
  · exact ((p1.mul e0).add (p0.mul e1)).congr_deriv (by unfold L2; ring)
  · exact (((p2.mul e0).add ((p1.mul e1).const_mul 2)).add (p0.mul e2)).congr_deriv
      (by unfold L3; ring)
  · exact ((((p3.mul e0).add ((p2.mul e1).const_mul 3)).add ((p1.mul e2).const_mul 3)).add
      (p0.mul e3)).congr_deriv (by unfold L4; ring)

lemma mapsTo_neg : MapsTo (fun x : ℝ => -x) (Icc (-1/2 : ℝ) 0) (Icc 0 1) :=
  fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
lemma mapsTo_neg2 : MapsTo (fun x : ℝ => -2 * x) (Icc (-1/2 : ℝ) 0) (Icc 0 1) :=
  fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩

lemma cont_comp {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ContinuousOn (fun x => f (-x)) (Icc (-1/2 : ℝ) 0) ∧
      ContinuousOn (fun x => f (-2 * x)) (Icc (-1/2 : ℝ) 0) :=
  ⟨hf.comp (by fun_prop) mapsTo_neg, hf.comp (by fun_prop) mapsTo_neg2⟩

lemma continuousOn_u : ContinuousOn D.u0 (Icc (-1/2 : ℝ) 0) ∧ ContinuousOn D.u1 (Icc (-1/2 : ℝ) 0) ∧
    ContinuousOn D.u2 (Icc (-1/2 : ℝ) 0) ∧ ContinuousOn D.u3 (Icc (-1/2 : ℝ) 0) := by
  obtain ⟨a0, b0⟩ := cont_comp D.c0
  obtain ⟨a1, b1⟩ := cont_comp D.c1
  obtain ⟨a2, b2⟩ := cont_comp D.c2
  obtain ⟨a3, b3⟩ := cont_comp D.c3
  exact ⟨(continuousOn_const.mul a0).sub (continuousOn_const.mul b0),
    (continuousOn_const.mul a1).add b1, (continuousOn_const.mul a2).sub (continuousOn_const.mul b2),
    (continuousOn_const.mul a3).add (continuousOn_const.mul b3)⟩

lemma continuousOn_L : ContinuousOn D.L0 (Icc (-1/2 : ℝ) 0) ∧ ContinuousOn D.L1 (Icc (-1/2 : ℝ) 0) ∧
    ContinuousOn D.L2 (Icc (-1/2 : ℝ) 0) ∧ ContinuousOn D.L3 (Icc (-1/2 : ℝ) 0) := by
  obtain ⟨q0, q1, q2, q3, -⟩ := continuous_ψ
  obtain ⟨v0, v1, v2, v3⟩ := D.continuousOn_u
  refine ⟨q0.continuousOn.mul v0, (q1.continuousOn.mul v0).add (q0.continuousOn.mul v1), ?_, ?_⟩
  · exact ((q2.continuousOn.mul v0).add (continuousOn_const.mul (q1.continuousOn.mul v1))).add
      (q0.continuousOn.mul v2)
  · exact (((q3.continuousOn.mul v0).add (continuousOn_const.mul (q2.continuousOn.mul v1))).add
      (continuousOn_const.mul (q1.continuousOn.mul v2))).add (q0.continuousOn.mul v3)

lemma L_zero : D.L0 0 = D.h0 0 ∧ D.L1 0 = D.h1 0 ∧ D.L2 0 = D.h2 0 ∧ D.L3 0 = D.h3 0 := by
  obtain ⟨a, b, c, d⟩ := ψ_zero
  have z0 := D.z0
  have z1 := D.z1
  unfold L0 L1 L2 L3 u0 u1 u2 u3
  simp only [neg_zero, mul_zero, a, b, c, d, z0, z1]
  refine ⟨by ring, by ring, by ring, by ring⟩

lemma L_neg_half : D.L0 (-1/2) = 0 ∧ D.L1 (-1/2) = 0 ∧ D.L2 (-1/2) = 0 ∧ D.L3 (-1/2) = 0 := by
  obtain ⟨a, b, c, d⟩ := ψ_neg_half
  unfold L0 L1 L2 L3
  simp only [a, b, c, d]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ### integrability on `[-1/2, 0]` -/

lemma ii_comp {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun x => f (-x)) volume (-1/2) 0 ∧
      IntervalIntegrable (fun x => f (-2 * x)) volume (-1/2) 0 := by
  constructor
  · have h := hf.comp_mul_left (c := -1)
    have h' : IntervalIntegrable (fun x => f (-1 * x)) volume (-1/2) 0 := by
      refine h.mono_set ?_
      rw [uIcc_of_le (by norm_num : (-1/2:ℝ) ≤ 0), uIcc_of_ge (by norm_num : (1:ℝ) / -1 ≤ 0 / -1)]
      intro x hx; exact ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx.2]⟩
    simpa using h'
  · have h := hf.comp_mul_left (c := -2)
    have e : (0:ℝ) / -2 = 0 := by norm_num
    have e2 : (1:ℝ) / -2 = -1/2 := by norm_num
    rw [e, e2] at h
    exact h.symm

lemma ii_L4 : IntervalIntegrable D.L4 volume (-1/2) 0 := by
  obtain ⟨q0, q1, q2, q3, q4⟩ := continuous_ψ
  obtain ⟨v0, v1, v2, v3⟩ := D.continuousOn_u
  have hU : uIcc (-1/2 : ℝ) 0 = Icc (-1/2) 0 := uIcc_of_le (by norm_num)
  have iu : IntervalIntegrable D.u4 volume (-1/2) 0 := by
    obtain ⟨a, b⟩ := ii_comp D.i4
    exact (a.const_mul 3).sub (b.const_mul 8)
  have c : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc (-1/2 : ℝ) 0) → IntervalIntegrable f volume (-1/2) 0 :=
    fun hf => (hU ▸ hf).intervalIntegrable
  unfold L4
  refine ((((c (q4.continuousOn.mul v0)).add (c (continuousOn_const.mul (q3.continuousOn.mul v1)))).add
    (c (continuousOn_const.mul (q2.continuousOn.mul v2)))).add
    (c (continuousOn_const.mul (q1.continuousOn.mul v3)))).add ?_
  exact iu.continuousOn_mul (hU ▸ q0.continuousOn)

end Data

/-! ### changes of variables -/

lemma int_neg_le {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (h0 : ∀ x, 0 ≤ f x) :
    ∫ x in (-1/2 : ℝ)..0, f (-x) ≤ ∫ x in (0:ℝ)..1, f x := by
  rw [intervalIntegral.integral_comp_neg]
  have e : (-(-1/2 : ℝ)) = 1/2 := by norm_num
  rw [neg_zero, e]
  exact intervalIntegral.integral_mono_interval le_rfl (by norm_num) (by norm_num)
    (Filter.Eventually.of_forall h0) hf

lemma int_neg2_eq (f : ℝ → ℝ) :
    ∫ x in (-1/2 : ℝ)..0, f (-2 * x) = 1 / 2 * ∫ x in (0:ℝ)..1, f x := by
  rw [intervalIntegral.integral_comp_mul_left (f := f) (by norm_num : (-2:ℝ) ≠ 0)]
  have e1 : (-2 : ℝ) * (-1/2) = 1 := by norm_num
  rw [e1, mul_zero, intervalIntegral.integral_symm, smul_eq_mul]
  ring

lemma sq_two {a b c d : ℝ} : (c * a + d * b) ^ 2 ≤ 2 * c ^ 2 * a ^ 2 + 2 * d ^ 2 * b ^ 2 := by
  nlinarith [sq_nonneg (c * a - d * b)]

lemma sq_five (a b c d e : ℝ) : (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d), sq_nonneg (c - e),
    sq_nonneg (d - e)]

namespace Data

variable (D : Data)

lemma u_sq (x : ℝ) :
    D.u0 x ^ 2 ≤ 18 * D.h0 (-x) ^ 2 + 128 * D.h0 (-2 * x) ^ 2 ∧
    D.u1 x ^ 2 ≤ 18 * D.h1 (-x) ^ 2 + 128 * D.h1 (-2 * x) ^ 2 ∧
    D.u2 x ^ 2 ≤ 18 * D.h2 (-x) ^ 2 + 128 * D.h2 (-2 * x) ^ 2 ∧
    D.u3 x ^ 2 ≤ 18 * D.h3 (-x) ^ 2 + 128 * D.h3 (-2 * x) ^ 2 ∧
    D.u4 x ^ 2 ≤ 18 * D.h4 (-x) ^ 2 + 128 * D.h4 (-2 * x) ^ 2 := by
  unfold u0 u1 u2 u3 u4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := sq_two (c := 3) (d := -1/2) (a := D.h0 (-x)) (b := D.h0 (-2 * x))
    nlinarith [sq_nonneg (D.h0 (-2 * x))]
  · have := sq_two (c := -3) (d := 1) (a := D.h1 (-x)) (b := D.h1 (-2 * x))
    nlinarith [sq_nonneg (D.h1 (-2 * x))]
  · have := sq_two (c := 3) (d := -2) (a := D.h2 (-x)) (b := D.h2 (-2 * x))
    nlinarith [sq_nonneg (D.h2 (-2 * x))]
  · have := sq_two (c := -3) (d := 4) (a := D.h3 (-x)) (b := D.h3 (-2 * x))
    nlinarith [sq_nonneg (D.h3 (-2 * x))]
  · have := sq_two (c := 3) (d := -8) (a := D.h4 (-x)) (b := D.h4 (-2 * x))
    nlinarith [sq_nonneg (D.h4 (-2 * x))]

lemma L0_sq {x : ℝ} (hx : x ∈ Icc (-1/2 : ℝ) 0) :
    D.L0 x ^ 2 ≤ 209 ^ 2 * (18 * D.h0 (-x) ^ 2 + 128 * D.h0 (-2 * x) ^ 2) := by
  obtain ⟨b0, -⟩ := ψ_bound hx
  have hu := (D.u_sq x).1
  unfold L0
  rw [mul_pow]
  have : ψ0 x ^ 2 ≤ 209 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b0 2
  exact mul_le_mul this hu (sq_nonneg _) (by norm_num)

/-- the pointwise bound for `L₄`, with `K = 846720`. -/
lemma L4_sq {x : ℝ} (hx : x ∈ Icc (-1/2 : ℝ) 0) :
    D.L4 x ^ 2 ≤ 5 * 846720 ^ 2 * (D.u0 x ^ 2 + D.u1 x ^ 2 + D.u2 x ^ 2 + D.u3 x ^ 2 + D.u4 x ^ 2) := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := ψ_bound hx
  set K : ℝ := 846720
  have hL : |D.L4 x| ≤ K * (|D.u0 x| + |D.u1 x| + |D.u2 x| + |D.u3 x| + |D.u4 x|) := by
    unfold L4
    have t0 : |ψ4 x * D.u0 x| ≤ K * |D.u0 x| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right b4 (abs_nonneg _)
    have t1 : |4 * (ψ3 x * D.u1 x)| ≤ K * |D.u1 x| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by simp only [K]; linarith) (abs_nonneg _)
    have t2 : |6 * (ψ2 x * D.u2 x)| ≤ K * |D.u2 x| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by simp only [K]; linarith) (abs_nonneg _)
    have t3 : |4 * (ψ1 x * D.u3 x)| ≤ K * |D.u3 x| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by simp only [K]; linarith) (abs_nonneg _)
    have t4 : |ψ0 x * D.u4 x| ≤ K * |D.u4 x| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (by simp only [K]; linarith) (abs_nonneg _)
    calc _ ≤ |ψ4 x * D.u0 x| + |4 * (ψ3 x * D.u1 x)| + |6 * (ψ2 x * D.u2 x)| +
          |4 * (ψ1 x * D.u3 x)| + |ψ0 x * D.u4 x| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          exact abs_add_le _ _
      _ ≤ _ := by linarith
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hL 2
  rw [sq_abs] at h2
  have h5 := sq_five |D.u0 x| |D.u1 x| |D.u2 x| |D.u3 x| |D.u4 x|
  simp only [sq_abs] at h5
  calc D.L4 x ^ 2 ≤ (K * (|D.u0 x| + |D.u1 x| + |D.u2 x| + |D.u3 x| + |D.u4 x|)) ^ 2 := h2
    _ = K ^ 2 * (|D.u0 x| + |D.u1 x| + |D.u2 x| + |D.u3 x| + |D.u4 x|) ^ 2 := by ring
    _ ≤ K ^ 2 * (5 * (D.u0 x ^ 2 + D.u1 x ^ 2 + D.u2 x ^ 2 + D.u3 x ^ 2 + D.u4 x ^ 2)) := by gcongr
    _ = _ := by ring

/-! ### integration by parts on `[-1/2, 0]` and `[0, 1]` -/

lemma ibp_L :
    (∫ x in (-1/2 : ℝ)..0, D.L1 x * D.L1 x) = D.L1 0 * D.L0 0 - ∫ x in (-1/2 : ℝ)..0, D.L2 x * D.L0 x ∧
    (∫ x in (-1/2 : ℝ)..0, D.L2 x * D.L2 x) = D.L2 0 * D.L1 0 - ∫ x in (-1/2 : ℝ)..0, D.L3 x * D.L1 x ∧
    (∫ x in (-1/2 : ℝ)..0, D.L3 x * D.L3 x) = D.L3 0 * D.L2 0 - ∫ x in (-1/2 : ℝ)..0, D.L4 x * D.L2 x := by
  obtain ⟨c0, c1, c2, c3⟩ := D.continuousOn_L
  obtain ⟨z0, z1, z2, z3⟩ := D.L_neg_half
  have hU : uIcc (-1/2 : ℝ) 0 = Icc (-1/2) 0 := uIcc_of_le (by norm_num)
  have hI : Ioo (min (-1/2 : ℝ) 0) (max (-1/2) 0) = Ioo (-1/2) 0 := by
    rw [min_eq_left (by norm_num), max_eq_right (by norm_num)]
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc (-1/2 : ℝ) 0) → IntervalIntegrable f volume (-1/2) 0 :=
    fun hf => (hU ▸ hf).intervalIntegrable
  have dd := fun x (hx : x ∈ Ioo (min (-1/2 : ℝ) 0) (max (-1/2) 0)) => D.hasDerivAt_L (hI ▸ hx)
  refine ⟨?_, ?_, ?_⟩
  · have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := D.L1) (v := D.L0)
      (u' := D.L2) (v' := D.L1) (hU ▸ c1) (hU ▸ c0) (fun x hx => (dd x hx).2.1)
      (fun x hx => (dd x hx).1) (ii c2) (ii c1)
    rw [h, z1, z0]; ring
  · have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := D.L2) (v := D.L1)
      (u' := D.L3) (v' := D.L2) (hU ▸ c2) (hU ▸ c1) (fun x hx => (dd x hx).2.2.1)
      (fun x hx => (dd x hx).2.1) (ii c3) (ii c2)
    rw [h, z2, z1]; ring
  · have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := D.L3) (v := D.L2)
      (u' := D.L4) (v' := D.L3) (hU ▸ c3) (hU ▸ c2) (fun x hx => (dd x hx).2.2.2)
      (fun x hx => (dd x hx).2.2.1) D.ii_L4 (ii c3)
    rw [h, z3, z2]; ring

lemma ibp_h :
    (∫ x in (0:ℝ)..1, D.h1 x * D.h1 x) = D.h1 1 * D.h0 1 - D.h1 0 * D.h0 0 -
      ∫ x in (0:ℝ)..1, D.h2 x * D.h0 x ∧
    (∫ x in (0:ℝ)..1, D.h2 x * D.h2 x) = D.h2 1 * D.h1 1 - D.h2 0 * D.h1 0 -
      ∫ x in (0:ℝ)..1, D.h3 x * D.h1 x ∧
    (∫ x in (0:ℝ)..1, D.h3 x * D.h3 x) = D.h3 1 * D.h2 1 - D.h3 0 * D.h2 0 -
      ∫ x in (0:ℝ)..1, D.h4 x * D.h2 x := by
  have hU : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hI : Ioo (min (0 : ℝ) 1) (max 0 1) = Ioo 0 1 := by
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one]
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc (0 : ℝ) 1) → IntervalIntegrable f volume 0 1 :=
    fun hf => (hU ▸ hf).intervalIntegrable
  refine ⟨?_, ?_, ?_⟩
  · exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (hU ▸ D.c1) (hU ▸ D.c0)
      (fun x hx => D.d1 x (hI ▸ hx)) (fun x hx => D.d0 x (hI ▸ hx)) (ii D.c2) (ii D.c1)
  · exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (hU ▸ D.c2) (hU ▸ D.c1)
      (fun x hx => D.d2 x (hI ▸ hx)) (fun x hx => D.d1 x (hI ▸ hx)) (ii D.c3) (ii D.c2)
  · exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (hU ▸ D.c3) (hU ▸ D.c2)
      (fun x hx => D.d3 x (hI ▸ hx)) (fun x hx => D.d2 x (hI ▸ hx)) D.i4 (ii D.c3)

end Data

/-! ### integral bounds for the extension -/

lemma comp_bound {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 1) (h0 : ∀ x, 0 ≤ F x) :
    IntervalIntegrable (fun x => 18 * F (-x) + 128 * F (-2 * x)) volume (-1/2) 0 ∧
    ∫ x in (-1/2 : ℝ)..0, (18 * F (-x) + 128 * F (-2 * x)) ≤ 82 * ∫ x in (0:ℝ)..1, F x := by
  obtain ⟨a, b⟩ := Data.ii_comp hF
  refine ⟨(a.const_mul 18).add (b.const_mul 128), ?_⟩
  rw [intervalIntegral.integral_add (a.const_mul 18) (b.const_mul 128),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_neg2_eq]
  have := int_neg_le hF h0
  linarith

/-- interval Cauchy–Schwarz -/
lemma cs_interval {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable (fun x => f x * f x) volume a b)
    (hg : IntervalIntegrable (fun x => g x * g x) volume a b)
    (hfg : IntervalIntegrable (fun x => f x * g x) volume a b) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x * f x) * ∫ x in a..b, g x * g x := by
  set A := ∫ x in a..b, f x * f x
  set B := ∫ x in a..b, g x * g x
  set X := ∫ x in a..b, f x * g x
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * X + B := by
    intro t
    have h0 : 0 ≤ ∫ x in a..b, (t ^ 2 * (f x * f x) - 2 * t * (f x * g x) + g x * g x) :=
      intervalIntegral.integral_nonneg hab fun x _ => by nlinarith [sq_nonneg (t * f x - g x)]
    rw [intervalIntegral.integral_add ((hf.const_mul _).sub (hfg.const_mul _)) hg,
      intervalIntegral.integral_sub (hf.const_mul _) (hfg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h0
    exact h0
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun x _ => mul_self_nonneg _
  rcases hA.eq_or_lt with h | h
  · have hB : 0 ≤ B := intervalIntegral.integral_nonneg hab fun x _ => mul_self_nonneg _
    have hX : X = 0 := by
      by_contra hne
      have := hq ((B + 1) / X)
      rw [← h] at this
      have e : (B + 1) / X * X = B + 1 := div_mul_cancel₀ _ hne
      nlinarith
    rw [hX, ← h]; simp
  · have := hq (X / A)
    have e : (X / A) ^ 2 * A - 2 * (X / A) * X + B = B - X ^ 2 / A := by field_simp; ring
    rw [e] at this
    rw [sub_nonneg, div_le_iff₀ h] at this
    linarith

lemma tri_cs {p1 p2 p3 x1 x2 x3 y1 y2 y3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3)
    (h1 : p1 ^ 2 ≤ x1 * y1) (h2 : p2 ^ 2 ≤ x2 * y2) (h3 : p3 ^ 2 ≤ x3 * y3) :
    (p1 + p2 + p3) ^ 2 ≤ (x1 + x2 + x3) * (y1 + y2 + y3) := by
  set a1 := Real.sqrt x1; set a2 := Real.sqrt x2; set a3 := Real.sqrt x3
  set b1 := Real.sqrt y1; set b2 := Real.sqrt y2; set b3 := Real.sqrt y3
  have ea1 : a1 ^ 2 = x1 := Real.sq_sqrt hx1
  have ea2 : a2 ^ 2 = x2 := Real.sq_sqrt hx2
  have ea3 : a3 ^ 2 = x3 := Real.sq_sqrt hx3
  have eb1 : b1 ^ 2 = y1 := Real.sq_sqrt hy1
  have eb2 : b2 ^ 2 = y2 := Real.sq_sqrt hy2
  have eb3 : b3 ^ 2 = y3 := Real.sq_sqrt hy3
  have q1 : |p1| ≤ a1 * b1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, ea1, eb1]; exact h1
  have q2 : |p2| ≤ a2 * b2 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, ea2, eb2]; exact h2
  have q3 : |p3| ≤ a3 * b3 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, ea3, eb3]; exact h3
  have hs : |p1 + p2 + p3| ≤ a1 * b1 + a2 * b2 + a3 * b3 :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add q1 q2)) q3)
  have hs2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hs2
  refine hs2.trans ?_
  rw [← ea1, ← ea2, ← ea3, ← eb1, ← eb2, ← eb3]
  nlinarith [sq_nonneg (a1 * b2 - a2 * b1), sq_nonneg (a1 * b3 - a3 * b1),
    sq_nonneg (a2 * b3 - a3 * b2)]

lemma log_convex {B0 B1 B2 B3 B4 : ℝ} (h0 : 0 ≤ B0) (h1 : 0 ≤ B1) (h2 : 0 ≤ B2) (h3 : 0 ≤ B3)
    (h4 : 0 ≤ B4) (c1 : B1 ^ 2 ≤ B0 * B2) (c2 : B2 ^ 2 ≤ B1 * B3) (c3 : B3 ^ 2 ≤ B2 * B4) :
    B1 ^ 4 ≤ B0 ^ 3 * B4 := by
  rcases h1.eq_or_lt with e | p1
  · rw [← e]; simp; positivity
  rcases h2.eq_or_lt with e | p2
  · rw [← e] at c1; nlinarith
  have s1 : B2 ^ 4 ≤ B1 ^ 2 * (B2 * B4) := by
    calc B2 ^ 4 = (B2 ^ 2) ^ 2 := by ring
      _ ≤ (B1 * B3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) c2 2
      _ = B1 ^ 2 * B3 ^ 2 := by ring
      _ ≤ B1 ^ 2 * (B2 * B4) := by gcongr
  have s2 : B2 ^ 3 ≤ B1 ^ 2 * B4 := by
    have : B2 * B2 ^ 3 ≤ B2 * (B1 ^ 2 * B4) := by nlinarith
    exact le_of_mul_le_mul_left this p2
  have s3 : B1 ^ 6 ≤ B0 ^ 3 * (B1 ^ 2 * B4) := by
    calc B1 ^ 6 = (B1 ^ 2) ^ 3 := by ring
      _ ≤ (B0 * B2) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) c1 3
      _ = B0 ^ 3 * B2 ^ 3 := by ring
      _ ≤ B0 ^ 3 * (B1 ^ 2 * B4) := by gcongr
  have : B1 ^ 2 * B1 ^ 4 ≤ B1 ^ 2 * (B0 ^ 3 * B4) := by nlinarith
  exact le_of_mul_le_mul_left this (by positivity)

namespace Data

variable (D : Data)

lemma ii_sq_h : IntervalIntegrable (fun x => D.h0 x ^ 2) volume 0 1 ∧
    IntervalIntegrable (fun x => D.h1 x ^ 2) volume 0 1 ∧
    IntervalIntegrable (fun x => D.h2 x ^ 2) volume 0 1 ∧
    IntervalIntegrable (fun x => D.h3 x ^ 2) volume 0 1 := by
  have hU : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  exact ⟨(hU ▸ (D.c0.pow 2)).intervalIntegrable, (hU ▸ (D.c1.pow 2)).intervalIntegrable,
    (hU ▸ (D.c2.pow 2)).intervalIntegrable, (hU ▸ (D.c3.pow 2)).intervalIntegrable⟩

lemma int_L0 : ∫ x in (-1/2 : ℝ)..0, D.L0 x ^ 2 ≤ 209 ^ 2 * 82 * ∫ x in (0:ℝ)..1, D.h0 x ^ 2 := by
  obtain ⟨i0, -, -, -⟩ := D.ii_sq_h
  obtain ⟨hi, hb⟩ := comp_bound i0 (fun x => sq_nonneg _)
  have hU : uIcc (-1/2 : ℝ) 0 = Icc (-1/2) 0 := uIcc_of_le (by norm_num)
  have iL : IntervalIntegrable (fun x => D.L0 x ^ 2) volume (-1/2) 0 :=
    (hU ▸ (D.continuousOn_L.1.pow 2)).intervalIntegrable
  calc ∫ x in (-1/2 : ℝ)..0, D.L0 x ^ 2
      ≤ ∫ x in (-1/2 : ℝ)..0, 209 ^ 2 * (18 * D.h0 (-x) ^ 2 + 128 * D.h0 (-2 * x) ^ 2) :=
        intervalIntegral.integral_mono_on (by norm_num) iL (hi.const_mul _) fun x hx => D.L0_sq hx
    _ = 209 ^ 2 * ∫ x in (-1/2 : ℝ)..0, (18 * D.h0 (-x) ^ 2 + 128 * D.h0 (-2 * x) ^ 2) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ 209 ^ 2 * (82 * ∫ x in (0:ℝ)..1, D.h0 x ^ 2) := by gcongr
    _ = _ := by ring

/-- `H⁴`-type quantity `Σ_{j ≤ 4} ∫₀¹ h_j²`. -/
noncomputable def N4 : ℝ := (∫ x in (0:ℝ)..1, D.h0 x ^ 2) + (∫ x in (0:ℝ)..1, D.h1 x ^ 2) +
  (∫ x in (0:ℝ)..1, D.h2 x ^ 2) + (∫ x in (0:ℝ)..1, D.h3 x ^ 2) + ∫ x in (0:ℝ)..1, D.h4 x ^ 2

lemma int_L4 : IntervalIntegrable (fun x => D.L4 x ^ 2) volume (-1/2) 0 ∧
    ∫ x in (-1/2 : ℝ)..0, D.L4 x ^ 2 ≤ 5 * 846720 ^ 2 * 82 * D.N4 := by
  obtain ⟨i0, i1, i2, i3⟩ := D.ii_sq_h
  obtain ⟨a0, b0⟩ := comp_bound i0 (fun x => sq_nonneg _)
  obtain ⟨a1, b1⟩ := comp_bound i1 (fun x => sq_nonneg _)
  obtain ⟨a2, b2⟩ := comp_bound i2 (fun x => sq_nonneg _)
  obtain ⟨a3, b3⟩ := comp_bound i3 (fun x => sq_nonneg _)
  obtain ⟨a4, b4⟩ := comp_bound D.i4s (fun x => sq_nonneg _)
  set G : ℝ → ℝ := fun x => 5 * 846720 ^ 2 * ((18 * D.h0 (-x) ^ 2 + 128 * D.h0 (-2 * x) ^ 2) +
    (18 * D.h1 (-x) ^ 2 + 128 * D.h1 (-2 * x) ^ 2) + (18 * D.h2 (-x) ^ 2 + 128 * D.h2 (-2 * x) ^ 2) +
    (18 * D.h3 (-x) ^ 2 + 128 * D.h3 (-2 * x) ^ 2) + (18 * D.h4 (-x) ^ 2 + 128 * D.h4 (-2 * x) ^ 2))
  have iG : IntervalIntegrable G volume (-1/2) 0 := ((((a0.add a1).add a2).add a3).add a4).const_mul _
  have hpt : ∀ x ∈ Icc (-1/2 : ℝ) 0, D.L4 x ^ 2 ≤ G x := by
    intro x hx
    obtain ⟨u0, u1, u2, u3, u4⟩ := D.u_sq x
    refine (D.L4_sq hx).trans ?_
    simp only [G]; gcongr
  have hI : Set.uIoc (-1/2 : ℝ) 0 = Ioc (-1/2) 0 := uIoc_of_le (by norm_num)
  have iL : IntervalIntegrable (fun x => D.L4 x ^ 2) volume (-1/2) 0 := by
    refine iG.mono_fun' ((D.ii_L4.def'.aestronglyMeasurable).pow 2) ?_
    rw [hI]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x ⟨hx.1.le, hx.2⟩
  refine ⟨iL, ?_⟩
  calc ∫ x in (-1/2 : ℝ)..0, D.L4 x ^ 2 ≤ ∫ x in (-1/2 : ℝ)..0, G x :=
        intervalIntegral.integral_mono_on (by norm_num) iL iG hpt
    _ = 5 * 846720 ^ 2 * ((∫ x in (-1/2 : ℝ)..0, (18 * D.h0 (-x) ^ 2 + 128 * D.h0 (-2 * x) ^ 2)) +
          (∫ x in (-1/2 : ℝ)..0, (18 * D.h1 (-x) ^ 2 + 128 * D.h1 (-2 * x) ^ 2)) +
          (∫ x in (-1/2 : ℝ)..0, (18 * D.h2 (-x) ^ 2 + 128 * D.h2 (-2 * x) ^ 2)) +
          (∫ x in (-1/2 : ℝ)..0, (18 * D.h3 (-x) ^ 2 + 128 * D.h3 (-2 * x) ^ 2)) +
          (∫ x in (-1/2 : ℝ)..0, (18 * D.h4 (-x) ^ 2 + 128 * D.h4 (-2 * x) ^ 2))) := by
        simp only [G]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (((a0.add a1).add a2).add a3) a4,
          intervalIntegral.integral_add ((a0.add a1).add a2) a3,
          intervalIntegral.integral_add (a0.add a1) a2, intervalIntegral.integral_add a0 a1]
    _ ≤ 5 * 846720 ^ 2 * ((82 * ∫ x in (0:ℝ)..1, D.h0 x ^ 2) + (82 * ∫ x in (0:ℝ)..1, D.h1 x ^ 2) +
          (82 * ∫ x in (0:ℝ)..1, D.h2 x ^ 2) + (82 * ∫ x in (0:ℝ)..1, D.h3 x ^ 2) +
          (82 * ∫ x in (0:ℝ)..1, D.h4 x ^ 2)) := by gcongr
    _ = _ := by unfold N4; ring

end Data

namespace Data

variable (D : Data)

lemma refl_aux {f f' : ℝ → ℝ} (hf : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt f (f' y) y) {x : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (fun x => f (1 - x)) (-f' (1 - x)) x := by
  have h1 : 1 - x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hl : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := (hasDerivAt_id x).const_sub 1
  exact ((hf (1 - x) h1).comp x hl).congr_deriv (by ring)

lemma mapsTo_refl : MapsTo (fun x : ℝ => 1 - x) (Icc (0:ℝ) 1) (Icc 0 1) :=
  fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- the reflection `y ↦ h(1-y)` (with the signs of the derivatives). -/
noncomputable def refl (y0 : D.h0 1 = 0) (y1 : D.h1 1 = 0) : Data where
  h0 := fun x => D.h0 (1 - x)
  h1 := fun x => -D.h1 (1 - x)
  h2 := fun x => D.h2 (1 - x)
  h3 := fun x => -D.h3 (1 - x)
  h4 := fun x => D.h4 (1 - x)
  d0 := fun x hx => refl_aux D.d0 hx
  d1 := fun x hx => (refl_aux D.d1 hx).neg.congr_deriv (by ring)
  d2 := fun x hx => refl_aux D.d2 hx
  d3 := fun x hx => (refl_aux D.d3 hx).neg.congr_deriv (by ring)
  c0 := D.c0.comp (by fun_prop) mapsTo_refl
  c1 := (D.c1.comp (by fun_prop) mapsTo_refl).neg
  c2 := D.c2.comp (by fun_prop) mapsTo_refl
  c3 := (D.c3.comp (by fun_prop) mapsTo_refl).neg
  z0 := by simp [y0]
  z1 := by simp [y1]
  i4 := by simpa using (D.i4.comp_sub_left 1).symm
  i4s := by simpa using (D.i4s.comp_sub_left 1).symm

lemma int_refl (f : ℝ → ℝ) : ∫ x in (0:ℝ)..1, f (1 - x) = ∫ x in (0:ℝ)..1, f x := by
  rw [intervalIntegral.integral_comp_sub_left]; simp

lemma refl_N4 (y0 : D.h0 1 = 0) (y1 : D.h1 1 = 0) :
    (∫ x in (0:ℝ)..1, (D.refl y0 y1).h0 x ^ 2) = ∫ x in (0:ℝ)..1, D.h0 x ^ 2 ∧
    (D.refl y0 y1).N4 = D.N4 := by
  have e0 := int_refl (fun x => D.h0 x ^ 2)
  have e1 := int_refl (fun x => D.h1 x ^ 2)
  have e2 := int_refl (fun x => D.h2 x ^ 2)
  have e3 := int_refl (fun x => D.h3 x ^ 2)
  have e4 := int_refl (fun x => D.h4 x ^ 2)
  refine ⟨e0, ?_⟩
  unfold N4 refl
  simp only [neg_sq]
  rw [e0, e1, e2, e3, e4]

end Data

/-- **Gagliardo–Nirenberg on `[0,1]`**:
`(∫₀¹ h'²)⁴ ≤ C (∫₀¹ h²)³ Σ_{j≤4} ∫₀¹ (h^{(j)})²` when `h(0)=h'(0)=h(1)=h'(1)=0`. -/
theorem interp (D : Data) (y0 : D.h0 1 = 0) (y1 : D.h1 1 = 0) :
    (∫ x in (0:ℝ)..1, D.h1 x ^ 2) ^ 4 ≤
      (1 + 2 * (209 ^ 2 * 82)) ^ 3 * (1 + 2 * (5 * 846720 ^ 2 * 82)) *
        (∫ x in (0:ℝ)..1, D.h0 x ^ 2) ^ 3 * D.N4 := by
  set E := D.refl y0 y1
  -- squares as products
  have sq_eq : ∀ (f : ℝ → ℝ) (a b : ℝ), ∫ x in a..b, f x ^ 2 = ∫ x in a..b, f x * f x :=
    fun f a b => intervalIntegral.integral_congr fun x _ => by simp only [sq]
  have hU : uIcc (-1/2 : ℝ) 0 = Icc (-1/2) 0 := uIcc_of_le (by norm_num)
  have hU1 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have iL : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc (-1/2 : ℝ) 0) →
      IntervalIntegrable f volume (-1/2) 0 := fun hf => hf.intervalIntegrable_of_Icc (by norm_num)
  have iH : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc (0 : ℝ) 1) → IntervalIntegrable f volume 0 1 :=
    fun hf => hf.intervalIntegrable_of_Icc zero_le_one
  -- the quantities
  set A : Data → (Data → ℝ → ℝ) → ℝ := fun F L => ∫ x in (-1/2 : ℝ)..0, L F x * L F x
  set M : (Data → ℝ → ℝ) → ℝ := fun h => ∫ x in (0:ℝ)..1, h D x * h D x
  -- nonnegativity
  have Anon : ∀ F L, 0 ≤ A F L := fun F L =>
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => mul_self_nonneg _
  have Mnon : ∀ h, 0 ≤ M h := fun h =>
    intervalIntegral.integral_nonneg zero_le_one fun x _ => mul_self_nonneg _
  set B0 := A D Data.L0 + M Data.h0 + A E Data.L0
  set B1 := A D Data.L1 + M Data.h1 + A E Data.L1
  set B2 := A D Data.L2 + M Data.h2 + A E Data.L2
  set B3 := A D Data.L3 + M Data.h3 + A E Data.L3
  set B4 := A D Data.L4 + M Data.h4 + A E Data.L4
  have nB : ∀ F L h, 0 ≤ A D L + M h + A F L := fun F L h =>
    add_nonneg (add_nonneg (Anon _ _) (Mnon _)) (Anon _ _)
  -- integration by parts identities
  obtain ⟨LD1, LD2, LD3⟩ := D.ibp_L
  obtain ⟨LE1, LE2, LE3⟩ := E.ibp_L
  obtain ⟨H1, H2, H3⟩ := D.ibp_h
  obtain ⟨zD0, zD1, zD2, zD3⟩ := D.L_zero
  obtain ⟨zE0, zE1, zE2, zE3⟩ := E.L_zero
  have hE0 : E.h0 0 = D.h0 1 := by simp [E, Data.refl]
  have hE1 : E.h1 0 = -D.h1 1 := by simp [E, Data.refl]
  have hE2 : E.h2 0 = D.h2 1 := by simp [E, Data.refl]
  have hE3 : E.h3 0 = -D.h3 1 := by simp [E, Data.refl]
  -- Cauchy–Schwarz for the three pieces
  obtain ⟨cD0, cD1, cD2, cD3⟩ := D.continuousOn_L
  obtain ⟨cE0, cE1, cE2, cE3⟩ := E.continuousOn_L
  obtain ⟨iD4, -⟩ := D.int_L4
  obtain ⟨iE4, -⟩ := E.int_L4
  have pp : ∀ {f g : ℝ → ℝ}, ContinuousOn f (Icc (-1/2 : ℝ) 0) → ContinuousOn g (Icc (-1/2 : ℝ) 0) →
      IntervalIntegrable (fun x => f x * g x) volume (-1/2) 0 := fun hf hg => iL (hf.mul hg)
  have pp1 : ∀ {f g : ℝ → ℝ}, ContinuousOn f (Icc (0 : ℝ) 1) → ContinuousOn g (Icc (0 : ℝ) 1) →
      IntervalIntegrable (fun x => f x * g x) volume 0 1 := fun hf hg => iH (hf.mul hg)
  have sqL4 : ∀ (F : Data), IntervalIntegrable (fun x => F.L4 x ^ 2) volume (-1/2) 0 →
      IntervalIntegrable (fun x => F.L4 x * F.L4 x) volume (-1/2) 0 := fun F h => by
    simpa only [sq] using h
  have h4sq : IntervalIntegrable (fun x => D.h4 x * D.h4 x) volume 0 1 := by
    simpa only [sq] using D.i4s
  have c1 : B1 ^ 2 ≤ B0 * B2 := by
    have e : B1 = -((∫ x in (-1/2 : ℝ)..0, D.L2 x * D.L0 x) + (∫ x in (0:ℝ)..1, D.h2 x * D.h0 x) +
        ∫ x in (-1/2 : ℝ)..0, E.L2 x * E.L0 x) := by
      simp only [B1, A, M]; rw [LD1, LE1, H1, zD1, zD0, zE1, zE0, hE1, hE0, D.z0, D.z1, y0, y1]; ring
    rw [e, neg_sq]
    have k1 := cs_interval (by norm_num) (pp cD2 cD2) (pp cD0 cD0) (pp cD2 cD0)
    have k2 := cs_interval zero_le_one (pp1 D.c2 D.c2) (pp1 D.c0 D.c0) (pp1 D.c2 D.c0)
    have k3 := cs_interval (by norm_num) (pp cE2 cE2) (pp cE0 cE0) (pp cE2 cE0)
    have := tri_cs (Anon D Data.L2) (Mnon Data.h2) (Anon E Data.L2) (Anon D Data.L0) (Mnon Data.h0)
      (Anon E Data.L0) k1 k2 k3
    simpa only [B0, B2, mul_comm] using this
  have c2 : B2 ^ 2 ≤ B1 * B3 := by
    have e : B2 = -((∫ x in (-1/2 : ℝ)..0, D.L3 x * D.L1 x) + (∫ x in (0:ℝ)..1, D.h3 x * D.h1 x) +
        ∫ x in (-1/2 : ℝ)..0, E.L3 x * E.L1 x) := by
      simp only [B2, A, M]; rw [LD2, LE2, H2, zD2, zD1, zE2, zE1, hE2, hE1, D.z1, y1]; ring
    rw [e, neg_sq]
    have k1 := cs_interval (by norm_num) (pp cD3 cD3) (pp cD1 cD1) (pp cD3 cD1)
    have k2 := cs_interval zero_le_one (pp1 D.c3 D.c3) (pp1 D.c1 D.c1) (pp1 D.c3 D.c1)
    have k3 := cs_interval (by norm_num) (pp cE3 cE3) (pp cE1 cE1) (pp cE3 cE1)
    have := tri_cs (Anon D Data.L3) (Mnon Data.h3) (Anon E Data.L3) (Anon D Data.L1) (Mnon Data.h1)
      (Anon E Data.L1) k1 k2 k3
    simpa only [B1, B3, mul_comm] using this
  have c3 : B3 ^ 2 ≤ B2 * B4 := by
    have e : B3 = -((∫ x in (-1/2 : ℝ)..0, D.L4 x * D.L2 x) + (∫ x in (0:ℝ)..1, D.h4 x * D.h2 x) +
        ∫ x in (-1/2 : ℝ)..0, E.L4 x * E.L2 x) := by
      simp only [B3, A, M]; rw [LD3, LE3, H3, zD3, zD2, zE3, zE2, hE3, hE2]; ring
    rw [e, neg_sq]
    have k1 := cs_interval (by norm_num) (sqL4 D iD4) (pp cD2 cD2)
      (D.ii_L4.mul_continuousOn (hU ▸ cD2))
    have k2 := cs_interval zero_le_one h4sq (pp1 D.c2 D.c2) (D.i4.mul_continuousOn (hU1 ▸ D.c2))
    have k3 := cs_interval (by norm_num) (sqL4 E iE4) (pp cE2 cE2)
      (E.ii_L4.mul_continuousOn (hU ▸ cE2))
    have := tri_cs (Anon D Data.L4) (Mnon Data.h4) (Anon E Data.L4) (Anon D Data.L2) (Mnon Data.h2)
      (Anon E Data.L2) k1 k2 k3
    simpa only [B2, B4, mul_comm] using this
  have hlc := log_convex (nB _ _ _) (nB _ _ _) (nB _ _ _) (nB _ _ _) (nB _ _ _) c1 c2 c3
  -- the bounds for B₀, B₄ and M₁ ≤ B₁
  set m0 := ∫ x in (0:ℝ)..1, D.h0 x ^ 2
  have hm0 : 0 ≤ m0 := intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have hN : 0 ≤ D.N4 := by
    unfold Data.N4
    have := fun (f : ℝ → ℝ) => intervalIntegral.integral_nonneg (μ := volume) (a := (0:ℝ)) (b := 1) (f := fun x => f x ^ 2)
      zero_le_one fun x _ => sq_nonneg _
    linarith [this D.h0, this D.h1, this D.h2, this D.h3, this D.h4]
  obtain ⟨rE0, rEN⟩ := D.refl_N4 y0 y1
  have bB0 : B0 ≤ (1 + 2 * (209 ^ 2 * 82)) * m0 := by
    have a1 := D.int_L0
    have a2 := E.int_L0
    rw [sq_eq D.L0] at a1; rw [sq_eq E.L0, rE0] at a2
    have : M Data.h0 = m0 := by simp only [M, m0]; exact (sq_eq _ _ _).symm
    simp only [B0, A]; rw [this] at *; linarith
  have bB4 : B4 ≤ (1 + 2 * (5 * 846720 ^ 2 * 82)) * D.N4 := by
    have a1 := D.int_L4.2
    have a2 := E.int_L4.2
    rw [sq_eq] at a1 a2; rw [rEN] at a2
    have hM4 : M Data.h4 ≤ D.N4 := by
      simp only [M]; rw [← sq_eq]; unfold Data.N4
      have := fun (f : ℝ → ℝ) => intervalIntegral.integral_nonneg (μ := volume) (a := (0:ℝ)) (b := 1)
        (f := fun x => f x ^ 2) zero_le_one fun x _ => sq_nonneg _
      linarith [this D.h0, this D.h1, this D.h2, this D.h3]
    simp only [B4, A]; linarith
  have hM1 : ∫ x in (0:ℝ)..1, D.h1 x ^ 2 ≤ B1 := by
    rw [sq_eq]; simp only [B1, M]; linarith [Anon D Data.L1, Anon E Data.L1]
  have hm1 : 0 ≤ ∫ x in (0:ℝ)..1, D.h1 x ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  calc (∫ x in (0:ℝ)..1, D.h1 x ^ 2) ^ 4 ≤ B1 ^ 4 := pow_le_pow_left₀ hm1 hM1 4
    _ ≤ B0 ^ 3 * B4 := hlc
    _ ≤ ((1 + 2 * (209 ^ 2 * 82)) * m0) ^ 3 * ((1 + 2 * (5 * 846720 ^ 2 * 82)) * D.N4) := by
        gcongr
        · exact nB _ _ _
        · exact nB _ _ _
    _ = _ := by ring

end InverseProblemsLean.Interp
