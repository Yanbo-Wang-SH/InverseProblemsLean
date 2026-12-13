import InverseProblemsLean.Hankel.NoPole
import InverseProblemsLean.Fractional.MLLaplace

/-! # Pollard's representation `E_β(-τ^β) = ∫₀^∞ e^{-sτ} K(s) ds`, `K ≥ 0` (`0 < β < 1`)

`K(s) = (sin βπ/π) s^{β-1}/(s^{2β} + 2 s^β cos βπ + 1)`. Consequently `t ↦ E_β(-t)` has negative
derivative on `t > 0`. -/

open Complex MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Hankel

variable {β : ℝ}

/-- `|e^{βw} + t| ≥ √(1-|cos βπ|) t` on the strip `|Im w| ≤ π`. -/
lemma den_neg_real (hβ : 0 < β) (hβ1 : β < 1) {t : ℝ} (ht : 0 < t) {w : ℂ}
    (hw : |w.im| ≤ Real.pi) :
    Real.sqrt (1 - |Real.cos (β * Real.pi)|) * t ≤ ‖cexp (β * w) - (-(t : ℂ))‖ := by
  set k := |Real.cos (β * Real.pi)|
  set ρ := Real.exp (β * w.re)
  set φ := β * w.im
  have hk1 : k < 1 := by
    simp only [k]
    rw [abs_lt]
    constructor
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := β * Real.pi) (y := Real.pi)
        (by positivity) le_rfl (by nlinarith [Real.pi_pos])
      rw [Real.cos_pi] at this; linarith
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := β * Real.pi)
        le_rfl (by nlinarith [Real.pi_pos]) (by positivity)
      rw [Real.cos_zero] at this; linarith
  have hφ : |φ| ≤ β * Real.pi := by
    simp only [φ]; rw [abs_mul, abs_of_pos hβ]; exact mul_le_mul_of_nonneg_left hw hβ.le
  have hcos : -k ≤ Real.cos φ := by
    have h1 : Real.cos (β * Real.pi) ≤ Real.cos |φ| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [Real.pi_pos]) hφ
    rw [Real.cos_abs] at h1
    have := neg_abs_le (Real.cos (β * Real.pi))
    linarith
  have hre : (cexp (β * w) - (-(t : ℂ))).re = ρ * Real.cos φ + t := by
    simp [exp_re, ρ, φ, mul_re]
  have him : (cexp (β * w) - (-(t : ℂ))).im = ρ * Real.sin φ := by
    simp [exp_im, ρ, φ, mul_im]
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, Real.sq_sqrt (by linarith),
    Complex.sq_norm, normSq_apply, hre, him]
  have hρ := Real.exp_pos (β * w.re)
  have hcs := Real.sin_sq_add_cos_sq φ
  have hk0 : 0 ≤ k := abs_nonneg _
  have e : (ρ * Real.cos φ + t) * (ρ * Real.cos φ + t) + ρ * Real.sin φ * (ρ * Real.sin φ) =
      ρ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + 2 * ρ * t * Real.cos φ + t ^ 2 := by ring
  rw [e, hcs]
  nlinarith [mul_nonneg hk0 (sq_nonneg (ρ - t)), mul_nonneg (sub_nonneg.2 hk1.le) (sq_nonneg ρ),
    mul_le_mul_of_nonneg_left hcos (mul_nonneg hρ.le ht.le)]

/-- `D(r) = r^{2β} + 2 r^β t cos βπ + t²`. -/
noncomputable def Dt (β t r : ℝ) : ℝ := (r ^ β) ^ 2 + 2 * r ^ β * t * Real.cos (β * Real.pi) + t ^ 2

/-- **Collapsed representation on the negative axis**:
`E_β(-t) = (sin βπ/π) ∫₀^∞ e^{-r} r^{β-1} t/D(r) dr`. -/
theorem ML_neg_real (hβ : 0 < β) (hβ1 : β < 1) {t : ℝ} (ht : 0 < t) :
    InverseProblemsLean.Fractional.mittagLeffler β 1 (-(t : ℂ)) =
      ((Real.sin (β * Real.pi) / Real.pi *
        ∫ r in Ioi (0:ℝ), Real.exp (-r) * r ^ (β - 1) * (t / Dt β t r) : ℝ) : ℂ) := by
  set z : ℂ := -(t : ℂ) with hzdef
  set k := |Real.cos (β * Real.pi)|
  have hk1 : k < 1 := by
    have := den_neg_real hβ hβ1 ht (w := 0) (by simp [Real.pi_pos.le])
    by_contra h; push_neg at h
    have h0 : Real.sqrt (1 - k) = 0 := Real.sqrt_eq_zero'.2 (by linarith)
    -- use a direct bound instead
    simp only [k] at h
    have h2 := abs_lt.2 ⟨(by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := β * Real.pi) (y := Real.pi)
        (by positivity) le_rfl (by nlinarith [Real.pi_pos])
      rw [Real.cos_pi] at this; linarith : -1 < Real.cos (β * Real.pi)), (by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := β * Real.pi)
        le_rfl (by nlinarith [Real.pi_pos]) (by positivity)
      rw [Real.cos_zero] at this; linarith : Real.cos (β * Real.pi) < 1)⟩
    linarith
  have hc : 0 < Real.sqrt (1 - k) * t := mul_pos (Real.sqrt_pos.2 (by linarith)) ht
  have hE := ML_nopole hβ (θ := Real.pi) (c := Real.sqrt (1 - k) * t)
    (by linarith [Real.pi_pos]) le_rfl hc (fun w hw => den_neg_real hβ hβ1 ht hw)
  obtain ⟨e1, he1⟩ : ∃ e, e = cexp (β * Real.pi * I) := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e, e = cexp (-(β * Real.pi * I)) := ⟨_, rfl⟩
  have he12 : e1 * e2 = 1 := by rw [he1, he2, ← exp_add]; simp
  have hc2 : e1 + e2 = 2 * (Real.cos (β * Real.pi) : ℂ) := by
    rw [ofReal_cos, two_cos, he1, he2]; push_cast; ring_nf
  have hs2 : e1 - e2 = 2 * I * (Real.sin (β * Real.pi) : ℂ) := by
    have h := two_sin ((β : ℂ) * Real.pi)
    rw [ofReal_sin, he1, he2]; push_cast
    rw [show -((β : ℂ) * Real.pi) * I = -(β * Real.pi * I) by ring] at h
    linear_combination (-I) * h + (cexp (β * Real.pi * I) - cexp (-(β * Real.pi * I))) * I_sq
  have hexpβ : ∀ v c : ℝ, cexp (β * ((v : ℂ) + c * I)) =
      ((Real.exp v ^ β : ℝ) : ℂ) * cexp (β * c * I) := fun v c => by
    rw [show (β : ℂ) * ((v : ℂ) + c * I) = ((β * v : ℝ) : ℂ) + β * c * I by push_cast; ring,
      exp_add, ← ofReal_exp, Real.rpow_def_of_pos (Real.exp_pos v), Real.log_exp]
    congr 3; ring
  have hDpos : ∀ r : ℝ, 0 < r → 0 < Dt β t r := fun r hr => by
    have := den_neg_real hβ hβ1 ht (w := ((Real.log r / β : ℝ) : ℂ)) (by simp [Real.pi_pos.le])
    have hrβ : 0 < r ^ β := Real.rpow_pos_of_pos hr β
    unfold Dt
    have hcos := neg_abs_le (Real.cos (β * Real.pi))
    nlinarith [sq_nonneg (r ^ β - t), mul_pos hrβ ht, mul_nonneg (sub_nonneg.2 hk1.le) (sq_nonneg (r ^ β))]
  set G : ℝ → ℂ := fun r => ((Real.exp (-r) * r ^ (β - 1) * (t / Dt β t r) : ℝ) : ℂ) *
    (2 * I * Real.sin (β * Real.pi)) with hG
  have hpt : ∀ v : ℝ, Phi β z (v + (Real.pi : ℂ) * I) - Phi β z (v + ((-Real.pi : ℝ) : ℂ) * I) =
      Real.exp v • G (Real.exp v) := by
    intro v
    set ρ := Real.exp v with hρ
    have hρ0 : 0 < ρ := Real.exp_pos v
    set A : ℂ := ((ρ ^ β : ℝ) : ℂ) with hA
    have hexp1 : ∀ c : ℝ, cexp ((c : ℂ) * I) = -1 → cexp (cexp ((v : ℂ) + c * I)) =
        ((Real.exp (-ρ) : ℝ) : ℂ) := fun c hc => by
      have h1 : cexp ((v : ℂ) + c * I) = -(ρ : ℂ) := by rw [exp_add, hc, hρ, ofReal_exp]; ring
      rw [h1, ofReal_exp (-ρ), ofReal_neg]
    have hD : ((Dt β t ρ : ℝ) : ℂ) = (A * e1 + t) * (A * e2 + t) := by
      unfold Dt; push_cast at hc2 ⊢
      linear_combination (-(A ^ 2)) * he12 - A * t * hc2
    have hDne : ((Dt β t ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hDpos ρ hρ0).ne'
    have hd1 : A * e1 + t ≠ 0 := fun h => hDne (by rw [hD, h, zero_mul])
    have hd2 : A * e2 + t ≠ 0 := fun h => hDne (by rw [hD, h, mul_zero])
    unfold Phi
    rw [hexp1 _ exp_pi_I', hexp1 _ exp_neg_pi_I', hexpβ, hexpβ,
      show (β : ℂ) * (Real.pi : ℝ) * I = β * Real.pi * I by rfl,
      show (β : ℂ) * ((-Real.pi : ℝ) : ℂ) * I = -(β * Real.pi * I) by push_cast; ring, ← he1, ← he2,
      ← hA, hzdef, sub_neg_eq_add, sub_neg_eq_add]
    simp only [hG]
    rw [real_smul, ofReal_mul, ofReal_mul, ofReal_div, hD, Real.rpow_sub_one hρ0.ne', ofReal_div,
      ← hA]
    obtain ⟨S, hS⟩ : ∃ S : ℂ, S = (Real.sin (β * Real.pi) : ℂ) := ⟨_, rfl⟩
    rw [← hS] at hs2 ⊢
    rw [← hs2]
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
    rw [div_sub_div _ _ hd1 hd2]
    field_simp
    ring
  have hray : ∀ c' : ℝ, |c'| = Real.pi → Real.cos c' = -1 →
      Integrable fun v : ℝ => Phi β z (v + c' * I) := by
    intro c' hc' hcos
    have hden : ∀ v : ℝ, Real.sqrt (1 - k) * t ≤ ‖cexp (β * ((v : ℂ) + c' * I)) - z‖ := fun v =>
      den_neg_real hβ hβ1 ht (by simp [hc'])
    have hcont : Continuous fun v : ℝ => Phi β z (v + c' * I) := by
      have h1 : Continuous fun v : ℝ => cexp (cexp ((v : ℂ) + c' * I)) * cexp ((β : ℂ) * ((v : ℂ) + c' * I)) := by
        fun_prop
      have h2 : Continuous fun v : ℝ => cexp ((β : ℂ) * ((v : ℂ) + c' * I)) - z := by fun_prop
      refine h1.div h2 fun v h => ?_
      have := hden v; rw [h, norm_zero] at this; linarith
    refine ((integrable_gexp hβ).div_const (Real.sqrt (1 - k) * t)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [norm_Phi_ray c' hcos v]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hc (hden v)
  have hint1 := hray Real.pi abs_pi Real.cos_pi
  have hint2 := hray (-Real.pi) abs_neg_pi cos_neg_pi'
  have hsub : -(∫ v : ℝ, Phi β z (v + ((-Real.pi : ℝ) : ℂ) * I)) +
      ∫ v : ℝ, Phi β z (v + (Real.pi : ℂ) * I) = ∫ r in Ioi (0:ℝ), G r := by
    rw [← integral_comp_exp, neg_add_eq_sub, ← integral_sub hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun v => hpt v)
  rw [hsub] at hE
  simp only [hG] at hE
  rw [MeasureTheory.integral_mul_const, integral_complex_ofReal] at hE
  have h2π : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hEq : InverseProblemsLean.Fractional.mittagLeffler β 1 z = (2 * Real.pi * I)⁻¹ *
      ((↑(∫ r in Ioi (0:ℝ), Real.exp (-r) * r ^ (β - 1) * (t / Dt β t r)) : ℂ) *
        (2 * I * Real.sin (β * Real.pi))) := by
    rw [← hE]; field_simp; rfl
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ r in Ioi (0:ℝ), Real.exp (-r) * r ^ (β - 1) * (t / Dt β t r) :=
    ⟨_, rfl⟩
  rw [← hJ] at hEq ⊢
  rw [hEq]
  push_cast
  field_simp

/-- Pollard's kernel. -/
noncomputable def Kp (β s : ℝ) : ℝ :=
  Real.sin (β * Real.pi) / Real.pi * s ^ (β - 1) / Dt β 1 s

lemma kcos_lt (hβ : 0 < β) (hβ1 : β < 1) : |Real.cos (β * Real.pi)| < 1 := by
  rw [abs_lt]
  constructor
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := β * Real.pi) (y := Real.pi)
      (by positivity) le_rfl (by nlinarith [Real.pi_pos])
    rw [Real.cos_pi] at this; linarith
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := β * Real.pi)
      le_rfl (by nlinarith [Real.pi_pos]) (by positivity)
    rw [Real.cos_zero] at this; linarith

lemma Dt_ge (hβ : 0 < β) (hβ1 : β < 1) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) :
    (1 - |Real.cos (β * Real.pi)|) * t ^ 2 ≤ Dt β t r := by
  have hk1 := kcos_lt hβ hβ1
  have hrβ : 0 < r ^ β := Real.rpow_pos_of_pos hr β
  unfold Dt
  have hcos := neg_abs_le (Real.cos (β * Real.pi))
  have hk0 := abs_nonneg (Real.cos (β * Real.pi))
  nlinarith [mul_nonneg hk0 (sq_nonneg (r ^ β - t)), mul_nonneg (sub_nonneg.2 hk1.le) (sq_nonneg (r ^ β)),
    mul_le_mul_of_nonneg_left hcos (mul_nonneg hrβ.le ht)]

lemma Kp_nonneg (hβ : 0 < β) (hβ1 : β < 1) {s : ℝ} (hs : 0 < s) : 0 < Kp β s := by
  unfold Kp
  have hD : 0 < Dt β 1 s := lt_of_lt_of_le (by have := kcos_lt hβ hβ1; nlinarith)
    (Dt_ge hβ hβ1 zero_le_one hs)
  have hsin : 0 < Real.sin (β * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have := Real.rpow_pos_of_pos hs (β - 1)
  positivity

lemma Kp_le (hβ : 0 < β) (hβ1 : β < 1) {s : ℝ} (hs : 0 < s) :
    Kp β s ≤ Real.sin (β * Real.pi) / Real.pi / (1 - |Real.cos (β * Real.pi)|) * s ^ (β - 1) := by
  have hk := kcos_lt hβ hβ1
  have hD := Dt_ge hβ hβ1 zero_le_one hs
  rw [one_pow, mul_one] at hD
  unfold Kp
  have hsin : 0 ≤ Real.sin (β * Real.pi) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hs' := Real.rpow_pos_of_pos hs (β - 1)
  rw [div_le_iff₀ (lt_of_lt_of_le (by linarith) hD)]
  calc Real.sin (β * Real.pi) / Real.pi * s ^ (β - 1)
      = Real.sin (β * Real.pi) / Real.pi / (1 - |Real.cos (β * Real.pi)|) * s ^ (β - 1) *
          (1 - |Real.cos (β * Real.pi)|) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

/-- **Pollard's representation**: `E_β(-τ^β) = ∫₀^∞ e^{-sτ} K(s) ds`. -/
theorem pollard (hβ : 0 < β) (hβ1 : β < 1) {τ : ℝ} (hτ : 0 < τ) :
    InverseProblemsLean.Fractional.mittagLeffler β 1 (-((τ ^ β : ℝ) : ℂ)) =
      ((∫ s in Ioi (0:ℝ), Real.exp (-(s * τ)) * Kp β s : ℝ) : ℂ) := by
  have htβ : 0 < τ ^ β := Real.rpow_pos_of_pos hτ β
  rw [ML_neg_real hβ hβ1 htβ]
  congr 1
  set g : ℝ → ℝ := fun r => Real.exp (-r) * r ^ (β - 1) * (τ ^ β / Dt β (τ ^ β) r)
  have hsub := integral_comp_mul_left_Ioi g 0 hτ
  rw [mul_zero, smul_eq_mul] at hsub
  rw [show (∫ r in Ioi (0:ℝ), Real.exp (-r) * r ^ (β - 1) * (τ ^ β / Dt β (τ ^ β) r)) =
    τ * ∫ x in Ioi (0:ℝ), g (τ * x) by rw [hsub, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]]
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : (0:ℝ) < s := hs
  simp only [g, Kp, Dt]
  rw [Real.mul_rpow hτ.le hs0.le, Real.mul_rpow hτ.le hs0.le, Real.rpow_sub_one hτ.ne']
  have hQ := Dt_ge hβ hβ1 zero_le_one hs0
  have hk := kcos_lt hβ hβ1
  have hQ0 : 0 < Dt β 1 s := lt_of_lt_of_le (by nlinarith) hQ
  unfold Dt at hQ0
  have hsβ := Real.rpow_pos_of_pos hs0 β
  have hpi := Real.pi_pos
  have hD' : (τ ^ β * s ^ β) ^ 2 + 2 * (τ ^ β * s ^ β) * τ ^ β * Real.cos (β * Real.pi) +
      (τ ^ β) ^ 2 = (τ ^ β) ^ 2 * ((s ^ β) ^ 2 + 2 * s ^ β * 1 * Real.cos (β * Real.pi) + 1 ^ 2) := by
    ring
  rw [hD']
  field_simp

lemma measurable_Kp : Measurable (Kp β) := by
  unfold Kp Dt; fun_prop

/-- `F(τ) = ∫₀^∞ e^{-sτ} K(s) ds`. -/
noncomputable def FL (β τ : ℝ) : ℝ := ∫ s in Ioi (0:ℝ), Real.exp (-(s * τ)) * Kp β s

lemma hasDerivAt_FL (hβ : 0 < β) (hβ1 : β < 1) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    HasDerivAt (FL β) (∫ s in Ioi (0:ℝ), -s * Real.exp (-(s * τ₀)) * Kp β s) τ₀ := by
  set C := Real.sin (β * Real.pi) / Real.pi / (1 - |Real.cos (β * Real.pi)|)
  have hk := kcos_lt hβ hβ1
  have hC : 0 ≤ C := by
    have : 0 ≤ Real.sin (β * Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    have := Real.pi_pos
    simp only [C]; apply div_nonneg (div_nonneg ‹_› this.le); linarith
  have hm : ∀ τ : ℝ, AEStronglyMeasurable (fun s => Real.exp (-(s * τ)) * Kp β s)
      (volume.restrict (Ioi 0)) := fun τ =>
    ((by fun_prop : Measurable fun s : ℝ => Real.exp (-(s * τ))).mul measurable_Kp).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun s => -s * Real.exp (-(s * τ₀)) * Kp β s)
      (volume.restrict (Ioi 0)) :=
    ((by fun_prop : Measurable fun s : ℝ => -s * Real.exp (-(s * τ₀))).mul measurable_Kp).aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun τ s => Real.exp (-(s * τ)) * Kp β s)
    (F' := fun τ s => -s * Real.exp (-(s * τ)) * Kp β s) (x₀ := τ₀)
    (bound := fun s => C * (s ^ β * Real.exp (-(τ₀ / 2 * s))))
    (Metric.ball_mem_nhds τ₀ (half_pos hτ₀)) (Eventually.of_forall hm) ?_ hm' ?_ ?_ ?_
  · exact key.2
  · refine ((InverseProblemsLean.Fractional.integrableOn_rpow_mul_exp_neg (q := β - 1) (by linarith)
      hτ₀).const_mul C).mono' (hm τ₀) ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
    have hs0 : (0:ℝ) < s := hs
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Kp_nonneg hβ hβ1 hs0).le)]
    calc Real.exp (-(s * τ₀)) * Kp β s ≤ Real.exp (-(s * τ₀)) * (C * s ^ (β - 1)) :=
          mul_le_mul_of_nonneg_left (Kp_le hβ hβ1 hs0) (Real.exp_pos _).le
      _ = C * (s ^ (β - 1) * Real.exp (-(τ₀ * s))) := by rw [mul_comm s τ₀]; ring
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs τ hτ => ?_
    have hs0 : (0:ℝ) < s := hs
    have hτ' : τ₀ / 2 ≤ τ := by
      rw [Metric.mem_ball, Real.dist_eq] at hτ
      have := (abs_lt.1 hτ).1; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hs0,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Kp_nonneg hβ hβ1 hs0)]
    have h1 : Real.exp (-(s * τ)) ≤ Real.exp (-(τ₀ / 2 * s)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 := Kp_le hβ hβ1 hs0
    have h3 : s * s ^ (β - 1) = s ^ β := by
      rw [Real.rpow_sub_one hs0.ne']; field_simp
    calc s * Real.exp (-(s * τ)) * Kp β s ≤ s * Real.exp (-(τ₀ / 2 * s)) * (C * s ^ (β - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hs0.le) h2 (Kp_nonneg hβ hβ1 hs0).le
            (by positivity)
      _ = C * (s ^ β * Real.exp (-(τ₀ / 2 * s))) := by rw [← h3]; ring
  · exact (InverseProblemsLean.Fractional.integrableOn_rpow_mul_exp_neg (q := β) (by linarith)
      (half_pos hτ₀)).const_mul C
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun s _ τ _ => ?_
    have h1 : HasDerivAt (fun τ : ℝ => -(s * τ)) (-s) τ := by
      convert (hasDerivAt_mul_const (-s) : HasDerivAt (fun x : ℝ => x * (-s)) (-s) τ) using 1
      funext x; ring
    have h2 := (h1.exp).mul_const (Kp β s)
    convert h2 using 1
    ring

/-- **Complete monotonicity input `hCM`**: for `0 < β ≤ 1`, `t ↦ E_β(-t)` has negative
derivative at every `t > 0`. -/
theorem hasDerivAt_ML_neg (hβ : 0 < β) (hβ1 : β ≤ 1) {t : ℝ} (ht : 0 < t) :
    ∃ d < 0, HasDerivAt (fun t : ℝ => (InverseProblemsLean.Fractional.mittagLeffler β 1 (-(t : ℂ))).re) d t := by
  rcases hβ1.lt_or_eq with hβ1 | rfl
  · set τ := t ^ (1 / β)
    have hτ : 0 < τ := Real.rpow_pos_of_pos ht _
    have heq : ∀ t' : ℝ, 0 < t' →
        (InverseProblemsLean.Fractional.mittagLeffler β 1 (-(t' : ℂ))).re = FL β (t' ^ (1 / β)) := by
      intro t' ht'
      have h := pollard hβ hβ1 (Real.rpow_pos_of_pos ht' (1 / β))
      rw [← Real.rpow_mul ht'.le, one_div_mul_cancel hβ.ne', Real.rpow_one] at h
      rw [h, ofReal_re]; rfl
    have hd1 := hasDerivAt_FL hβ hβ1 hτ
    have hd2 : HasDerivAt (fun t : ℝ => t ^ (1 / β)) (1 / β * t ^ (1 / β - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hcomp := hd1.comp t hd2
    refine ⟨_, ?_, hcomp.congr_of_eventuallyEq ?_⟩
    · have hpos : 0 < ∫ s in Ioi (0:ℝ), s * Real.exp (-(s * τ)) * Kp β s := by
        set C := Real.sin (β * Real.pi) / Real.pi / (1 - |Real.cos (β * Real.pi)|)
        have hk := kcos_lt hβ hβ1
        have hint : IntegrableOn (fun s => s * Real.exp (-(s * τ)) * Kp β s) (Ioi 0) := by
          refine ((InverseProblemsLean.Fractional.integrableOn_rpow_mul_exp_neg (q := β) (by linarith)
            hτ).const_mul C).mono'
            (((by fun_prop : Measurable fun s : ℝ => s * Real.exp (-(s * τ))).mul
              measurable_Kp).aestronglyMeasurable)
            ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
          have hs0 : (0:ℝ) < s := hs
          rw [Real.norm_of_nonneg (by have := Kp_nonneg hβ hβ1 hs0; positivity)]
          have h3 : s * s ^ (β - 1) = s ^ β := by
            rw [Real.rpow_sub_one hs0.ne']; field_simp
          calc s * Real.exp (-(s * τ)) * Kp β s ≤ s * Real.exp (-(s * τ)) * (C * s ^ (β - 1)) :=
                mul_le_mul_of_nonneg_left (Kp_le hβ hβ1 hs0) (by positivity)
            _ = C * (s ^ β * Real.exp (-(τ * s))) := by rw [← h3, mul_comm s τ]; ring
        rw [integral_pos_iff_support_of_nonneg_ae _ hint]
        · rw [Measure.restrict_apply' measurableSet_Ioi]
          have : Function.support (fun s => s * Real.exp (-(s * τ)) * Kp β s) ∩ Ioi 0 = Ioi 0 := by
            ext s
            simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
            constructor
            · exact fun h => h.2
            · intro hs; exact ⟨(by have := Kp_nonneg hβ hβ1 hs; positivity), hs⟩
          rw [this, Real.volume_Ioi]; exact ENNReal.zero_lt_top
        · exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
            have hs0 : (0:ℝ) < s := hs
            have := Kp_nonneg hβ hβ1 hs0
            show (0:ℝ) ≤ s * Real.exp (-(s * τ)) * Kp β s
            positivity
      have : (∫ s in Ioi (0:ℝ), -s * Real.exp (-(s * τ)) * Kp β s) =
          -∫ s in Ioi (0:ℝ), s * Real.exp (-(s * τ)) * Kp β s := by
        rw [← MeasureTheory.integral_neg]; congr 1; funext s; ring
      rw [this]
      have : 0 < 1 / β * t ^ (1 / β - 1) := by positivity
      nlinarith
    · filter_upwards [lt_mem_nhds ht] with t' ht'
      exact heq t' ht'
  · refine ⟨-Real.exp (-t), by linarith [Real.exp_pos (-t)], ?_⟩
    have : (fun t : ℝ => (InverseProblemsLean.Fractional.mittagLeffler 1 1 (-(t : ℂ))).re) =
        fun t => Real.exp (-t) := by
      funext t; rw [InverseProblemsLean.Fractional.mittagLeffler_one_one, ← ofReal_neg, ← ofReal_exp,
        ofReal_re]
    rw [this]
    have h := (hasDerivAt_neg t).exp
    convert h using 1
    ring

end InverseProblemsLean.Hankel
