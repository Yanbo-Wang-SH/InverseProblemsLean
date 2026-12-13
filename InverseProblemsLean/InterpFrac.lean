import InverseProblemsLean.Interp4

/-! # Fractional Sobolev–Slobodeckij interpolation on `[0,1]`

For `s = 3 + σ`, `σ ∈ (0,1)`, the space `H^s(0,1)` with the Sobolev–Slobodeckij norm
`‖f‖²_{H^s} = Σ_{j≤3} ‖f^{(j)}‖²_{L²} + [f''']²_σ`,
`[g]²_σ = ∫₀¹∫₀¹ |g(x) - g(y)|² / |x - y|^{1+2σ} dx dy`.

* `markov`: `‖p'‖_{L²(I)} ≤ √200 |I|⁻¹ ‖p‖_{L²(I)}` for cubic `p`;
* `osc_le`: `‖g - ⨍_I g‖²_{L²(I)} ≤ |I|^{2σ} [g]²_{σ,I}`;
* `local_est`: a Bramble–Hilbert estimate on a subinterval;
* `interp_frac`: `‖f'‖²_{L²} ≤ 4002 ‖f‖^{2(1-1/s)}_{L²} (‖f‖²_{L²} + [f''']²_σ)^{1/s}`;
* `sup_frac`: `|g(x)| ≤ ‖g‖_{L²} + C_σ [g]_σ` for `σ > 1/2` (Garsia–Rodemich–Rumsey). -/

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ENNReal

namespace InverseProblemsLean.InterpFrac

/-! ### Markov inequality for cubics -/

lemma int_poly6 (a ε d0 d1 d2 d3 d4 d5 d6 : ℝ) :
    ∫ x in a..a + ε, (d0 + d1 * (x - a) + d2 * (x - a) ^ 2 + d3 * (x - a) ^ 3 + d4 * (x - a) ^ 4 +
      d5 * (x - a) ^ 5 + d6 * (x - a) ^ 6) =
    d0 * ε + d1 * ε ^ 2 / 2 + d2 * ε ^ 3 / 3 + d3 * ε ^ 4 / 4 + d4 * ε ^ 5 / 5 + d5 * ε ^ 6 / 6 +
      d6 * ε ^ 7 / 7 := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := a + ε)
    (f := fun x => d0 * (x - a) + d1 * (x - a) ^ 2 / 2 + d2 * (x - a) ^ 3 / 3 + d3 * (x - a) ^ 4 / 4 +
      d4 * (x - a) ^ 5 / 5 + d5 * (x - a) ^ 6 / 6 + d6 * (x - a) ^ 7 / 7)
    (f' := fun x => d0 + d1 * (x - a) + d2 * (x - a) ^ 2 + d3 * (x - a) ^ 3 + d4 * (x - a) ^ 4 +
      d5 * (x - a) ^ 5 + d6 * (x - a) ^ 6)
    (fun x _ => by
      have h := (hasDerivAt_id x).sub_const a
      have := ((((((h.const_mul d0).add ((h.pow 2).const_mul d1 |>.div_const 2)).add
        ((h.pow 3).const_mul d2 |>.div_const 3)).add ((h.pow 4).const_mul d3 |>.div_const 4)).add
        ((h.pow 5).const_mul d4 |>.div_const 5)).add ((h.pow 6).const_mul d5 |>.div_const 6)).add
        ((h.pow 7).const_mul d6 |>.div_const 7)
      refine this.congr_deriv ?_
      simp only [id]; push_cast; ring)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [this]; simp only [add_sub_cancel_left, sub_self]; ring

/-- **Markov inequality** for cubics: `ε² ∫_a^{a+ε} p'² ≤ 200 ∫_a^{a+ε} p²`. -/
lemma markov (a ε c0 c1 c2 c3 : ℝ) (hε : 0 ≤ ε) :
    ε ^ 2 * ∫ x in a..a + ε, (c1 + 2 * c2 * (x - a) + 3 * c3 * (x - a) ^ 2) ^ 2 ≤
      200 * ∫ x in a..a + ε, (c0 + c1 * (x - a) + c2 * (x - a) ^ 2 + c3 * (x - a) ^ 3) ^ 2 := by
  have e1 : ∫ x in a..a + ε, (c1 + 2 * c2 * (x - a) + 3 * c3 * (x - a) ^ 2) ^ 2 =
      ∫ x in a..a + ε, (c1 ^ 2 + (4 * c1 * c2) * (x - a) + (4 * c2 ^ 2 + 6 * c1 * c3) * (x - a) ^ 2 +
        (12 * c2 * c3) * (x - a) ^ 3 + (9 * c3 ^ 2) * (x - a) ^ 4 + 0 * (x - a) ^ 5 +
        0 * (x - a) ^ 6) :=
    intervalIntegral.integral_congr fun x _ => by ring
  have e0 : ∫ x in a..a + ε, (c0 + c1 * (x - a) + c2 * (x - a) ^ 2 + c3 * (x - a) ^ 3) ^ 2 =
      ∫ x in a..a + ε, (c0 ^ 2 + (2 * c0 * c1) * (x - a) + (c1 ^ 2 + 2 * c0 * c2) * (x - a) ^ 2 +
        (2 * c0 * c3 + 2 * c1 * c2) * (x - a) ^ 3 + (c2 ^ 2 + 2 * c1 * c3) * (x - a) ^ 4 +
        (2 * c2 * c3) * (x - a) ^ 5 + c3 ^ 2 * (x - a) ^ 6) :=
    intervalIntegral.integral_congr fun x _ => by ring
  rw [e1, e0, int_poly6, int_poly6]
  set b0 := c0
  set b1 := c1 * ε
  set b2 := c2 * ε ^ 2
  set b3 := c3 * ε ^ 3
  have key : 200 * (c0 ^ 2 * ε + 2 * c0 * c1 * ε ^ 2 / 2 + (c1 ^ 2 + 2 * c0 * c2) * ε ^ 3 / 3 +
      (2 * c0 * c3 + 2 * c1 * c2) * ε ^ 4 / 4 + (c2 ^ 2 + 2 * c1 * c3) * ε ^ 5 / 5 +
      2 * c2 * c3 * ε ^ 6 / 6 + c3 ^ 2 * ε ^ 7 / 7) -
      ε ^ 2 * (c1 ^ 2 * ε + 4 * c1 * c2 * ε ^ 2 / 2 + (4 * c2 ^ 2 + 6 * c1 * c3) * ε ^ 3 / 3 +
        12 * c2 * c3 * ε ^ 4 / 4 + 9 * c3 ^ 2 * ε ^ 5 / 5 + 0 * ε ^ 6 / 6 + 0 * ε ^ 7 / 7) =
      ε * (200 * (b0 + b1 / 2 + b2 / 3 + b3 / 4) ^ 2 + 47 / 3 * (b1 + b2 + 42 / 47 * b3) ^ 2 +
        7 / 9 * (b2 + 3 / 2 * b3) ^ 2 + 71 / 6580 * b3 ^ 2) := by
    simp only [b0, b1, b2, b3]; ring
  have : 0 ≤ ε * (200 * (b0 + b1 / 2 + b2 / 3 + b3 / 4) ^ 2 + 47 / 3 * (b1 + b2 + 42 / 47 * b3) ^ 2 +
        7 / 9 * (b2 + 3 / 2 * b3) ^ 2 + 71 / 6580 * b3 ^ 2) := by positivity
  linarith

/-! ### the Slobodeckij seminorm -/

/-- `[g]²_{σ,(a,b)} = ∫_a^b∫_a^b |g(x) - g(y)|² / |x - y|^{1+2σ}` -/
noncomputable def Sem (σ : ℝ) (g : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioc a b, ∫⁻ y in Ioc a b, ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ))

lemma Sem_mono (σ : ℝ) (g : ℝ → ℝ) {a b c d : ℝ} (hca : c ≤ a) (hbd : b ≤ d) :
    Sem σ g a b ≤ Sem σ g c d := by
  unfold Sem
  have hs : Ioc a b ⊆ Ioc c d := Ioc_subset_Ioc hca hbd
  refine (setLIntegral_mono' measurableSet_Ioc fun x _ => lintegral_mono_set hs).trans ?_
  exact lintegral_mono_set hs

lemma ci {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b := h.intervalIntegrable_of_Icc hab

/-- `∫_a^b (g x - g y)² dy = (b-a)(g x - m)² + ∫_a^b (g y - m)² dy`, `m` the mean -/
lemma var_identity {g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hg : ContinuousOn g (Icc a b)) (x : ℝ) :
    ∫ y in a..b, (g x - g y) ^ 2 = (b - a) * (g x - (∫ y in a..b, g y) / (b - a)) ^ 2 +
      ∫ y in a..b, (g y - (∫ y in a..b, g y) / (b - a)) ^ 2 := by
  set m := (∫ y in a..b, g y) / (b - a)
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hgi := ci hab.le hg
  have hI : ∫ y in a..b, (g y - m) = 0 := by
    rw [intervalIntegral.integral_sub hgi intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul]
    simp only [m]; field_simp; ring
  have i1 : IntervalIntegrable (fun y => g y - m) volume a b := hgi.sub intervalIntegrable_const
  have i2 : IntervalIntegrable (fun y => (g y - m) ^ 2) volume a b :=
    ci hab.le ((hg.sub continuousOn_const).pow 2)
  calc ∫ y in a..b, (g x - g y) ^ 2
      = ∫ y in a..b, ((g x - m) ^ 2 + (-2 * (g x - m)) * (g y - m) + (g y - m) ^ 2) :=
        intervalIntegral.integral_congr fun y _ => by ring
    _ = _ := by
        rw [intervalIntegral.integral_add (intervalIntegrable_const.add (i1.const_mul _)) i2,
          intervalIntegral.integral_add intervalIntegrable_const (i1.const_mul _),
          intervalIntegral.integral_const_mul, hI, intervalIntegral.integral_const, smul_eq_mul]
        ring

lemma ofReal_int {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h0 : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x in a..b, f x) = ∫⁻ x in Ioc a b, ENNReal.ofReal (f x) := by
  rw [intervalIntegral.integral_of_le hab]
  exact ofReal_integral_eq_lintegral_ofReal
    ((hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self) (ae_of_all _ h0)

/-- **oscillation bound** `∫_a^b (g - m)² ≤ (b-a)^{2σ} [g]²_{σ,(a,b)}` -/
lemma osc_le {σ : ℝ} (hσ : 0 ≤ σ) {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) :
    ENNReal.ofReal (∫ x in a..b, (g x - (∫ y in a..b, g y) / (b - a)) ^ 2) ≤
      ENNReal.ofReal ((b - a) ^ (2 * σ)) * Sem σ g a b := by
  set m := (∫ y in a..b, g y) / (b - a)
  have hba : 0 < b - a := sub_pos.2 hab
  rw [ofReal_int (f := fun x => (g x - m) ^ 2) hab.le ((hg.sub continuousOn_const).pow 2)
    fun x => sq_nonneg _]
  unfold Sem
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
  have hxI : x ∈ Icc a b := Ioc_subset_Icc_self hx
  have hpt : (g x - m) ^ 2 ≤ (b - a)⁻¹ * ∫ y in a..b, (g x - g y) ^ 2 := by
    rw [var_identity hab hg x]
    have : 0 ≤ ∫ y in a..b, (g y - m) ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun y _ => sq_nonneg _
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul]
    have : 0 ≤ (b - a)⁻¹ * ∫ y in a..b, (g y - m) ^ 2 := mul_nonneg (inv_nonneg.2 hba.le) this
    linarith
  have hcy : ContinuousOn (fun y => (g x - g y) ^ 2) (Icc a b) :=
    (continuousOn_const.sub hg).pow 2
  calc ENNReal.ofReal ((g x - m) ^ 2)
      ≤ ENNReal.ofReal ((b - a)⁻¹ * ∫ y in a..b, (g x - g y) ^ 2) := ENNReal.ofReal_le_ofReal hpt
    _ = ENNReal.ofReal (b - a)⁻¹ * ∫⁻ y in Ioc a b, ENNReal.ofReal ((g x - g y) ^ 2) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hba.le), ofReal_int (f := fun y => (g x - g y) ^ 2) hab.le hcy fun y => sq_nonneg _]
    _ ≤ ENNReal.ofReal (b - a)⁻¹ * ∫⁻ y in Ioc a b, ENNReal.ofReal ((b - a) ^ (1 + 2 * σ)) *
          ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ)) := by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        refine setLIntegral_mono' measurableSet_Ioc fun y hy => ?_
        have hyI : y ∈ Icc a b := Ioc_subset_Icc_self hy
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rcases eq_or_ne x y with rfl | hne
        · simp
        · have hd : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hne)
          have hdb : |x - y| ≤ b - a := by
            rw [abs_le]; constructor <;> linarith [hxI.1, hxI.2, hyI.1, hyI.2]
          have hp : |x - y| ^ (1 + 2 * σ) ≤ (b - a) ^ (1 + 2 * σ) :=
            Real.rpow_le_rpow hd.le hdb (by linarith)
          have hp0 : 0 < |x - y| ^ (1 + 2 * σ) := Real.rpow_pos_of_pos hd _
          rw [mul_div_assoc']
          rw [le_div_iff₀ hp0]
          have := mul_le_mul_of_nonneg_left hp (sq_nonneg (g x - g y))
          linarith [mul_comm ((b - a) ^ (1 + 2 * σ)) ((g x - g y) ^ 2)]
    _ = ENNReal.ofReal ((b - a) ^ (2 * σ)) * ∫⁻ y in Ioc a b,
          ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (inv_nonneg.2 hba.le)]
        congr 2
        rw [Real.rpow_add hba, Real.rpow_one, ← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul]

/-- the real form of `osc_le` -/
lemma osc_le' {σ : ℝ} (hσ : 0 ≤ σ) {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hS : Sem σ g a b ≠ ⊤) :
    ∫ x in a..b, (g x - (∫ y in a..b, g y) / (b - a)) ^ 2 ≤
      (b - a) ^ (2 * σ) * (Sem σ g a b).toReal := by
  have h := osc_le hσ hab hg
  have h0 : 0 ≤ ∫ x in a..b, (g x - (∫ y in a..b, g y) / (b - a)) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS) h
  rwa [ENNReal.toReal_ofReal h0, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (sub_pos.2 hab).le _)] at this

/-! ### a Bramble–Hilbert estimate on a subinterval -/

lemma ftc_abs {F F' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (F' x) x) (hc' : ContinuousOn F' (Icc a b)) (h0 : F a = 0)
    {x : ℝ} (hx : x ∈ Icc a b) : |F x| ≤ ∫ y in a..b, |F' y| := by
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hc.mono (Icc_subset_Icc le_rfl hx.2)) (fun t ht => hd t ⟨ht.1, by linarith [ht.2, hx.2]⟩)
    ((ci hab hc').mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hx.2))
  rw [h0, sub_zero] at hft
  rw [← hft]
  refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
  exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
    (Eventually.of_forall fun y => abs_nonneg _) (ci hab hc'.abs)

lemma L1_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∫ y in a..b, |f y| ≤ Real.sqrt ((b - a) * ∫ y in a..b, f y ^ 2) := by
  have h := InverseProblemsLean.Interp.cs_interval (f := fun x => |f x|) (g := fun _ => (1:ℝ)) hab
    (ci hab (hf.abs.mul hf.abs)) intervalIntegrable_const (ci hab (hf.abs.mul continuousOn_const))
  simp only [mul_one, abs_mul_abs_self, intervalIntegral.integral_const, smul_eq_mul] at h
  apply Real.le_sqrt_of_sq_le
  calc (∫ x in a..b, |f x|) ^ 2 ≤ (∫ x in a..b, f x * f x) * (b - a) := h
    _ = _ := by rw [mul_comm]; congr 1; exact intervalIntegral.integral_congr fun x _ => by simp only [sq]

lemma int_two {f u v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ∀ x, f x = u x + v x)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b)) :
    ∫ x in a..b, f x ^ 2 ≤ 2 * (∫ x in a..b, u x ^ 2) + 2 * ∫ x in a..b, v x ^ 2 := by
  have hfc : ContinuousOn f (Icc a b) := by
    have : f = fun x => u x + v x := funext hf
    rw [this]; exact hu.add hv
  have iu : IntervalIntegrable (fun x => 2 * u x ^ 2) volume a b :=
    ci hab (continuousOn_const.mul (hu.pow 2))
  have iv : IntervalIntegrable (fun x => 2 * v x ^ 2) volume a b :=
    ci hab (continuousOn_const.mul (hv.pow 2))
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add iu iv]
  refine intervalIntegral.integral_mono_on hab (ci hab (hfc.pow 2)) (iu.add iv) fun x _ => ?_
  rw [hf]; nlinarith [sq_nonneg (u x - v x)]

lemma int_le_const {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, |f x| ≤ c) : ∫ x in a..b, f x ^ 2 ≤ (b - a) * c ^ 2 := by
  have := intervalIntegral.integral_mono_on hab (ci hab (hf.pow 2)) intervalIntegrable_const
    (fun x hx => (show f x ^ 2 ≤ c ^ 2 by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2))
  rwa [intervalIntegral.integral_const, smul_eq_mul] at this

/-- `C³` data on `[0,1]` -/
structure D3 where
  h0 : ℝ → ℝ
  h1 : ℝ → ℝ
  h2 : ℝ → ℝ
  h3 : ℝ → ℝ
  d0 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt h0 (h1 x) x
  d1 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt h1 (h2 x) x
  d2 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt h2 (h3 x) x
  c0 : ContinuousOn h0 (Icc 0 1)
  c1 : ContinuousOn h1 (Icc 0 1)
  c2 : ContinuousOn h2 (Icc 0 1)
  c3 : ContinuousOn h3 (Icc 0 1)

/-- **local estimate** on `I = [a,b] ⊆ [0,1]`:
`|I|² ‖f'‖²_{L²(I)} ≤ 800 ‖f‖²_{L²(I)} + 802 |I|^{6+2σ} [f⁽³⁾]²_{σ,I}`. -/
theorem local_est (D : D3) {σ : ℝ} (hσ : 0 ≤ σ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hS : Sem σ D.h3 a b ≠ ⊤) :
    (b - a) ^ 2 * ∫ x in a..b, D.h1 x ^ 2 ≤
      800 * (∫ x in a..b, D.h0 x ^ 2) + 802 * (b - a) ^ 6 * ((b - a) ^ (2 * σ) * (Sem σ D.h3 a b).toReal) := by
  set ε := b - a with hεdef
  have hε : 0 < ε := sub_pos.2 hab
  have hIoo : ∀ x ∈ Ioo a b, x ∈ Ioo (0:ℝ) 1 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hIcc : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  set m := (∫ y in a..b, D.h3 y) / ε
  set G := ∫ x in a..b, (D.h3 x - m) ^ 2
  have hG0 : 0 ≤ G := intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
  have hGS : G ≤ ε ^ (2 * σ) * (Sem σ D.h3 a b).toReal := osc_le' hσ hab (D.c3.mono hIcc) hS
  set r2 : ℝ → ℝ := fun x => D.h2 x - D.h2 a - m * (x - a)
  set r1 : ℝ → ℝ := fun x => D.h1 x - D.h1 a - D.h2 a * (x - a) - m * (x - a) ^ 2 / 2
  set r0 : ℝ → ℝ := fun x => D.h0 x - D.h0 a - D.h1 a * (x - a) - D.h2 a * (x - a) ^ 2 / 2 -
    m * (x - a) ^ 3 / 6
  have hl : ∀ x, HasDerivAt (fun x : ℝ => x - a) 1 x := fun x => (hasDerivAt_id x).sub_const a
  have dr2 : ∀ x ∈ Ioo a b, HasDerivAt r2 (D.h3 x - m) x := fun x hx => by
    have := ((D.d2 x (hIoo x hx)).sub_const (D.h2 a)).sub ((hl x).const_mul m)
    exact this.congr_deriv (by ring)
  have dr1 : ∀ x ∈ Ioo a b, HasDerivAt r1 (r2 x) x := fun x hx => by
    have := (((D.d1 x (hIoo x hx)).sub_const (D.h1 a)).sub ((hl x).const_mul (D.h2 a))).sub
      ((((hl x).pow 2).const_mul m).div_const 2)
    refine this.congr_deriv ?_
    simp only [r2]; push_cast; ring
  have dr0 : ∀ x ∈ Ioo a b, HasDerivAt r0 (r1 x) x := fun x hx => by
    have := ((((D.d0 x (hIoo x hx)).sub_const (D.h0 a)).sub ((hl x).const_mul (D.h1 a))).sub
      ((((hl x).pow 2).const_mul (D.h2 a)).div_const 2)).sub ((((hl x).pow 3).const_mul m).div_const 6)
    refine this.congr_deriv ?_
    simp only [r1]; push_cast; ring
  have cpoly : ∀ (n : ℕ) (c : ℝ), ContinuousOn (fun x : ℝ => c * (x - a) ^ n) (Icc a b) :=
    fun n c => Continuous.continuousOn (by fun_prop)
  have cr2 : ContinuousOn r2 (Icc a b) := by
    have := ((D.c2.mono hIcc).sub (continuousOn_const (c := D.h2 a))).sub (cpoly 1 m)
    refine this.congr fun x _ => ?_
    simp only [r2, Pi.sub_apply, pow_one]
  have cr1 : ContinuousOn r1 (Icc a b) := by
    have := (((D.c1.mono hIcc).sub (continuousOn_const (c := D.h1 a))).sub (cpoly 1 (D.h2 a))).sub
      ((cpoly 2 m).div_const 2)
    refine this.congr fun x _ => ?_
    simp only [r1, Pi.sub_apply, pow_one]
  have cr0 : ContinuousOn r0 (Icc a b) := by
    have := ((((D.c0.mono hIcc).sub (continuousOn_const (c := D.h0 a))).sub (cpoly 1 (D.h1 a))).sub
      ((cpoly 2 (D.h2 a)).div_const 2)).sub ((cpoly 3 m).div_const 6)
    refine this.congr fun x _ => ?_
    simp only [r0, Pi.sub_apply, pow_one]
  have c3m : ContinuousOn (fun x => D.h3 x - m) (Icc a b) := (D.c3.mono hIcc).sub continuousOn_const
  set β := Real.sqrt (ε * G)
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have hβ2 : β ^ 2 = ε * G := Real.sq_sqrt (mul_nonneg hε.le hG0)
  have b2 : ∀ x ∈ Icc a b, |r2 x| ≤ β := fun x hx =>
    (ftc_abs hab.le cr2 dr2 c3m (by simp [r2]) hx).trans (L1_le hab.le c3m)
  have b1 : ∀ x ∈ Icc a b, |r1 x| ≤ ε * β := fun x hx => by
    refine (ftc_abs hab.le cr1 dr1 cr2 (by simp [r1]) hx).trans ?_
    have := intervalIntegral.integral_mono_on hab.le (ci hab.le cr2.abs) intervalIntegrable_const b2
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have b0 : ∀ x ∈ Icc a b, |r0 x| ≤ ε * (ε * β) := fun x hx => by
    refine (ftc_abs hab.le cr0 dr0 cr1 (by simp [r0]) hx).trans ?_
    have := intervalIntegral.integral_mono_on hab.le (ci hab.le cr1.abs) intervalIntegrable_const b1
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have I1 : ∫ x in a..b, r1 x ^ 2 ≤ ε ^ 4 * G := by
    have := int_le_const hab.le cr1 b1
    calc _ ≤ ε * (ε * β) ^ 2 := this
      _ = ε ^ 4 * G := by rw [mul_pow, hβ2]; ring
  have I0 : ∫ x in a..b, r0 x ^ 2 ≤ ε ^ 6 * G := by
    have := int_le_const hab.le cr0 b0
    calc _ ≤ ε * (ε * (ε * β)) ^ 2 := this
      _ = ε ^ 6 * G := by rw [mul_pow, mul_pow, hβ2]; ring
  -- the cubic part
  set p1 : ℝ → ℝ := fun x => D.h1 a + 2 * (D.h2 a / 2) * (x - a) + 3 * (m / 6) * (x - a) ^ 2
  set p0 : ℝ → ℝ := fun x => D.h0 a + D.h1 a * (x - a) + D.h2 a / 2 * (x - a) ^ 2 + m / 6 * (x - a) ^ 3
  have cp1 : ContinuousOn p1 (Icc a b) := (by fun_prop : Continuous p1).continuousOn
  have cp0 : ContinuousOn p0 (Icc a b) := (by fun_prop : Continuous p0).continuousOn
  have hM := markov a ε (D.h0 a) (D.h1 a) (D.h2 a / 2) (m / 6) hε.le
  rw [hεdef, add_sub_cancel] at hM
  have J1 : ∫ x in a..b, D.h1 x ^ 2 ≤ 2 * (∫ x in a..b, p1 x ^ 2) + 2 * ∫ x in a..b, r1 x ^ 2 :=
    int_two hab.le (fun x => by simp only [p1, r1]; ring) cp1 cr1
  have J0 : ∫ x in a..b, p0 x ^ 2 ≤ 2 * (∫ x in a..b, D.h0 x ^ 2) + 2 * ∫ x in a..b, (-r0 x) ^ 2 :=
    int_two hab.le (fun x => by simp only [p0, r0]; ring) (D.c0.mono hIcc) cr0.neg
  have hneg : ∫ x in a..b, (-r0 x) ^ 2 = ∫ x in a..b, r0 x ^ 2 :=
    intervalIntegral.integral_congr fun x _ => by simp only [neg_sq]
  rw [hneg] at J0
  have hε2 : 0 ≤ ε ^ 2 := sq_nonneg _
  have K1 := mul_le_mul_of_nonneg_left J1 hε2
  have K2 := mul_le_mul_of_nonneg_left I1 hε2
  have K3 := mul_le_mul_of_nonneg_left hGS (pow_nonneg hε.le 6)
  have e6 : ε ^ 2 * (ε ^ 4 * G) = ε ^ 6 * G := by ring
  have hM' : ε ^ 2 * ∫ x in a..b, p1 x ^ 2 ≤ 200 * ∫ x in a..b, p0 x ^ 2 := hM
  nlinarith

/-! ### summing over a partition -/

lemma Ioc_sum (F : ℝ → ℝ≥0∞) (N : ℕ) (hN : 0 < N) : ∀ n : ℕ,
    ∑ k ∈ Finset.range n, ∫⁻ x in Ioc ((k:ℝ) / N) (((k:ℝ) + 1) / N), F x =
      ∫⁻ x in Ioc 0 ((n:ℝ) / N), F x
  | 0 => by simp
  | n + 1 => by
    have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN
    rw [Finset.sum_range_succ, Ioc_sum F N hN n, ← lintegral_union measurableSet_Ioc
      (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc (by positivity)
      (div_le_div_of_nonneg_right (by linarith) hN'.le)]
    push_cast; rfl

lemma Sem_sum_le (σ : ℝ) (g : ℝ → ℝ) (N : ℕ) (hN : 0 < N) :
    ∑ k ∈ Finset.range N, Sem σ g ((k:ℝ) / N) (((k:ℝ) + 1) / N) ≤ Sem σ g 0 1 := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN
  set F : ℝ → ℝ≥0∞ := fun x =>
    ∫⁻ y in Ioc (0:ℝ) 1, ENNReal.ofReal ((g x - g y) ^ 2 / |x - y| ^ (1 + 2 * σ))
  have h1 : ∀ k ∈ Finset.range N, Sem σ g ((k:ℝ) / N) (((k:ℝ) + 1) / N) ≤
      ∫⁻ x in Ioc ((k:ℝ) / N) (((k:ℝ) + 1) / N), F x := by
    intro k hk
    have hk' : (k:ℝ) + 1 ≤ N := by
      have := Finset.mem_range.1 hk; exact_mod_cast this
    unfold Sem
    refine setLIntegral_mono' measurableSet_Ioc fun x _ => lintegral_mono_set ?_
    apply Ioc_subset_Ioc (by positivity)
    rw [div_le_one hN']; exact hk'
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Ioc_sum F N hN N, div_self hN'.ne']
  exact le_rfl

set_option maxHeartbeats 1000000 in
/-- for every `N ≥ 1`: `‖f'‖² ≤ 800 N² ‖f‖² + 802 N^{-(4+2σ)} [f⁽³⁾]²_σ` -/
theorem interp_N (D : D3) {σ : ℝ} (hσ : 0 ≤ σ) (hS : Sem σ D.h3 0 1 ≠ ⊤) (N : ℕ) (hN : 0 < N) :
    ∫ x in (0:ℝ)..1, D.h1 x ^ 2 ≤ 800 * (N:ℝ) ^ 2 * (∫ x in (0:ℝ)..1, D.h0 x ^ 2) +
      802 * (N:ℝ) ^ (-(4 + 2 * σ)) * (Sem σ D.h3 0 1).toReal := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN
  set ε : ℝ := (N:ℝ)⁻¹
  have hε : 0 < ε := inv_pos.2 hN'
  set a : ℕ → ℝ := fun k => (k:ℝ) / N
  have ha1 : ∀ k : ℕ, a (k + 1) = ((k:ℝ) + 1) / N := fun k => by simp [a]
  have hlen : ∀ k : ℕ, ((k:ℝ) + 1) / N - (k:ℝ) / N = ε := fun k => by
    simp only [ε]; field_simp; ring
  have hfin : ∀ k ∈ Finset.range N, Sem σ D.h3 ((k:ℝ) / N) (((k:ℝ) + 1) / N) ≠ ⊤ := by
    intro k hk
    have hk' : (k:ℝ) + 1 ≤ N := by
      have := Finset.mem_range.1 hk; exact_mod_cast this
    refine ne_top_of_le_ne_top hS (Sem_mono _ _ (by positivity) ?_)
    rw [div_le_one hN']; exact hk'
  -- local estimates
  have hloc : ∀ k ∈ Finset.range N, ∫ x in a k..a (k + 1), D.h1 x ^ 2 ≤
      800 * (N:ℝ) ^ 2 * (∫ x in a k..a (k + 1), D.h0 x ^ 2) +
        802 * (N:ℝ) ^ (-(4 + 2 * σ)) * (Sem σ D.h3 ((k:ℝ) / N) (((k:ℝ) + 1) / N)).toReal := by
    intro k hk
    have hk' : (k:ℝ) + 1 ≤ N := by
      have := Finset.mem_range.1 hk; exact_mod_cast this
    have h := local_est D hσ (a := (k:ℝ) / N) (b := ((k:ℝ) + 1) / N) (by positivity)
      (div_lt_div_of_pos_right (by linarith) hN') (by rw [div_le_one hN']; exact hk') (hfin k hk)
    rw [hlen] at h
    rw [ha1]
    simp only [a]
    set S := (Sem σ D.h3 ((k:ℝ) / N) (((k:ℝ) + 1) / N)).toReal
    have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
    have hNe : (N:ℝ) ^ 2 * ε ^ 2 = 1 := by simp only [ε]; field_simp
    have hpow : (N:ℝ) ^ 2 * (ε ^ 6 * ε ^ (2 * σ)) = (N:ℝ) ^ (-(4 + 2 * σ)) := by
      simp only [ε]
      rw [Real.inv_rpow hN'.le, Real.rpow_neg hN'.le, Real.rpow_add hN',
        show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      have : (0:ℝ) < (N:ℝ) ^ (2 * σ) := Real.rpow_pos_of_pos hN' _
      field_simp
    have := mul_le_mul_of_nonneg_left h (sq_nonneg (N:ℝ))
    calc ∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, D.h1 x ^ 2
        = (N:ℝ) ^ 2 * (ε ^ 2 * ∫ x in (k:ℝ) / N..((k:ℝ) + 1) / N, D.h1 x ^ 2) := by
          rw [← mul_assoc, hNe, one_mul]
      _ ≤ _ := this
      _ = _ := by rw [← hpow]; ring
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 1) → ∀ k < N, IntervalIntegrable f volume (a k) (a (k + 1)) := by
    intro f hf k hk
    have hk' : (k:ℝ) + 1 ≤ N := by exact_mod_cast hk
    apply ContinuousOn.intervalIntegrable
    refine hf.mono ?_
    rw [ha1, uIcc_of_le (div_le_div_of_nonneg_right (by linarith) hN'.le)]
    exact Icc_subset_Icc (by positivity) (by rw [div_le_one hN']; exact hk')
  have s1 := intervalIntegral.sum_integral_adjacent_intervals (ii (f := fun x => D.h1 x ^ 2) (D.c1.pow 2))
  have s0 := intervalIntegral.sum_integral_adjacent_intervals (ii (f := fun x => D.h0 x ^ 2) (D.c0.pow 2))
  have a0 : a 0 = 0 := by simp [a]
  have aN : a N = 1 := by simp [a, hN'.ne']
  rw [a0, aN] at s1 s0
  rw [← s1, ← s0, Finset.mul_sum]
  have hsumS : ∑ k ∈ Finset.range N, (Sem σ D.h3 ((k:ℝ) / N) (((k:ℝ) + 1) / N)).toReal ≤
      (Sem σ D.h3 0 1).toReal := by
    rw [← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono hS (Sem_sum_le σ D.h3 N hN)
  have hc : 0 ≤ 802 * (N:ℝ) ^ (-(4 + 2 * σ)) := by positivity
  calc ∑ k ∈ Finset.range N, ∫ x in a k..a (k + 1), D.h1 x ^ 2
      ≤ ∑ k ∈ Finset.range N, (800 * (N:ℝ) ^ 2 * (∫ x in a k..a (k + 1), D.h0 x ^ 2) +
        802 * (N:ℝ) ^ (-(4 + 2 * σ)) * (Sem σ D.h3 ((k:ℝ) / N) (((k:ℝ) + 1) / N)).toReal) :=
        Finset.sum_le_sum hloc
    _ = ∑ k ∈ Finset.range N, 800 * (N:ℝ) ^ 2 * (∫ x in a k..a (k + 1), D.h0 x ^ 2) +
        802 * (N:ℝ) ^ (-(4 + 2 * σ)) *
          ∑ k ∈ Finset.range N, (Sem σ D.h3 ((k:ℝ) / N) (((k:ℝ) + 1) / N)).toReal := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by gcongr

/-- optimisation over `N` -/
lemma opt {X A B p : ℝ} (hp : 0 < p) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : ∀ N : ℕ, 0 < N → X ≤ 800 * (N:ℝ) ^ 2 * A + 802 * (N:ℝ) ^ (-p) * B) :
    X ≤ 4002 * A ^ (1 - 2 / (p + 2)) * (A + B) ^ (2 / (p + 2)) := by
  set θ := 2 / (p + 2) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  have hR0 : 0 ≤ 4002 * A ^ (1 - θ) * (A + B) ^ θ := by positivity
  rcases le_or_gt B A with hBA | hAB
  · have h1 := hX 1 one_pos
    simp only [Nat.cast_one, one_pow, Real.one_rpow, mul_one] at h1
    have hsplit : A = A ^ (1 - θ) * A ^ θ := by
      rw [← Real.rpow_add' hA (by norm_num)]; norm_num
    have : A ^ θ ≤ (A + B) ^ θ := Real.rpow_le_rpow hA (by linarith) hθ0.le
    have : A ^ (1 - θ) * A ^ θ ≤ A ^ (1 - θ) * (A + B) ^ θ :=
      mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hA _)
    nlinarith
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · -- `A = 0`: let `N → ∞`
    subst hA0
    have ht : Tendsto (fun N : ℕ => 802 * (N:ℝ) ^ (-p) * B) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop).const_mul 802 |>.mul_const B
      simpa using this
    have : X ≤ 0 := ge_of_tendsto ht (eventually_atTop.2 ⟨1, fun N hN => by
      have := hX N hN; simpa using this⟩)
    linarith
  -- `0 < A < B`
  set u := (B / A) ^ (θ / 2)
  have hBA1 : 1 ≤ B / A := by rw [le_div_iff₀ hApos]; linarith
  have hu1 : 1 ≤ u := Real.one_le_rpow hBA1 (by positivity)
  set N := ⌈u⌉₊
  have hNu : u ≤ N := Nat.le_ceil u
  have hNpos : 0 < N := Nat.cast_pos.1 (lt_of_lt_of_le (by linarith) hNu)
  have hN2 : (N:ℝ) ≤ 2 * u := by
    have := Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ u); linarith
  have hu2 : u ^ 2 = (B / A) ^ θ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hup : u ^ (-p) = (B / A) ^ (-(1 - θ)) := by
    rw [← Real.rpow_mul (by positivity)]; congr 1; rw [hθ]; field_simp; ring
  have hNp : (N:ℝ) ^ (-p) ≤ u ^ (-p) := Real.rpow_le_rpow_of_nonpos (by linarith) hNu (by linarith)
  have hAθ : 0 < A ^ θ := Real.rpow_pos_of_pos hApos _
  have hBθ : 0 < B ^ (1 - θ) := Real.rpow_pos_of_pos (by linarith) _
  have k1 : (B / A) ^ θ * A = A ^ (1 - θ) * B ^ θ := by
    rw [Real.div_rpow hB hA]
    have hs : A ^ (1 - θ) * A ^ θ = A := by rw [← Real.rpow_add' hA (by norm_num)]; norm_num
    rw [div_mul_eq_mul_div, div_eq_iff hAθ.ne']
    calc B ^ θ * A = B ^ θ * (A ^ (1 - θ) * A ^ θ) := by rw [hs]
      _ = _ := by ring
  have k2 : (B / A) ^ (-(1 - θ)) * B = A ^ (1 - θ) * B ^ θ := by
    rw [Real.rpow_neg (div_nonneg hB hA), Real.div_rpow hB hA, inv_div]
    have hs : B ^ (1 - θ) * B ^ θ = B := by rw [← Real.rpow_add' hB (by norm_num)]; norm_num
    rw [div_mul_eq_mul_div, div_eq_iff hBθ.ne']
    calc A ^ (1 - θ) * B = A ^ (1 - θ) * (B ^ (1 - θ) * B ^ θ) := by rw [hs]
      _ = _ := by ring
  have hX' := hX N hNpos
  have e1 : 800 * (N:ℝ) ^ 2 * A ≤ 3200 * ((B / A) ^ θ * A) := by
    rw [← hu2]
    have : (N:ℝ) ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN2 2
    nlinarith
  have e2 : 802 * (N:ℝ) ^ (-p) * B ≤ 802 * ((B / A) ^ (-(1 - θ)) * B) := by
    rw [← hup]; nlinarith
  have hfin : A ^ (1 - θ) * B ^ θ ≤ A ^ (1 - θ) * (A + B) ^ θ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB (by linarith) hθ0.le) (Real.rpow_nonneg hA _)
  rw [k1] at e1; rw [k2] at e2
  nlinarith

/-- **fractional Gagliardo–Nirenberg inequality**, `s = 3 + σ`:
`‖f'‖²_{L²} ≤ 4002 ‖f‖^{2(1-1/s)}_{L²} (‖f‖²_{L²} + [f⁽³⁾]²_σ)^{1/s}`. -/
theorem interp_frac (D : D3) {σ : ℝ} (hσ : 0 ≤ σ) (hS : Sem σ D.h3 0 1 ≠ ⊤) :
    ∫ x in (0:ℝ)..1, D.h1 x ^ 2 ≤ 4002 * (∫ x in (0:ℝ)..1, D.h0 x ^ 2) ^ (1 - 1 / (3 + σ)) *
      ((∫ x in (0:ℝ)..1, D.h0 x ^ 2) + (Sem σ D.h3 0 1).toReal) ^ (1 / (3 + σ)) := by
  have h := opt (p := 4 + 2 * σ) (by linarith)
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _) ENNReal.toReal_nonneg
    (interp_N D hσ hS)
  have e : 2 / (4 + 2 * σ + 2) = 1 / (3 + σ) := by field_simp; ring
  rwa [e] at h

/-! ### the embedding `H^σ ↪ C⁰` for `σ > 1/2` (Garsia–Rodemich–Rumsey) -/

/-- one halving step: the means over `[c', c'+h] ⊆ [c, c+2h]` differ by
`≤ √(2 (2h)^{2σ-1} [g]²_σ)` -/
lemma halve {σ : ℝ} (hσ : 0 ≤ σ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {c c' h : ℝ}
    (hh : 0 < h) (hc : 0 ≤ c) (hcc : c ≤ c') (hc2 : c' + h ≤ c + 2 * h) (h1 : c + 2 * h ≤ 1)
    (hS : Sem σ g 0 1 ≠ ⊤) :
    |(∫ y in c'..c' + h, g y) / h - (∫ y in c..c + 2 * h, g y) / (2 * h)| ≤
      Real.sqrt (2 * (2 * h) ^ (2 * σ - 1) * (Sem σ g 0 1).toReal) := by
  set m := (∫ y in c..c + 2 * h, g y) / (2 * h)
  set S := (Sem σ g 0 1).toReal
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hsub : Icc c (c + 2 * h) ⊆ Icc 0 1 := Icc_subset_Icc hc h1
  have hsub' : Icc c' (c' + h) ⊆ Icc 0 1 := Icc_subset_Icc (by linarith) (by linarith)
  have hgi' : IntervalIntegrable g volume c' (c' + h) := ci (by linarith) (hg.mono hsub')
  have e : (∫ y in c'..c' + h, g y) / h - m = (∫ y in c'..c' + h, (g y - m)) / h := by
    rw [intervalIntegral.integral_sub hgi' intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul, add_sub_cancel_left]
    field_simp
  -- the oscillation over `[c, c+2h]`
  have hosc := osc_le' hσ (a := c) (b := c + 2 * h) (by linarith) (hg.mono hsub)
    (ne_top_of_le_ne_top hS (Sem_mono _ _ hc h1))
  rw [add_sub_cancel_left] at hosc
  have hSm : (Sem σ g c (c + 2 * h)).toReal ≤ S := ENNReal.toReal_mono hS (Sem_mono _ _ hc h1)
  set T := ∫ x in c..c + 2 * h, (g x - m) ^ 2
  have hT : T ≤ (2 * h) ^ (2 * σ) * S :=
    hosc.trans (mul_le_mul_of_nonneg_left hSm (Real.rpow_nonneg (by linarith) _))
  have hmono : ∫ x in c'..c' + h, (g x - m) ^ 2 ≤ T :=
    intervalIntegral.integral_mono_interval hcc (by linarith) hc2
      (Eventually.of_forall fun _ => sq_nonneg _)
      (ci (by linarith) ((hg.mono hsub).sub continuousOn_const |>.pow 2))
  have hcs : |∫ y in c'..c' + h, (g y - m)| ≤ Real.sqrt (h * ∫ x in c'..c' + h, (g x - m) ^ 2) := by
    have := L1_le (a := c') (b := c' + h) (f := fun y => g y - m) (by linarith)
      ((hg.mono hsub').sub continuousOn_const)
    rw [add_sub_cancel_left] at this
    exact (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans this
  rw [e, abs_div, abs_of_pos hh]
  apply Real.le_sqrt_of_sq_le
  have h2 : (|∫ y in c'..c' + h, (g y - m)|) ^ 2 ≤ h * ((2 * h) ^ (2 * σ) * S) := by
    calc _ ≤ (Real.sqrt (h * ∫ x in c'..c' + h, (g x - m) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = h * ∫ x in c'..c' + h, (g x - m) ^ 2 := Real.sq_sqrt (mul_nonneg hh.le
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono.trans hT) hh.le
  have hr : (2 * h) ^ (2 * σ) = (2 * h) ^ (2 * σ - 1) * (2 * h) := by
    rw [Real.rpow_sub_one (by positivity)]; field_simp
  rw [div_pow, div_le_iff₀ (by positivity)]
  calc _ ≤ h * ((2 * h) ^ (2 * σ) * S) := h2
    _ = _ := by rw [hr]; ring

/-- the dyadic intervals `[c_k, c_k + 2^{-k}] ∋ x` -/
noncomputable def cseq (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if x ≤ cseq x k + (1/2:ℝ) ^ (k + 1) then cseq x k else cseq x k + (1/2:ℝ) ^ (k + 1)

lemma cseq_spec {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ∀ k : ℕ,
    0 ≤ cseq x k ∧ cseq x k ≤ x ∧ x ≤ cseq x k + (1/2:ℝ) ^ k ∧ cseq x k + (1/2:ℝ) ^ k ≤ 1
  | 0 => by simp [cseq]; exact hx
  | k + 1 => by
    obtain ⟨h0, h1, h2, h3⟩ := cseq_spec hx k
    have hp : (1/2:ℝ) ^ k = 2 * (1/2:ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    have hq : 0 < (1/2:ℝ) ^ (k + 1) := by positivity
    simp only [cseq]
    split_ifs with h
    · exact ⟨h0, h1, h, by linarith⟩
    · push_neg at h; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma cseq_step (x : ℝ) (k : ℕ) :
    cseq x k ≤ cseq x (k + 1) ∧ cseq x (k + 1) + (1/2:ℝ) ^ (k + 1) ≤ cseq x k + 2 * (1/2:ℝ) ^ (k + 1) := by
  have hq : 0 < (1/2:ℝ) ^ (k + 1) := by positivity
  simp only [cseq]
  split_ifs <;> constructor <;> linarith

/-- **Sobolev embedding** `H^σ(0,1) ↪ C[0,1]`, `σ > 1/2`:
`|g(x)| ≤ ‖g‖_{L²} + √2 (1 - 2^{-(σ-1/2)})⁻¹ [g]_σ`. -/
theorem sup_frac {σ : ℝ} (hσ : 1/2 < σ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hS : Sem σ g 0 1 ≠ ⊤) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |g x| ≤ Real.sqrt (∫ y in (0:ℝ)..1, g y ^ 2) +
      Real.sqrt 2 / (1 - (1/2:ℝ) ^ (σ - 1/2)) * Real.sqrt (Sem σ g 0 1).toReal := by
  set S := (Sem σ g 0 1).toReal
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  set r : ℝ := (1/2:ℝ) ^ (σ - 1/2)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  set c := cseq x
  set avg : ℕ → ℝ := fun k => (∫ y in c k..c k + (1/2:ℝ) ^ k, g y) / (1/2:ℝ) ^ k
  -- one step
  have hstep : ∀ k : ℕ, |avg (k + 1) - avg k| ≤ Real.sqrt 2 * r ^ k * Real.sqrt S := by
    intro k
    obtain ⟨h0, -, -, h3⟩ := cseq_spec hx k
    obtain ⟨s1, s2⟩ := cseq_step x k
    have hp : (1/2:ℝ) ^ k = 2 * (1/2:ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    have h := halve (by linarith) hg (c := c k) (c' := c (k + 1)) (h := (1/2:ℝ) ^ (k + 1))
      (by positivity) h0 s1 s2 (by rw [← hp]; exact h3) hS
    rw [← hp] at h
    refine h.trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    congr 2
    have : ((1/2:ℝ) ^ k) ^ (2 * σ - 1) = (r ^ k) ^ 2 := by
      simp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [this, Real.sqrt_sq (pow_nonneg hr0 k)]
  -- telescoping
  have htel : ∀ n : ℕ, |avg n| ≤ |avg 0| + Real.sqrt 2 * Real.sqrt S * ∑ k ∈ Finset.range n, r ^ k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := hstep n
      have := abs_sub_abs_le_abs_sub (avg (n + 1)) (avg n)
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg S]
  have hgeo : ∀ n : ℕ, ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
    intro n
    rw [geom_sum_eq hr1.ne n]
    have : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
      rw [← neg_sub 1 (r ^ n), ← neg_sub 1 r, neg_div_neg_eq]
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) (by linarith)
  have h0 : |avg 0| ≤ Real.sqrt (∫ y in (0:ℝ)..1, g y ^ 2) := by
    simp only [avg, c, cseq, pow_zero, div_one, zero_add]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    have := L1_le zero_le_one hg
    simpa using this
  have hbound : ∀ n : ℕ, |avg n| ≤ Real.sqrt (∫ y in (0:ℝ)..1, g y ^ 2) +
      Real.sqrt 2 / (1 - r) * Real.sqrt S := by
    intro n
    have h1 := htel n
    have h2 := mul_le_mul_of_nonneg_left (hgeo n)
      (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg S))
    have : Real.sqrt 2 * Real.sqrt S * (1 / (1 - r)) = Real.sqrt 2 / (1 - r) * Real.sqrt S := by ring
    linarith
  -- convergence of the means
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1 (hg x hx) ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨c0, c1, c2, c3⟩ := cseq_spec hx n
  set h := (1/2:ℝ) ^ n
  have hh : 0 < h := by positivity
  have hclose : |avg n - g x| ≤ ε := by
    have hgi : IntervalIntegrable g volume (c n) (c n + h) :=
      ci (by linarith) (hg.mono (Icc_subset_Icc c0 c3))
    have e : avg n - g x = (∫ y in c n..c n + h, (g y - g x)) / h := by
      simp only [avg]
      rw [intervalIntegral.integral_sub hgi intervalIntegrable_const, intervalIntegral.integral_const,
        smul_eq_mul, add_sub_cancel_left]
      field_simp
      simp only [h]; ring
    rw [e, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := c n) (b := c n + h)
      (f := fun y => g y - g x) (C := ε) (fun y hy => by
        rw [uIoc_of_le (by linarith)] at hy
        have hyI : y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hd : dist y x < δ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
        have := hcont hyI hd
        rw [Real.dist_eq] at this
        exact this.le)
    rw [add_sub_cancel_left, abs_of_pos hh, Real.norm_eq_abs] at this
    linarith
  have := hbound n
  have := abs_sub_abs_le_abs_sub (g x) (avg n)
  rw [abs_sub_comm] at this
  linarith

end InverseProblemsLean.InterpFrac
