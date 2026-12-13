import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# A Krawczyk-type existence and uniqueness theorem in a parallelogram

Coordinates `s ∈ ℝ²`, points `P s = c + V s`, box `|s_q| ≤ r_q`. The map is `f = m + e`, where the
derivatives of `m` along the directions `V e_q` lie in given intervals and `e` is Lipschitz in the
original coordinates. If the Krawczyk inequality holds, `f ∘ P` has exactly one zero in the box.
-/

open Set Metric

namespace InverseProblemsLean.Cert.Kr

/-- mean value theorem with an interval enclosure of the derivative -/
lemma mvt_mem {φ φ' : ℝ → ℝ} {lo hi Δ : ℝ} (hd : ∀ t ∈ uIcc 0 Δ, HasDerivAt φ (φ' t) t)
    (hb : ∀ t ∈ uIcc 0 Δ, lo ≤ φ' t ∧ φ' t ≤ hi) : ∃ d, lo ≤ d ∧ d ≤ hi ∧ φ Δ - φ 0 = d * Δ := by
  rcases lt_trichotomy Δ 0 with h | h | h
  · have hsub : Icc Δ 0 ⊆ uIcc 0 Δ := by rw [uIcc_of_ge h.le]
    have hc : ContinuousOn φ (Icc Δ 0) := fun t ht =>
      (hd t (hsub ht)).continuousAt.continuousWithinAt
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope φ φ' h hc
      (fun t ht => hd t (hsub (Ioo_subset_Icc_self ht)))
    have hb' := hb t (hsub (Ioo_subset_Icc_self ht))
    refine ⟨φ' t, hb'.1, hb'.2, ?_⟩
    rw [he]; field_simp; ring_nf
  · subst h
    have := hb 0 (by simp)
    exact ⟨lo, le_rfl, this.1.trans this.2, by simp⟩
  · have hsub : Icc 0 Δ ⊆ uIcc 0 Δ := by rw [uIcc_of_le h.le]
    have hc : ContinuousOn φ (Icc 0 Δ) := fun t ht =>
      (hd t (hsub ht)).continuousAt.continuousWithinAt
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope φ φ' h hc
      (fun t ht => hd t (hsub (Ioo_subset_Icc_self ht)))
    have hb' := hb t (hsub (Ioo_subset_Icc_self ht))
    refine ⟨φ' t, hb'.1, hb'.2, ?_⟩
    rw [he]; field_simp; ring_nf

/-- the data of a Krawczyk test -/
structure Setup where
  ca : ℝ
  cx : ℝ
  v : Fin 2 → Fin 2 → ℝ
  r : Fin 2 → ℝ

namespace Setup
variable (K : Setup)

/-- the point with coordinates `s` -/
def P (s : Fin 2 → ℝ) : ℝ × ℝ :=
  (K.ca + (K.v 0 0 * s 0 + K.v 0 1 * s 1), K.cx + (K.v 1 0 * s 0 + K.v 1 1 * s 1))

def box (s : Fin 2 → ℝ) : Prop := ∀ q, |s q| ≤ K.r q

end Setup

/-- move coordinate `q` by `t` -/
def sh (s : Fin 2 → ℝ) (q : Fin 2) (t : ℝ) : Fin 2 → ℝ := Function.update s q (s q + t)

lemma sh_sh (s : Fin 2 → ℝ) (q : Fin 2) (t u : ℝ) : sh (sh s q t) q u = sh s q (t + u) := by
  unfold sh; funext j; by_cases h : j = q
  · subst h; simp; ring
  · simp [h]

lemma sh_zero (s : Fin 2 → ℝ) (q : Fin 2) : sh s q 0 = s := by unfold sh; simp

variable (K : Setup) (m e : Fin 2 → ℝ × ℝ → ℝ) (D : Fin 2 → Fin 2 → (Fin 2 → ℝ) → ℝ)
  (Jlo Jhi : Fin 2 → Fin 2 → ℝ) (βa βx : ℝ) (y : Fin 2 → Fin 2 → ℝ) (Mb : Fin 2 → Fin 2 → ℝ)
  (Fb : Fin 2 → ℝ)

/-- the hypotheses -/
structure Hyp : Prop where
  r_pos : ∀ q, 0 < K.r q
  deriv : ∀ i q s, K.box s → HasDerivAt (fun t => m i (K.P (sh s q t))) (D i q s) 0
  dbound : ∀ i q s, K.box s → Jlo i q ≤ D i q s ∧ D i q s ≤ Jhi i q
  lip : ∀ i s s', K.box s → K.box s' →
    |e i (K.P s) - e i (K.P s')| ≤ βa * |(K.P s).1 - (K.P s').1| + βx * |(K.P s).2 - (K.P s').2|
  βa_nn : 0 ≤ βa
  βx_nn : 0 ≤ βx
  mbound : ∀ i q (J0 J1 : ℝ), Jlo 0 q ≤ J0 → J0 ≤ Jhi 0 q → Jlo 1 q ≤ J1 → J1 ≤ Jhi 1 q →
    |(if i = q then 1 else 0) - (y i 0 * J0 + y i 1 * J1)| ≤ Mb i q
  fbound : ∀ i, |y i 0 * (m 0 (K.P 0) + e 0 (K.P 0)) + y i 1 * (m 1 (K.P 0) + e 1 (K.P 0))| ≤ Fb i
  kraw : ∀ i, Fb i + ∑ q, (Mb i q + (|y i 0| + |y i 1|) * (βa * |K.v 0 q| + βx * |K.v 1 q|)) * K.r q
    < K.r i
  det : y 0 0 * y 1 1 - y 0 1 * y 1 0 ≠ 0

variable {K m e D Jlo Jhi βa βx y Mb Fb}

lemma box_sh {s : Fin 2 → ℝ} (hs : K.box s) {q : Fin 2} {t : ℝ} (ht : |s q + t| ≤ K.r q) :
    K.box (sh s q t) := by
  intro j; unfold sh
  by_cases h : j = q
  · subst h; simpa using ht
  · simp [h, hs j]

/-- one step of the staircase -/
lemma step (h : Hyp K m e D Jlo Jhi βa βx y Mb Fb) (i q : Fin 2) {s : Fin 2 → ℝ} (hs : K.box s)
    {Δ : ℝ} (hΔ : K.box (sh s q Δ)) :
    ∃ d, Jlo i q ≤ d ∧ d ≤ Jhi i q ∧ m i (K.P (sh s q Δ)) - m i (K.P s) = d * Δ := by
  have hseg : ∀ t ∈ uIcc 0 Δ, K.box (sh s q t) := by
    intro t ht
    apply box_sh hs
    have h1 := abs_le.1 (hs q); have h2 := hΔ q
    simp only [sh, Function.update_self] at h2
    have h2 := abs_le.1 h2
    rw [abs_le]
    rcases le_total 0 Δ with hd | hd
    · rw [uIcc_of_le hd] at ht
      constructor <;> linarith [ht.1, ht.2]
    · rw [uIcc_of_ge hd] at ht
      constructor <;> linarith [ht.1, ht.2]
  have := mvt_mem (φ := fun t => m i (K.P (sh s q t)))
    (φ' := fun t => D i q (sh s q t)) (lo := Jlo i q) (hi := Jhi i q) (Δ := Δ)
    (fun t ht => by
      have hd := h.deriv i q _ (hseg t ht)
      simp only [sh_sh] at hd
      have hd' : HasDerivAt (fun u => m i (K.P (sh s q (t + u)))) (D i q (sh s q t)) (t - t) := by
        rw [sub_self]; exact hd
      have := HasDerivAt.comp_sub_const t t hd'
      simpa using this)
    (fun t ht => h.dbound i q _ (hseg t ht))
  obtain ⟨d, h1, h2, h3⟩ := this
  exact ⟨d, h1, h2, by simpa [sh_zero] using h3⟩


/-- the Newton-type map -/
noncomputable def Nmap (K : Setup) (m e : Fin 2 → ℝ × ℝ → ℝ) (y : Fin 2 → Fin 2 → ℝ)
    (s : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => s i - (y i 0 * (m 0 (K.P s) + e 0 (K.P s)) + y i 1 * (m 1 (K.P s) + e 1 (K.P s)))

/-- the contraction constants -/
noncomputable def Cc (K : Setup) (βa βx : ℝ) (y : Fin 2 → Fin 2 → ℝ) (Mb : Fin 2 → Fin 2 → ℝ)
    (i q : Fin 2) : ℝ :=
  Mb i q + (|y i 0| + |y i 1|) * (βa * |K.v 0 q| + βx * |K.v 1 q|)

lemma P_fst (s : Fin 2 → ℝ) (s' : Fin 2 → ℝ) :
    |(K.P s).1 - (K.P s').1| ≤ |K.v 0 0| * |s 0 - s' 0| + |K.v 0 1| * |s 1 - s' 1| := by
  simp only [Setup.P]
  rw [← abs_mul, ← abs_mul]
  calc _ = |K.v 0 0 * (s 0 - s' 0) + K.v 0 1 * (s 1 - s' 1)| := by ring_nf
    _ ≤ _ := abs_add_le _ _

lemma P_snd (s : Fin 2 → ℝ) (s' : Fin 2 → ℝ) :
    |(K.P s).2 - (K.P s').2| ≤ |K.v 1 0| * |s 0 - s' 0| + |K.v 1 1| * |s 1 - s' 1| := by
  simp only [Setup.P]
  rw [← abs_mul, ← abs_mul]
  calc _ = |K.v 1 0 * (s 0 - s' 0) + K.v 1 1 * (s 1 - s' 1)| := by ring_nf
    _ ≤ _ := abs_add_le _ _

/-- the contraction estimate -/
lemma contr (h : Hyp K m e D Jlo Jhi βa βx y Mb Fb) {s s' : Fin 2 → ℝ} (hs : K.box s)
    (hs' : K.box s') (i : Fin 2) :
    |Nmap K m e y s i - Nmap K m e y s' i| ≤
      Cc K βa βx y Mb i 0 * |s 0 - s' 0| + Cc K βa βx y Mb i 1 * |s 1 - s' 1| := by
  -- the staircase `s → s₁ → s'`
  set s1 := sh s 0 (s' 0 - s 0) with hs1
  have hs1b : K.box s1 := by
    apply box_sh hs; simpa using hs' 0
  have hs1' : sh s1 1 (s' 1 - s 1) = s' := by
    funext j; fin_cases j <;> simp [hs1, sh, Function.update_apply]
  have hs'b : K.box (sh s1 1 (s' 1 - s 1)) := by rw [hs1']; exact hs'
  have hs1b' : K.box (sh s 0 (s' 0 - s 0)) := hs1b
  obtain ⟨d00, a00, b00, e00⟩ := step h 0 0 hs hs1b'
  obtain ⟨d10, a10, b10, e10⟩ := step h 1 0 hs hs1b'
  obtain ⟨d01, a01, b01, e01⟩ := step h 0 1 hs1b hs'b
  obtain ⟨d11, a11, b11, e11⟩ := step h 1 1 hs1b hs'b
  rw [hs1'] at e01 e11
  -- the two linear parts
  have hm0 := h.mbound i 0 d00 d10 a00 b00 a10 b10
  have hm1 := h.mbound i 1 d01 d11 a01 b01 a11 b11
  have he0 := h.lip 0 s s' hs hs'
  have he1 := h.lip 1 s s' hs hs'
  have hP1 := P_fst (K := K) s s'
  have hP2 := P_snd (K := K) s s'
  set Δ0 := s' 0 - s 0
  set Δ1 := s' 1 - s 1
  have key : Nmap K m e y s i - Nmap K m e y s' i =
      -(((if i = 0 then 1 else 0) - (y i 0 * d00 + y i 1 * d10)) * Δ0) -
        (((if i = 1 then 1 else 0) - (y i 0 * d01 + y i 1 * d11)) * Δ1) -
      (y i 0 * (e 0 (K.P s) - e 0 (K.P s')) + y i 1 * (e 1 (K.P s) - e 1 (K.P s'))) := by
    have hm0' : m 0 (K.P s') - m 0 (K.P s) = d00 * Δ0 + d01 * Δ1 := by linarith
    have hm1' : m 1 (K.P s') - m 1 (K.P s) = d10 * Δ0 + d11 * Δ1 := by linarith
    unfold Nmap
    fin_cases i <;> simp <;> simp only [Δ0, Δ1] at * <;> linear_combination
      (y _ 0) * hm0' + (y _ 1) * hm1'
  rw [key]
  have hΔ0 : |Δ0| = |s 0 - s' 0| := abs_sub_comm _ _
  have hΔ1 : |Δ1| = |s 1 - s' 1| := abs_sub_comm _ _
  set E := βa * (|K.v 0 0| * |s 0 - s' 0| + |K.v 0 1| * |s 1 - s' 1|) +
    βx * (|K.v 1 0| * |s 0 - s' 0| + |K.v 1 1| * |s 1 - s' 1|) with hE
  have hβa := h.βa_nn; have hβx := h.βx_nn
  have hE0 : |e 0 (K.P s) - e 0 (K.P s')| ≤ E :=
    he0.trans (add_le_add (mul_le_mul_of_nonneg_left hP1 hβa) (mul_le_mul_of_nonneg_left hP2 hβx))
  have hE1 : |e 1 (K.P s) - e 1 (K.P s')| ≤ E :=
    he1.trans (add_le_add (mul_le_mul_of_nonneg_left hP1 hβa) (mul_le_mul_of_nonneg_left hP2 hβx))
  have t1 : |y i 0 * (e 0 (K.P s) - e 0 (K.P s')) + y i 1 * (e 1 (K.P s) - e 1 (K.P s'))| ≤
      (|y i 0| + |y i 1|) * E := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hE0 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hE1 (abs_nonneg _))
  have t0 : |((if i = 0 then 1 else 0) - (y i 0 * d00 + y i 1 * d10)) * Δ0| ≤ Mb i 0 * |s 0 - s' 0| := by
    rw [abs_mul, hΔ0]; exact mul_le_mul_of_nonneg_right hm0 (abs_nonneg _)
  have t2 : |((if i = 1 then 1 else 0) - (y i 0 * d01 + y i 1 * d11)) * Δ1| ≤ Mb i 1 * |s 1 - s' 1| := by
    rw [abs_mul, hΔ1]; exact mul_le_mul_of_nonneg_right hm1 (abs_nonneg _)
  have tri : ∀ a b c : ℝ, |-a - b - c| ≤ |a| + |b| + |c| := by
    intro a b c
    calc |-a - b - c| = |(-a) + (-b) + (-c)| := by ring_nf
      _ ≤ |-a| + |-b| + |-c| := abs_add_three _ _ _
      _ = _ := by simp
  refine (tri _ _ _).trans ?_
  unfold Cc
  nlinarith [t0, t1, t2]


/-- scaling `u ↦ r u` -/
def sc (K : Setup) (u : Fin 2 → ℝ) : Fin 2 → ℝ := fun q => K.r q * u q

/-- the rescaled Newton map -/
noncomputable def Tmap (K : Setup) (m e : Fin 2 → ℝ × ℝ → ℝ) (y : Fin 2 → Fin 2 → ℝ)
    (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => Nmap K m e y (sc K u) i / K.r i

lemma box_sc (h : Hyp K m e D Jlo Jhi βa βx y Mb Fb) {u : Fin 2 → ℝ} (hu : ‖u‖ ≤ 1) :
    K.box (sc K u) := by
  intro q; unfold sc
  rw [abs_mul, abs_of_pos (h.r_pos q)]
  have : |u q| ≤ 1 := (norm_le_pi_norm u q).trans hu
  nlinarith [h.r_pos q, abs_nonneg (u q)]

lemma Mb_nn (h : Hyp K m e D Jlo Jhi βa βx y Mb Fb) (i q : Fin 2) : 0 ≤ Mb i q := by
  have hb0 : K.box 0 := fun q => by simp [(h.r_pos q).le]
  have h0 := h.dbound 0 q 0 hb0
  have h1 := h.dbound 1 q 0 hb0
  exact (abs_nonneg _).trans (h.mbound i q _ _ h0.1 h0.2 h1.1 h1.2)

lemma Cc_nn (h : Hyp K m e D Jlo Jhi βa βx y Mb Fb) (i q : Fin 2) : 0 ≤ Cc K βa βx y Mb i q := by
  unfold Cc
  have := Mb_nn h i q
  have := h.βa_nn; have := h.βx_nn
  positivity

lemma Fb_nn (h : Hyp K m e D Jlo Jhi βa βx y Mb Fb) (i : Fin 2) : 0 ≤ Fb i :=
  (abs_nonneg _).trans (h.fbound i)

/-- the contraction ratio of row `i` -/
noncomputable def kap (K : Setup) (βa βx : ℝ) (y : Fin 2 → Fin 2 → ℝ) (Mb : Fin 2 → Fin 2 → ℝ)
    (i : Fin 2) : ℝ :=
  (Cc K βa βx y Mb i 0 * K.r 0 + Cc K βa βx y Mb i 1 * K.r 1) / K.r i

lemma kap_lt (h : Hyp K m e D Jlo Jhi βa βx y Mb Fb) (i : Fin 2) :
    Fb i + (Cc K βa βx y Mb i 0 * K.r 0 + Cc K βa βx y Mb i 1 * K.r 1) < K.r i := by
  have := h.kraw i
  simp only [Fin.sum_univ_two] at this
  unfold Cc; linarith

lemma T_lip (h : Hyp K m e D Jlo Jhi βa βx y Mb Fb) {u u' : Fin 2 → ℝ} (hu : ‖u‖ ≤ 1)
    (hu' : ‖u'‖ ≤ 1) (i : Fin 2) :
    |Tmap K m e y u i - Tmap K m e y u' i| ≤ kap K βa βx y Mb i * ‖u - u'‖ := by
  have hc := contr h (box_sc h hu) (box_sc h hu') i
  have hri := h.r_pos i
  unfold Tmap kap
  rw [← sub_div, abs_div, abs_of_pos hri, div_le_iff₀ hri]
  have e0 : |sc K u 0 - sc K u' 0| = K.r 0 * |u 0 - u' 0| := by
    unfold sc; rw [← mul_sub, abs_mul, abs_of_pos (h.r_pos 0)]
  have e1 : |sc K u 1 - sc K u' 1| = K.r 1 * |u 1 - u' 1| := by
    unfold sc; rw [← mul_sub, abs_mul, abs_of_pos (h.r_pos 1)]
  rw [e0, e1] at hc
  have n0 : |u 0 - u' 0| ≤ ‖u - u'‖ := by
    have := norm_le_pi_norm (u - u') 0; simpa using this
  have n1 : |u 1 - u' 1| ≤ ‖u - u'‖ := by
    have := norm_le_pi_norm (u - u') 1; simpa using this
  have c0 := Cc_nn h i 0; have c1 := Cc_nn h i 1
  have r0 := h.r_pos 0; have r1 := h.r_pos 1
  calc _ ≤ _ := hc
    _ ≤ Cc K βa βx y Mb i 0 * (K.r 0 * ‖u - u'‖) + Cc K βa βx y Mb i 1 * (K.r 1 * ‖u - u'‖) := by
        gcongr
    _ = _ := by field_simp

lemma T_maps (h : Hyp K m e D Jlo Jhi βa βx y Mb Fb) {u : Fin 2 → ℝ} (hu : ‖u‖ ≤ 1) (i : Fin 2) :
    |Tmap K m e y u i| < 1 := by
  have hb0 : K.box 0 := fun q => by simp [(h.r_pos q).le]
  have hc := contr h (box_sc h hu) hb0 i
  have hN0 : |Nmap K m e y 0 i| ≤ Fb i := by
    unfold Nmap; rw [abs_sub_comm]; simpa using h.fbound i
  have hri := h.r_pos i
  unfold Tmap
  rw [abs_div, abs_of_pos hri, div_lt_one hri]
  have e0 : |sc K u 0 - (0 : Fin 2 → ℝ) 0| ≤ K.r 0 := by
    unfold sc; simp only [Pi.zero_apply, sub_zero]; rw [abs_mul, abs_of_pos (h.r_pos 0)]
    have : |u 0| ≤ 1 := (norm_le_pi_norm u 0).trans hu
    nlinarith [h.r_pos 0, abs_nonneg (u 0)]
  have e1 : |sc K u 1 - (0 : Fin 2 → ℝ) 1| ≤ K.r 1 := by
    unfold sc; simp only [Pi.zero_apply, sub_zero]; rw [abs_mul, abs_of_pos (h.r_pos 1)]
    have : |u 1| ≤ 1 := (norm_le_pi_norm u 1).trans hu
    nlinarith [h.r_pos 1, abs_nonneg (u 1)]
  have c0 := Cc_nn h i 0; have c1 := Cc_nn h i 1
  have hk := kap_lt h i
  calc |Nmap K m e y (sc K u) i| ≤ |Nmap K m e y (sc K u) i - Nmap K m e y 0 i| + |Nmap K m e y 0 i| := by
        have := abs_add_le (Nmap K m e y (sc K u) i - Nmap K m e y 0 i) (Nmap K m e y 0 i)
        simpa using this
    _ ≤ (Cc K βa βx y Mb i 0 * K.r 0 + Cc K βa βx y Mb i 1 * K.r 1) + Fb i := by
        refine add_le_add (hc.trans ?_) hN0
        exact add_le_add (mul_le_mul_of_nonneg_left e0 c0) (mul_le_mul_of_nonneg_left e1 c1)
    _ < K.r i := by linarith


lemma kap_lt_one (h : Hyp K m e D Jlo Jhi βa βx y Mb Fb) (i : Fin 2) : kap K βa βx y Mb i < 1 := by
  have := kap_lt h i; have := Fb_nn h i; have hri := h.r_pos i
  unfold kap; rw [div_lt_one hri]; linarith

lemma kap_nn (h : Hyp K m e D Jlo Jhi βa βx y Mb Fb) (i : Fin 2) : 0 ≤ kap K βa βx y Mb i := by
  unfold kap
  have := Cc_nn h i 0; have := Cc_nn h i 1; have := h.r_pos 0; have := h.r_pos 1; have := h.r_pos i
  positivity

lemma Y_inj (h : Hyp K m e D Jlo Jhi βa βx y Mb Fb) {a b : ℝ} (h0 : y 0 0 * a + y 0 1 * b = 0)
    (h1 : y 1 0 * a + y 1 1 * b = 0) : a = 0 ∧ b = 0 := by
  have hd := h.det
  constructor
  · have : (y 0 0 * y 1 1 - y 0 1 * y 1 0) * a = 0 := by linear_combination y 1 1 * h0 - y 0 1 * h1
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hd
    · exact h'
  · have : (y 0 0 * y 1 1 - y 0 1 * y 1 0) * b = 0 := by linear_combination y 0 0 * h1 - y 1 0 * h0
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hd
    · exact h'

/-- **The Krawczyk theorem.** -/
theorem krawczyk (h : Hyp K m e D Jlo Jhi βa βx y Mb Fb) :
    ∃ s, K.box s ∧ (∀ j, m j (K.P s) + e j (K.P s) = 0) ∧
      ∀ s', K.box s' → (∀ j, m j (K.P s') + e j (K.P s') = 0) → s' = s := by
  set κ := max (kap K βa βx y Mb 0) (kap K βa βx y Mb 1) with hκ
  have hκ1 : κ < 1 := max_lt (kap_lt_one h 0) (kap_lt_one h 1)
  have hκ0 : 0 ≤ κ := le_max_of_le_left (kap_nn h 0)
  have kle : ∀ i, kap K βa βx y Mb i ≤ κ := by
    intro i; fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  set B := closedBall (0 : Fin 2 → ℝ) 1
  have hB : ∀ u ∈ B, ‖u‖ ≤ 1 := fun u hu => by simpa [B, mem_closedBall_zero_iff] using hu
  have hlip : ∀ u ∈ B, ∀ u' ∈ B, dist (Tmap K m e y u) (Tmap K m e y u') ≤ κ * dist u u' := by
    intro u hu u' hu'
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq, dist_eq_norm]
    exact (T_lip h (hB u hu) (hB u' hu') i).trans
      (mul_le_mul_of_nonneg_right (kle i) (norm_nonneg _))
  have hmaps : MapsTo (Tmap K m e y) B B := by
    intro u hu
    simp only [B, mem_closedBall_zero_iff]
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Real.norm_eq_abs]; exact (T_maps h (hB u hu) i).le
  have hcomp : IsComplete B := isClosed_closedBall.isComplete
  set κ' : NNReal := ⟨κ, hκ0⟩
  have hcon : ContractingWith κ' (hmaps.restrict (Tmap K m e y) B B) := by
    refine ⟨by exact_mod_cast hκ1, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    exact hlip a.1 a.2 b.1 b.2
  have h0B : (0 : Fin 2 → ℝ) ∈ B := by simp [B]
  obtain ⟨u, huB, hfix, -⟩ := hcon.exists_fixedPoint' hcomp hmaps h0B (edist_ne_top _ _)
  -- a fixed point of `T` gives a zero
  have zero_of_fix : ∀ v, ‖v‖ ≤ 1 → Tmap K m e y v = v →
      ∀ j, m j (K.P (sc K v)) + e j (K.P (sc K v)) = 0 := by
    intro v hv hfv
    have hN : ∀ i, y i 0 * (m 0 (K.P (sc K v)) + e 0 (K.P (sc K v))) +
        y i 1 * (m 1 (K.P (sc K v)) + e 1 (K.P (sc K v))) = 0 := by
      intro i
      have := congrFun hfv i
      unfold Tmap Nmap at this
      have hri := h.r_pos i
      rw [div_eq_iff hri.ne'] at this
      have hsci : sc K v i = K.r i * v i := rfl
      rw [hsci] at this; linarith [mul_comm (K.r i) (v i)]
    obtain ⟨a, b⟩ := Y_inj h (hN 0) (hN 1)
    intro j; fin_cases j
    · exact a
    · exact b
  refine ⟨sc K u, box_sc h (hB u huB), zero_of_fix u (hB u huB) hfix, ?_⟩
  intro s' hs' hz'
  -- `s' / r` is a fixed point
  set v : Fin 2 → ℝ := fun q => s' q / K.r q
  have hsv : sc K v = s' := by
    funext q; unfold sc; simp only [v]; field_simp [(h.r_pos q).ne']
  have hv : ‖v‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro q
    rw [Real.norm_eq_abs]; simp only [v]
    rw [abs_div, abs_of_pos (h.r_pos q), div_le_one (h.r_pos q)]; exact hs' q
  have hfv : Tmap K m e y v = v := by
    funext i; unfold Tmap Nmap; rw [hsv, hz' 0, hz' 1]; simp [v]
  have hvB : v ∈ B := by simp [B, hv]
  have hd := hlip v hvB u huB
  have hfu : Tmap K m e y u = u := hfix
  rw [hfv, hfu] at hd
  have : dist v u = 0 := by
    have hd0 := dist_nonneg (x := v) (y := u)
    nlinarith
  rw [dist_eq_zero] at this
  rw [← hsv, this]

end InverseProblemsLean.Cert.Kr
