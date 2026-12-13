import InverseProblemsLean.Cert.Krawczyk

/-!
# The Krawczyk test also gives an invertible Jacobian at the zero

Under the hypotheses `Kr.Hyp`, if `F = m + e` has partial derivatives `M i q` along the columns of
`V` at a point of the box, then `det M ≠ 0`: the derivative of `e` along column `q` is bounded by
the Lipschitz constant `βa|v₀q| + βx|v₁q|`, so `|I − Y M|` has weighted row sums `< 1`.
-/

open Set Filter Topology

namespace InverseProblemsLean.Cert.Kr

/-- a derivative is bounded by a one-sided Lipschitz constant at the point -/
lemma abs_deriv_le {f : ℝ → ℝ} {f' L r : ℝ} (hf : HasDerivAt f f' 0) (hr : 0 < r)
    (hL : (∀ t, 0 < t → t ≤ r → |f t - f 0| ≤ L * |t|) ∨
      (∀ t, t < 0 → -r ≤ t → |f t - f 0| ≤ L * |t|)) : |f'| ≤ L := by
  rcases hL with hL | hL
  · have h := hf.tendsto_slope_zero_right
    have h2 := (continuous_abs.tendsto _).comp h
    refine le_of_tendsto h2 ?_
    have : Ioc (0:ℝ) r ∈ 𝓝[>] (0:ℝ) := Ioc_mem_nhdsGT hr
    filter_upwards [this] with t ht
    simp only [Function.comp_apply, zero_add, smul_eq_mul, abs_mul, abs_inv]
    have hb := hL t ht.1 ht.2
    have hta : 0 < |t| := abs_pos.2 ht.1.ne'
    rw [inv_mul_le_iff₀ hta]; linarith [mul_comm L |t|]
  · have h := hf.tendsto_slope_zero_left
    have h2 := (continuous_abs.tendsto _).comp h
    refine le_of_tendsto h2 ?_
    have : Ico (-r) (0:ℝ) ∈ 𝓝[<] (0:ℝ) := Ico_mem_nhdsLT (by linarith)
    filter_upwards [this] with t ht
    simp only [Function.comp_apply, zero_add, smul_eq_mul, abs_mul, abs_inv]
    have hb := hL t ht.2 ht.1
    have hta : 0 < |t| := abs_pos.2 ht.2.ne
    rw [inv_mul_le_iff₀ hta]; linarith [mul_comm L |t|]

variable {K : Setup} {m e : Fin 2 → ℝ × ℝ → ℝ} {D : Fin 2 → Fin 2 → (Fin 2 → ℝ) → ℝ}
  {Jlo Jhi : Fin 2 → Fin 2 → ℝ} {βa βx : ℝ} {y : Fin 2 → Fin 2 → ℝ} {Mb : Fin 2 → Fin 2 → ℝ}
  {Fb : Fin 2 → ℝ}

lemma P_sh' (s : Fin 2 → ℝ) (q : Fin 2) (t : ℝ) :
    K.P (sh s q t) = ((K.P s).1 + t * K.v 0 q, (K.P s).2 + t * K.v 1 q) := by
  unfold sh Setup.P
  fin_cases q <;> simp [Function.update_apply] <;> constructor <;> ring

/-- the derivative of the remainder along a column is bounded by its Lipschitz constant -/
lemma e_deriv_le (h : Hyp K m e D Jlo Jhi βa βx y Mb Fb) {s : Fin 2 → ℝ} (hs : K.box s)
    (i q : Fin 2) {E : ℝ} (hE : HasDerivAt (fun t => e i (K.P (sh s q t))) E 0) :
    |E| ≤ βa * |K.v 0 q| + βx * |K.v 1 q| := by
  have hr := h.r_pos q
  have key : ∀ t, |s q + t| ≤ K.r q →
      |e i (K.P (sh s q t)) - e i (K.P (sh s q 0))| ≤ (βa * |K.v 0 q| + βx * |K.v 1 q|) * |t| := by
    intro t ht
    have hb := h.lip i (sh s q t) s (box_sh hs ht) hs
    rw [sh_zero, P_sh']
    rw [P_sh'] at hb
    simp only [add_sub_cancel_left, abs_mul] at hb
    calc _ ≤ _ := hb
      _ = _ := by ring
  have hs' := abs_le.1 (hs q)
  refine abs_deriv_le hE hr ?_
  rcases le_or_gt (s q) 0 with hsq | hsq
  · left; intro t ht htr
    exact key t (abs_le.2 ⟨by linarith, by linarith⟩)
  · right; intro t ht htr
    exact key t (abs_le.2 ⟨by linarith, by linarith⟩)

/-- **The Jacobian at a point of the Krawczyk box is invertible.** -/
theorem jac_ne (h : Hyp K m e D Jlo Jhi βa βx y Mb Fb) {s : Fin 2 → ℝ} (hs : K.box s)
    (M : Fin 2 → Fin 2 → ℝ)
    (hM : ∀ i q, HasDerivAt (fun t => m i (K.P (sh s q t)) + e i (K.P (sh s q t))) (M i q) 0) :
    M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
  set L : Fin 2 → ℝ := fun q => βa * |K.v 0 q| + βx * |K.v 1 q| with hLd
  have hE : ∀ i q, |M i q - D i q s| ≤ L q := by
    intro i q
    refine e_deriv_le h hs i q ?_
    have := (hM i q).sub (h.deriv i q s hs)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp
  -- `A = I - Y M` has small weighted rows
  set A : Fin 2 → Fin 2 → ℝ := fun i q =>
    (if i = q then 1 else 0) - (y i 0 * M 0 q + y i 1 * M 1 q) with hAd
  have hA : ∀ i q, |A i q| ≤ Mb i q + (|y i 0| + |y i 1|) * L q := by
    intro i q
    have h1 := h.mbound i q (D 0 q s) (D 1 q s) (h.dbound 0 q s hs).1 (h.dbound 0 q s hs).2
      (h.dbound 1 q s hs).1 (h.dbound 1 q s hs).2
    have e0 := hE 0 q
    have e1 := hE 1 q
    have h2 : |y i 0 * (M 0 q - D 0 q s) + y i 1 * (M 1 q - D 1 q s)| ≤
        (|y i 0| + |y i 1|) * L q := by
      calc _ ≤ |y i 0 * (M 0 q - D 0 q s)| + |y i 1 * (M 1 q - D 1 q s)| := abs_add_le _ _
        _ = |y i 0| * |M 0 q - D 0 q s| + |y i 1| * |M 1 q - D 1 q s| := by
          rw [abs_mul, abs_mul]
        _ ≤ |y i 0| * L q + |y i 1| * L q := by gcongr
        _ = _ := by ring
    calc |A i q| = |((if i = q then 1 else 0) - (y i 0 * D 0 q s + y i 1 * D 1 q s)) -
          (y i 0 * (M 0 q - D 0 q s) + y i 1 * (M 1 q - D 1 q s))| := by
          simp only [hAd]; congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := add_le_add h1 h2
  have hrow : ∀ i, |A i 0| * K.r 0 + |A i 1| * K.r 1 < K.r i := by
    intro i
    have hk := h.kraw i
    rw [Fin.sum_univ_two] at hk
    have hF := Fb_nn h i
    have r0 := (h.r_pos 0).le
    have r1 := (h.r_pos 1).le
    have := mul_le_mul_of_nonneg_right (hA i 0) r0
    have := mul_le_mul_of_nonneg_right (hA i 1) r1
    nlinarith
  intro hdet
  -- a kernel vector
  obtain ⟨w0, w1, hw, hk0, hk1⟩ : ∃ w0 w1 : ℝ, (w0 ≠ 0 ∨ w1 ≠ 0) ∧
      M 0 0 * w0 + M 0 1 * w1 = 0 ∧ M 1 0 * w0 + M 1 1 * w1 = 0 := by
    by_cases h0 : M 0 1 = 0 ∧ M 0 0 = 0
    · by_cases h1 : M 1 1 = 0 ∧ M 1 0 = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h0.2], by simp [h1.2]⟩
      · refine ⟨M 1 1, -M 1 0, ?_, ?_, ?_⟩
        · by_contra hc; push_neg at hc; exact h1 ⟨hc.1, by linarith [hc.2]⟩
        · rw [h0.1, h0.2]; ring
        · ring
    · refine ⟨M 0 1, -M 0 0, ?_, ?_, ?_⟩
      · by_contra hc; push_neg at hc; exact h0 ⟨hc.1, by linarith [hc.2]⟩
      · ring
      · linear_combination -hdet
  set w : Fin 2 → ℝ := ![w0, w1]
  have hfix : ∀ i, w i = A i 0 * w 0 + A i 1 * w 1 := by
    intro i
    simp only [hAd, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    fin_cases i
    · simp; linear_combination (y 0 0) * hk0 + (y 0 1) * hk1
    · simp; linear_combination (y 1 0) * hk0 + (y 1 1) * hk1
  have r0 := h.r_pos 0
  have r1 := h.r_pos 1
  set τ := max (|w 0| / K.r 0) (|w 1| / K.r 1) with hτ
  have hle : ∀ q, |w q| ≤ K.r q * τ := by
    intro q; fin_cases q
    · have := le_max_left (|w 0| / K.r 0) (|w 1| / K.r 1)
      rw [div_le_iff₀ r0] at this; simp; linarith
    · have := le_max_right (|w 0| / K.r 0) (|w 1| / K.r 1)
      rw [div_le_iff₀ r1] at this; simp; linarith
  have hτpos : 0 < τ := by
    rcases hw with h0 | h1
    · exact lt_of_lt_of_le (div_pos (abs_pos.2 (by simpa [w] using h0)) r0) (le_max_left _ _)
    · exact lt_of_lt_of_le (div_pos (abs_pos.2 (by simpa [w] using h1)) r1) (le_max_right _ _)
  have hbound : ∀ i, |w i| < K.r i * τ := by
    intro i
    rw [hfix i]
    calc |A i 0 * w 0 + A i 1 * w 1| ≤ |A i 0| * |w 0| + |A i 1| * |w 1| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |A i 0| * (K.r 0 * τ) + |A i 1| * (K.r 1 * τ) := by
          gcongr
          · exact hle 0
          · exact hle 1
      _ = (|A i 0| * K.r 0 + |A i 1| * K.r 1) * τ := by ring
      _ < K.r i * τ := mul_lt_mul_of_pos_right (hrow i) hτpos
  rcases le_total (|w 0| / K.r 0) (|w 1| / K.r 1) with hc | hc
  · have : τ = |w 1| / K.r 1 := max_eq_right hc
    have := hbound 1
    rw [‹τ = _›, mul_div_cancel₀ _ r1.ne'] at this
    exact lt_irrefl _ this
  · have : τ = |w 0| / K.r 0 := max_eq_left hc
    have := hbound 0
    rw [‹τ = _›, mul_div_cancel₀ _ r0.ne'] at this
    exact lt_irrefl _ this

end InverseProblemsLean.Cert.Kr
