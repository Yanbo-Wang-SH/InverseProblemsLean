import InverseProblemsLean.ODE.Flow1
import InverseProblemsLean.ODE.Param

/-!
# Second-order perturbation of a flow in the field and the initial point

`V₀, V₁ : E → E` with derivatives bounded by `L`, `DV₁` `M`-Lipschitz, and
`‖V₁ - V₀‖ ≤ ε`, `‖DV₁ - DV₀‖ ≤ ε`, `‖V₁ - V₀ - W‖ ≤ ε₂`.  For trajectories `f₀` of `V₀` from
`a₀` and `f₁` of `V₁` from `a₁`, the variational solution `J` (`J' = DV₀(f₀) J`, `J 0 = I`) and the
forced linearised solution `ζ` (`ζ' = DV₀(f₀) ζ + W(f₀)`, `ζ 0 = 0`):
`‖f₁ - f₀ - J(a₁ - a₀) - ζ‖ ≤ C (‖a₁ - a₀‖ + ε)² + C' ε₂` on `[0, 1]`, with `C, C'` explicit in `L, M`
(`flow_second_order`).  No differentiability in the field parameter is used.
-/

open Set Filter Topology
open scoped NNReal

namespace InverseProblemsLean.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- the constant of `flow_second_order` -/
noncomputable def secC (L : ℝ≥0) (M : ℝ) : ℝ :=
  (M * Real.exp (2 * (L + 1)) + Real.exp (L + 1)) * gronwallBound 0 L 1 1

/-- the Grönwall factor on `[0, 1]` -/
noncomputable def secG (L : ℝ≥0) : ℝ := gronwallBound 0 L 1 1

theorem flow_second_order {V₀ V₁ W : E → E} {DV₀ DV₁ : E → E →L[ℝ] E} {L : ℝ≥0} {M ε ε₂ : ℝ}
    (hV₀ : ∀ z, HasFDerivAt V₀ (DV₀ z) z) (hDV₀ : ∀ z, ‖DV₀ z‖ ≤ L)
    (hV₁ : ∀ z, HasFDerivAt V₁ (DV₁ z) z) (hDV₁ : ∀ z, ‖DV₁ z‖ ≤ L)
    (hM : 0 ≤ M) (hDV₁l : ∀ z z', ‖DV₁ z - DV₁ z'‖ ≤ M * ‖z - z'‖)
    (hε0 : 0 ≤ ε) (hε : ∀ z, ‖V₁ z - V₀ z‖ ≤ ε) (hDε : ∀ z, ‖DV₁ z - DV₀ z‖ ≤ ε)
    (hε₂ : 0 ≤ ε₂) (hW : ∀ z, ‖V₁ z - V₀ z - W z‖ ≤ ε₂)
    {f₀ f₁ : ℝ → E} (hf₀c : ContinuousOn f₀ (Icc 0 1))
    (hf₀d : ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt f₀ (V₀ (f₀ s)) (Ici s) s)
    (hf₁c : ContinuousOn f₁ (Icc 0 1))
    (hf₁d : ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt f₁ (V₁ (f₁ s)) (Ici s) s)
    {J : ℝ → E →L[ℝ] E} (hJ0 : J 0 = ContinuousLinearMap.id ℝ E) (hJc : ContinuousOn J (Icc 0 1))
    (hJd : ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt J ((DV₀ (f₀ s)).comp (J s)) (Ici s) s)
    {ζ : ℝ → E} (hζ0 : ζ 0 = 0) (hζc : ContinuousOn ζ (Icc 0 1))
    (hζd : ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt ζ (DV₀ (f₀ s) (ζ s) + W (f₀ s)) (Ici s) s) :
    ∀ s ∈ Icc (0:ℝ) 1, ‖f₁ s - f₀ s - J s (f₁ 0 - f₀ 0) - ζ s‖ ≤
      secC L M * (‖f₁ 0 - f₀ 0‖ + ε) ^ 2 + ε₂ * secG L := by
  set d := ‖f₁ 0 - f₀ 0‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  -- first-order closeness of the trajectories
  have hlip : LipschitzWith L V₀ := lip_V hV₀ hDV₀
  have hclose : ∀ s ∈ Icc (0:ℝ) 1, ‖f₁ s - f₀ s‖ ≤ (d + ε) * Real.exp (L + 1) := by
    intro s hs
    have h := flow_param_close hlip (W := V₁) (fun z => by rw [dist_eq_norm]; exact hε z)
      hf₀c hf₀d hf₁c hf₁d s hs
    rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm, mul_one] at h
    exact h
  set y : ℝ → E := fun s => f₁ s - f₀ s - J s (f₁ 0 - f₀ 0) - ζ s with hy
  have hyd : ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt y
      (V₁ (f₁ s) - V₀ (f₀ s) - (DV₀ (f₀ s)).comp (J s) (f₁ 0 - f₀ 0) -
        (DV₀ (f₀ s) (ζ s) + W (f₀ s))) (Ici s) s := by
    intro s hs
    have hJh := (hJd s hs).clm_apply (hasDerivWithinAt_const s _ (f₁ 0 - f₀ 0))
    exact ((((hf₁d s hs).sub (hf₀d s hs)).sub hJh).sub (hζd s hs)).congr_deriv (by simp)
  have hyc : ContinuousOn y (Icc 0 1) :=
    ((hf₁c.sub hf₀c).sub (hJc.clm_apply continuousOn_const)).sub hζc
  have hy0 : ‖y 0‖ ≤ 0 := by simp [hy, hJ0, hζ0]
  set B := (M * Real.exp (2 * (L + 1)) + Real.exp (L + 1)) * (d + ε) ^ 2 + ε₂ with hB
  have hE1 : 1 ≤ Real.exp ((L:ℝ) + 1) := Real.one_le_exp (by positivity)
  have bound : ∀ s ∈ Ico (0:ℝ) 1, ‖V₁ (f₁ s) - V₀ (f₀ s) - (DV₀ (f₀ s)).comp (J s) (f₁ 0 - f₀ 0) -
      (DV₀ (f₀ s) (ζ s) + W (f₀ s))‖ ≤ L * ‖y s‖ + B := by
    intro s hs
    set z₀ := f₀ s
    set z₁ := f₁ s
    have e : V₁ z₁ - V₀ z₀ - (DV₀ z₀).comp (J s) (f₁ 0 - f₀ 0) - (DV₀ z₀ (ζ s) + W z₀) =
        (V₁ z₁ - V₁ z₀ - DV₁ z₀ (z₁ - z₀)) + (DV₁ z₀ - DV₀ z₀) (z₁ - z₀) + DV₀ z₀ (y s) +
          (V₁ z₀ - V₀ z₀ - W z₀) := by
      simp only [hy, ContinuousLinearMap.comp_apply, map_sub, ContinuousLinearMap.sub_apply]
      abel
    rw [e]
    have hcl := hclose s (Ico_subset_Icc_self hs)
    have t1 := taylor_V hV₁ hDV₁ hM hDV₁l z₀ z₁
    have t2 : ‖(DV₁ z₀ - DV₀ z₀) (z₁ - z₀)‖ ≤ ε * ‖z₁ - z₀‖ :=
      ((DV₁ z₀ - DV₀ z₀).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hDε z₀) (norm_nonneg _))
    have t3 : ‖DV₀ z₀ (y s)‖ ≤ L * ‖y s‖ := (DV₀ z₀).le_of_opNorm_le (hDV₀ _) _
    have t4 := hW z₀
    have hsq : ‖z₁ - z₀‖ ^ 2 ≤ (d + ε) ^ 2 * Real.exp (2 * (L + 1)) := by
      have : Real.exp (2 * ((L:ℝ) + 1)) = Real.exp ((L:ℝ) + 1) ^ 2 := by
        rw [← Real.exp_nat_mul]; push_cast; ring_nf
      rw [this, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hcl 2
    have hlin : ε * ‖z₁ - z₀‖ ≤ (d + ε) ^ 2 * Real.exp (L + 1) := by
      calc ε * ‖z₁ - z₀‖ ≤ (d + ε) * ((d + ε) * Real.exp (L + 1)) :=
            mul_le_mul (by linarith) hcl (norm_nonneg _) (by positivity)
        _ = (d + ε) ^ 2 * Real.exp (L + 1) := by ring
    calc ‖(V₁ z₁ - V₁ z₀ - DV₁ z₀ (z₁ - z₀)) + (DV₁ z₀ - DV₀ z₀) (z₁ - z₀) + DV₀ z₀ (y s) +
          (V₁ z₀ - V₀ z₀ - W z₀)‖
        ≤ ‖V₁ z₁ - V₁ z₀ - DV₁ z₀ (z₁ - z₀)‖ + ‖(DV₁ z₀ - DV₀ z₀) (z₁ - z₀)‖ +
            ‖DV₀ z₀ (y s)‖ + ‖V₁ z₀ - V₀ z₀ - W z₀‖ := by
          exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ M * ((d + ε) ^ 2 * Real.exp (2 * (L + 1))) + (d + ε) ^ 2 * Real.exp (L + 1) +
            L * ‖y s‖ + ε₂ := by
          gcongr
          · exact t1.trans (mul_le_mul_of_nonneg_left hsq hM)
          · exact t2.trans hlin
      _ = L * ‖y s‖ + B := by rw [hB]; ring
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := y) (a := 0) (b := 1)
    hyc hyd hy0 bound
  intro s hs
  have h1 := hg s hs
  rw [gronwallBound_zero_mul] at h1
  have hmono : gronwallBound 0 L 1 (s - 0) ≤ gronwallBound 0 L 1 1 := by
    unfold gronwallBound
    split_ifs with hL
    · simp; linarith [hs.2]
    · have hLp : (0:ℝ) < L := lt_of_le_of_ne L.coe_nonneg (Ne.symm hL)
      simp only [zero_mul, zero_add, sub_zero]
      gcongr <;> linarith [hs.2]
  have hBn : 0 ≤ B := by positivity
  calc ‖y s‖ ≤ B * gronwallBound 0 L 1 (s - 0) := h1
    _ ≤ B * gronwallBound 0 L 1 1 := mul_le_mul_of_nonneg_left hmono hBn
    _ = secC L M * (d + ε) ^ 2 + ε₂ * secG L := by rw [hB, secC, secG]; ring

section shooting
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **second-order expansion of the shooting problem**: if both trajectories start at the same
point `y` and reach the same `x` at time `1`, the momentum change `δ = v₁ - v₀` equals
`δ_lin = -B (ζ 1)ₓ` up to `O((‖δ‖ + ε)²)` (`B` a left inverse of `u ↦ (J 1 (0, u))ₓ`), and the
arrival momentum changes by `(J 1 (0, δ_lin))_p + (ζ 1)_p` up to `O((‖δ‖ + ε)²)`. -/
theorem shoot_second_order {V₀ V₁ W : F × F → F × F} {DV₀ DV₁ : F × F → (F × F) →L[ℝ] (F × F)}
    {L : ℝ≥0} {M ε ε₂ : ℝ}
    (hV₀ : ∀ z, HasFDerivAt V₀ (DV₀ z) z) (hDV₀ : ∀ z, ‖DV₀ z‖ ≤ L)
    (hV₁ : ∀ z, HasFDerivAt V₁ (DV₁ z) z) (hDV₁ : ∀ z, ‖DV₁ z‖ ≤ L)
    (hM : 0 ≤ M) (hDV₁l : ∀ z z', ‖DV₁ z - DV₁ z'‖ ≤ M * ‖z - z'‖)
    (hε0 : 0 ≤ ε) (hε : ∀ z, ‖V₁ z - V₀ z‖ ≤ ε) (hDε : ∀ z, ‖DV₁ z - DV₀ z‖ ≤ ε)
    (hε₂ : 0 ≤ ε₂) (hW : ∀ z, ‖V₁ z - V₀ z - W z‖ ≤ ε₂)
    {f₀ f₁ : ℝ → F × F} (hf₀c : ContinuousOn f₀ (Icc 0 1))
    (hf₀d : ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt f₀ (V₀ (f₀ s)) (Ici s) s)
    (hf₁c : ContinuousOn f₁ (Icc 0 1))
    (hf₁d : ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt f₁ (V₁ (f₁ s)) (Ici s) s)
    {J : ℝ → (F × F) →L[ℝ] (F × F)} (hJ0 : J 0 = ContinuousLinearMap.id ℝ _)
    (hJc : ContinuousOn J (Icc 0 1))
    (hJd : ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt J ((DV₀ (f₀ s)).comp (J s)) (Ici s) s)
    {ζ : ℝ → F × F} (hζ0 : ζ 0 = 0) (hζc : ContinuousOn ζ (Icc 0 1))
    (hζd : ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt ζ (DV₀ (f₀ s) (ζ s) + W (f₀ s)) (Ici s) s)
    (hsrc : (f₁ 0).1 = (f₀ 0).1) (hrec : (f₁ 1).1 = (f₀ 1).1)
    {B : F →L[ℝ] F} {Λ : ℝ} (hB : ∀ u, B ((J 1 (0, u)).1) = u) (hBn : ‖B‖ ≤ Λ)
    {LJ : ℝ} (hJn : ‖J 1‖ ≤ LJ) :
    ‖(f₁ 0).2 - (f₀ 0).2 - (-B (ζ 1).1)‖ ≤
        Λ * (secC L M * (‖(f₁ 0).2 - (f₀ 0).2‖ + ε) ^ 2 + ε₂ * secG L) ∧
      ‖(f₁ 1).2 - (f₀ 1).2 - (J 1 (0, -B (ζ 1).1)).2 - (ζ 1).2‖ ≤
        (LJ * Λ + 1) * (secC L M * (‖(f₁ 0).2 - (f₀ 0).2‖ + ε) ^ 2 + ε₂ * secG L) := by
  set δ := (f₁ 0).2 - (f₀ 0).2 with hδ
  have hda : f₁ 0 - f₀ 0 = (0, δ) := Prod.ext (by simp [hsrc]) rfl
  have hR := flow_second_order hV₀ hDV₀ hV₁ hDV₁ hM hDV₁l hε0 hε hDε hε₂ hW hf₀c hf₀d hf₁c hf₁d
    hJ0 hJc hJd hζ0 hζc hζd 1 ⟨zero_le_one, le_rfl⟩
  rw [hda] at hR
  have hnd : ‖((0:F), δ)‖ = ‖δ‖ := by simp [Prod.norm_def]
  rw [hnd] at hR
  set R := f₁ 1 - f₀ 1 - J 1 (0, δ) - ζ 1 with hRdef
  set C := secC L M * (‖δ‖ + ε) ^ 2 + ε₂ * secG L with hC
  have hR1 : ‖R.1‖ ≤ C := (norm_fst_le R).trans hR
  have hR2 : ‖R.2‖ ≤ C := (norm_snd_le R).trans hR
  -- the receiver equation
  have hx : (J 1 (0, δ)).1 = -((ζ 1).1 + R.1) := by
    have h1 : R.1 = (f₁ 1).1 - (f₀ 1).1 - (J 1 (0, δ)).1 - (ζ 1).1 := rfl
    rw [hrec, sub_self, zero_sub] at h1
    rw [h1]; abel
  have hδeq : δ - -B (ζ 1).1 = -B R.1 := by
    have := hB δ
    rw [hx, map_neg, map_add] at this
    rw [← this]; abel
  have hδb : ‖δ - -B (ζ 1).1‖ ≤ Λ * C := by
    rw [hδeq, norm_neg]
    have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hBn
    exact (B.le_opNorm _).trans (mul_le_mul hBn hR1 (norm_nonneg _) hΛ)
  refine ⟨hδb, ?_⟩
  -- the arrival momentum
  have hp : (f₁ 1).2 - (f₀ 1).2 - (J 1 (0, -B (ζ 1).1)).2 - (ζ 1).2 =
      (J 1 (0, δ - -B (ζ 1).1)).2 + R.2 := by
    have e : ((0:F), δ - -B (ζ 1).1) = ((0:F), δ) - ((0:F), -B (ζ 1).1) := by simp
    rw [e, map_sub]
    simp only [hRdef, Prod.snd_sub]
    abel
  rw [hp]
  have h1 : ‖(J 1 (0, δ - -B (ζ 1).1)).2‖ ≤ LJ * (Λ * C) := by
    refine (norm_snd_le _).trans ((J 1).le_opNorm _ |>.trans ?_)
    have : ‖((0:F), δ - -B (ζ 1).1)‖ = ‖δ - -B (ζ 1).1‖ := by simp [Prod.norm_def]
    rw [this]
    exact mul_le_mul hJn hδb (norm_nonneg _) ((norm_nonneg _).trans hJn)
  calc ‖(J 1 (0, δ - -B (ζ 1).1)).2 + R.2‖ ≤ LJ * (Λ * C) + C :=
        (norm_add_le _ _).trans (add_le_add h1 hR2)
    _ = (LJ * Λ + 1) * C := by ring

end shooting

end InverseProblemsLean.ODE
