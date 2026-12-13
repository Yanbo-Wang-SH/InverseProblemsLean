import InverseProblemsLean.FIO.Prim

/-!
# Duhamel's formula for `c'' + λc = r`

For `λ > 0`, `ω = √λ` and `c` twice differentiable on `(−T, T)` with `c'' + λc = r`, `r` continuous:
`c(τ) = c(0) cos ωτ + c'(0) sin ωτ / ω + ∫₀^τ sin(ω(τ−s))/ω · r(s) ds` (`duhamel`).
(Proof: `g = c cos ωτ − c' sin ωτ/ω`, `h = ω c sin ωτ + c' cos ωτ` have `g' = −r sin ωτ/ω`,
`h' = r cos ωτ`, and `c = g cos ωτ + h sin ωτ/ω`.)
-/

open Set Filter Topology Complex Real intervalIntegral

namespace InverseProblemsLean.FIO

theorem duhamel {T lam : ℝ} (hl : 0 < lam) {c c' r : ℝ → ℂ}
    (hc : ∀ τ ∈ Ioo (-T) T, HasDerivAt c (c' τ) τ)
    (hc' : ∀ τ ∈ Ioo (-T) T, HasDerivAt c' (r τ - (lam : ℂ) * c τ) τ)
    (hr : ContinuousOn r (Ioo (-T) T)) {τ : ℝ} (hτ : τ ∈ Ioo (-T) T) :
    c τ = c 0 * Real.cos (√lam * τ) + c' 0 * (Real.sin (√lam * τ) / √lam) +
      ∫ s in (0 : ℝ)..τ, (Real.sin (√lam * (τ - s)) / √lam : ℝ) * r s := by
  set ω := √lam with hω
  have hω0 : 0 < ω := Real.sqrt_pos.2 hl
  have hω2 : (ω : ℂ) ^ 2 = lam := by
    rw [hω]; exact_mod_cast Real.sq_sqrt hl.le
  have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω0.ne'
  have hT : 0 ∈ Ioo (-T) T := ⟨by linarith [hτ.1, hτ.2], by linarith [hτ.1, hτ.2]⟩
  have hsub : uIcc 0 τ ⊆ Ioo (-T) T := (ordConnected_Ioo).uIcc_subset hT hτ
  -- the trigonometric functions
  have hcos : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((Real.cos (ω * s) : ℝ) : ℂ))
      (((-(Real.sin (ω * s)) * ω : ℝ)) : ℂ) s := fun s => by
    have := ((hasDerivAt_id s).const_mul ω).cos
    simpa using (this.ofReal_comp)
  have hsin : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((Real.sin (ω * s) : ℝ) : ℂ))
      (((Real.cos (ω * s)) * ω : ℝ) : ℂ) s := fun s => by
    have := ((hasDerivAt_id s).const_mul ω).sin
    simpa using (this.ofReal_comp)
  set g : ℝ → ℂ := fun s => c s * Real.cos (ω * s) - c' s * (Real.sin (ω * s) / ω : ℝ) with hg
  set h : ℝ → ℂ := fun s => (ω : ℂ) * c s * Real.sin (ω * s) + c' s * Real.cos (ω * s) with hh
  have hgd : ∀ s ∈ Ioo (-T) T, HasDerivAt g (-(r s * (Real.sin (ω * s) / ω : ℝ))) s := by
    intro s hs
    have h1 := (hc s hs).mul (hcos s)
    have h2 := (hc' s hs).mul ((hsin s).div_const (ω : ℂ))
    convert h1.sub h2 using 1
    · funext x; simp [hg]
    · push_cast [Complex.ofReal_sin, Complex.ofReal_cos]
      field_simp
      linear_combination (c s * Complex.sin (ω * s)) * hω2
  have hhd : ∀ s ∈ Ioo (-T) T, HasDerivAt h (r s * Real.cos (ω * s)) s := by
    intro s hs
    have h1 := ((hc s hs).const_mul (ω : ℂ)).mul (hsin s)
    have h2 := (hc' s hs).mul (hcos s)
    convert h1.add h2 using 1
    push_cast [Complex.ofReal_sin, Complex.ofReal_cos]
    linear_combination (-(c s) * Complex.cos (ω * s)) * hω2
  have hcont1 : ContinuousOn (fun s => -(r s * (Real.sin (ω * s) / ω : ℝ))) (uIcc 0 τ) :=
    ((hr.mono hsub).mul (by fun_prop)).neg
  have hcont2 : ContinuousOn (fun s => r s * Real.cos (ω * s)) (uIcc 0 τ) :=
    (hr.mono hsub).mul (by fun_prop)
  have hG := integral_eq_sub_of_hasDerivAt (fun s hs => hgd s (hsub hs)) (hcont1.intervalIntegrable)
  have hH := integral_eq_sub_of_hasDerivAt (fun s hs => hhd s (hsub hs)) (hcont2.intervalIntegrable)
  have hrec : c τ = g τ * Real.cos (ω * τ) + h τ * (Real.sin (ω * τ) / ω : ℝ) := by
    simp only [hg, hh]
    push_cast [Complex.ofReal_sin, Complex.ofReal_cos]
    field_simp
    have hc2 := Complex.sin_sq_add_cos_sq ((ω : ℂ) * τ)
    linear_combination (-(c τ) * ω) * hc2
  have hg0 : g 0 = c 0 := by simp [hg]
  have hh0 : h 0 = c' 0 := by simp [hh]
  have hgt : g τ = c 0 - ∫ s in (0 : ℝ)..τ, r s * (Real.sin (ω * s) / ω : ℝ) := by
    have := hG; rw [intervalIntegral.integral_neg] at this; rw [← hg0]; linear_combination -this
  have hht : h τ = c' 0 + ∫ s in (0 : ℝ)..τ, r s * Real.cos (ω * s) := by
    rw [← hh0]; linear_combination -hH
  rw [hrec, hgt, hht]
  have hint : (∫ s in (0 : ℝ)..τ, (Real.sin (ω * (τ - s)) / ω : ℝ) * r s) =
      (Real.sin (ω * τ) / ω : ℝ) * (∫ s in (0 : ℝ)..τ, r s * Real.cos (ω * s)) -
      (Real.cos (ω * τ) : ℂ) * ∫ s in (0 : ℝ)..τ, r s * (Real.sin (ω * s) / ω : ℝ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub]
    · congr 1; funext s
      rw [mul_sub, Real.sin_sub]
      push_cast; ring
    · exact (hcont2.intervalIntegrable).const_mul _
    · exact ((hcont1.neg.congr fun s _ => by simp).intervalIntegrable).const_mul _
  rw [hint]
  push_cast
  ring

end InverseProblemsLean.FIO
