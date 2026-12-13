import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Finsler's lemma and positivity on constraint sets

For bounded bilinear forms `A, B` on a finite-dimensional real normed space:
* `pos_add_K`: on a compact set, `f > 0` where `g = 0`, `g ≥ 0` ⇒ `f + K g > 0` for some `K`;
* `finsler`: `A x x = 0, x ≠ 0 ⇒ B x x > 0` gives `μ, c > 0` with `B x x − μ A x x ≥ c ‖x‖²`.
The two-plane step is a concavity argument: on the line `x + t y` through a positive and a
negative point of `A`, the quadratic `B − μA` would be concave between the two zeros of `A`.
-/

open Set Filter Topology Metric

namespace InverseProblemsLean.LinAlg

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- compactness: `f > 0` on `{g = 0}`, `g ≥ 0` ⇒ `f + K g > 0` -/
lemma pos_add_K {S : Set V} (hS : IsCompact S) {f g : V → ℝ} (hf : ContinuousOn f S)
    (hg : ContinuousOn g S) (hg0 : ∀ x ∈ S, 0 ≤ g x) (h : ∀ x ∈ S, g x = 0 → 0 < f x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ S, 0 < f x + K * g x := by
  set T := S ∩ f ⁻¹' (Iic 0) with hT
  have hTcl : IsClosed T := hf.preimage_isClosed_of_isClosed hS.isClosed isClosed_Iic
  have hTc : IsCompact T := hS.of_isClosed_subset hTcl inter_subset_left
  rcases T.eq_empty_or_nonempty with hTe | hTn
  · refine ⟨0, le_rfl, fun x hx => ?_⟩
    have : x ∉ T := by rw [hTe]; exact notMem_empty x
    have : 0 < f x := by
      by_contra hc; push_neg at hc; exact this ⟨hx, hc⟩
    simpa using this
  · obtain ⟨x0, hx0, hmin⟩ := hTc.exists_isMinOn hTn (hg.mono inter_subset_left)
    obtain ⟨x1, hx1, hmin1⟩ := hTc.exists_isMinOn hTn (hf.mono inter_subset_left)
    have hδ : 0 < g x0 := by
      rcases (hg0 x0 hx0.1).lt_or_eq with h' | h'
      · exact h'
      · have := h x0 hx0.1 h'.symm
        have := hx0.2; simp only [mem_preimage, mem_Iic] at this; linarith
    have hm : f x1 ≤ 0 := hx1.2
    refine ⟨(1 - f x1) / g x0, div_nonneg (by linarith) hδ.le, fun x hx => ?_⟩
    by_cases hxT : x ∈ T
    · have h1 : g x0 ≤ g x := hmin hxT
      have h2 : f x1 ≤ f x := hmin1 hxT
      have h3 : (1 - f x1) / g x0 * g x ≥ 1 - f x1 := by
        rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
    · have : 0 < f x := by
        by_contra hc; push_neg at hc; exact hxT ⟨hx, hc⟩
      have : 0 ≤ (1 - f x1) / g x0 * g x :=
        mul_nonneg (div_nonneg (by linarith) hδ.le) (hg0 x hx)
      linarith

variable (A B : V →L[ℝ] V →L[ℝ] ℝ)

lemma bil_line (x y : V) (t : ℝ) :
    B (x + t • y) (x + t • y) = B x x + t * (B x y + B y x) + t ^ 2 * B y y := by
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, smul_eq_mul]
  ring

lemma continuous_diag : Continuous fun x => B x x :=
  B.continuous₂.comp (continuous_id.prodMk continuous_id)

/-- the two-plane step -/
lemma finsler_plane {x y : V} (hAx : 0 < A x x) (hAy : A y y < 0) (hBx : B x x ≤ 0)
    (hBy : B y y ≤ 0) (h : ∀ v : V, v ≠ 0 → A v v = 0 → 0 < B v v) : False := by
  set a := A x x; set b := (A x y + A y x) / 2; set c := A y y
  have hD : 0 < b ^ 2 - a * c := by nlinarith [sq_nonneg b]
  set s := Real.sqrt (b ^ 2 - a * c)
  have hs : s ^ 2 = b ^ 2 - a * c := Real.sq_sqrt hD.le
  have hs0 : 0 < s := Real.sqrt_pos.2 hD
  have hsb : |b| < s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  set t1 := (-b - s) / c; set t2 := (-b + s) / c
  have hc0 : c ≠ 0 := hAy.ne
  have ht1 : 0 < t1 := div_pos_of_neg_of_neg (by linarith [neg_abs_le b, le_abs_self b]) hAy
  have ht2 : t2 < 0 := div_neg_of_pos_of_neg (by linarith [neg_abs_le b, le_abs_self b]) hAy
  have hf : ∀ t : ℝ, A (x + t • y) (x + t • y) = a + 2 * b * t + c * t ^ 2 := fun t => by
    rw [bil_line]; ring
  have hroot1 : a + 2 * b * t1 + c * t1 ^ 2 = 0 := by
    simp only [t1]; field_simp; nlinarith [hs]
  have hroot2 : a + 2 * b * t2 + c * t2 ^ 2 = 0 := by
    simp only [t2]; field_simp; nlinarith [hs]
  have hne : ∀ t : ℝ, x + t • y ≠ 0 := fun t h0 => by
    have : x = (-t) • y := by rw [neg_smul, eq_neg_iff_add_eq_zero]; exact h0
    have h2 : A x x = t ^ 2 * c := by rw [this]; simp [map_smul]; ring
    nlinarith [sq_nonneg t]
  have g1 := h _ (hne t1) (by rw [hf]; exact hroot1)
  have g2 := h _ (hne t2) (by rw [hf]; exact hroot2)
  rw [bil_line] at g1 g2
  set α := B x x; set β := B x y + B y x; set γ := B y y
  -- interpolation identity at `t = 0`
  have key : α * (t1 - t2) = t1 * (α + t2 * β + t2 ^ 2 * γ) - t2 * (α + t1 * β + t1 ^ 2 * γ) +
      γ * t1 * t2 * (t1 - t2) := by ring
  have h1 : 0 < t1 * (α + t2 * β + t2 ^ 2 * γ) := mul_pos ht1 g2
  have h2 : 0 < -t2 * (α + t1 * β + t1 ^ 2 * γ) := mul_pos (by linarith) g1
  have h3 : 0 ≤ γ * t1 * t2 * (t1 - t2) := by
    have : 0 ≤ γ * t1 * t2 := by
      have := mul_nonneg_of_nonpos_of_nonpos hBy (mul_neg_of_pos_of_neg ht1 ht2).le
      nlinarith
    exact mul_nonneg this (by linarith)
  have : 0 < α * (t1 - t2) := by linarith
  have : 0 < α := pos_of_mul_pos_left this (by linarith)
  linarith

lemma diag_smul (x : V) (r : ℝ) : B (r • x) (r • x) = r ^ 2 * B x x := by
  simp only [map_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]; ring

/-- positivity on the unit sphere scales to `c ‖x‖²` -/
lemma coercive_of_sphere {F : V → ℝ} (hF : Continuous F) (hhom : ∀ (x : V) (r : ℝ), F (r • x) = r ^ 2 * F x)
    (hpos : ∀ x ∈ sphere (0 : V) 1, 0 < F x) : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ 2 ≤ F x := by
  rcases (sphere (0 : V) 1).eq_empty_or_nonempty with he | hn
  · refine ⟨1, one_pos, fun x => ?_⟩
    have hx : x = 0 := by
      by_contra hx
      have : ‖x‖⁻¹ • x ∈ sphere (0 : V) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
      rw [he] at this; exact this
    have h0 : F 0 = 0 := by have := hhom 0 0; simpa using this
    rw [hx, norm_zero, h0]; simp
  · obtain ⟨x0, hx0, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hn hF.continuousOn
    refine ⟨F x0, hpos x0 hx0, fun x => ?_⟩
    by_cases hx : x = 0
    · have h0 : F 0 = 0 := by have := hhom 0 0; simpa using this
      rw [hx, norm_zero, h0]; simp
    · have hu : ‖x‖⁻¹ • x ∈ sphere (0 : V) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
      have h1 : F x0 ≤ F (‖x‖⁻¹ • x) := hmin hu
      have h2 : F x = ‖x‖ ^ 2 * F (‖x‖⁻¹ • x) := by
        conv_lhs => rw [show x = ‖x‖ • (‖x‖⁻¹ • x) by
          rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]]
        rw [hhom]
      rw [h2, mul_comm]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- **Finsler's lemma** -/
theorem finsler (h : ∀ v : V, v ≠ 0 → A v v = 0 → 0 < B v v) :
    ∃ μ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ 2 ≤ B x x - μ * A x x := by
  set S := sphere (0 : V) 1 with hS
  have hSc : IsCompact S := isCompact_sphere _ _
  have hS0 : ∀ x ∈ S, x ≠ 0 := fun x hx h0 => by
    rw [h0, hS, mem_sphere_zero_iff_norm, norm_zero] at hx; norm_num at hx
  have hAc := continuous_diag A
  have hBc := continuous_diag B
  have hAle : ∀ x ∈ S, A x x ≤ ‖A‖ := fun x hx => by
    have h1 := (A x).le_opNorm x
    have h2 := A.le_opNorm x
    rw [mem_sphere_zero_iff_norm.1 hx] at h1 h2
    have := le_abs_self (A x x)
    rw [← Real.norm_eq_abs] at this
    nlinarith [norm_nonneg (A x)]
  have hAge : ∀ x ∈ S, -‖A‖ ≤ A x x := fun x hx => by
    have h1 := (A x).le_opNorm x
    have h2 := A.le_opNorm x
    rw [mem_sphere_zero_iff_norm.1 hx] at h1 h2
    have := neg_abs_le (A x x)
    rw [← Real.norm_eq_abs] at this
    nlinarith [norm_nonneg (A x)]
  set I := {μ : ℝ | ∀ x ∈ S, 0 ≤ A x x → 0 < B x x - μ * A x x} with hI
  set J := {μ : ℝ | ∀ x ∈ S, A x x ≤ 0 → 0 < B x x - μ * A x x} with hJ
  set Sp := S ∩ {x | 0 ≤ A x x}
  set Sm := S ∩ {x | A x x ≤ 0}
  have hSpc : IsCompact Sp := hSc.inter_right (isClosed_le continuous_const hAc)
  have hSmc : IsCompact Sm := hSc.inter_right (isClosed_le hAc continuous_const)
  -- nonempty
  obtain ⟨Kp, -, hKp⟩ := pos_add_K hSpc hBc.continuousOn hAc.continuousOn (fun x hx => hx.2)
    (fun x hx h0 => h x (hS0 x hx.1) h0)
  obtain ⟨Km, -, hKm⟩ := pos_add_K hSmc (g := fun x => -A x x) hBc.continuousOn (hAc.neg).continuousOn
    (fun x hx => by have := hx.2; simp only [mem_setOf_eq] at this; linarith)
    (fun x hx h0 => h x (hS0 x hx.1) (by linarith))
  have hIn : -Kp ∈ I := fun x hx hA => by have := hKp x ⟨hx, hA⟩; linarith
  have hJn : Km ∈ J := fun x hx hA => by have := hKm x ⟨hx, hA⟩; linarith
  -- monotonicity
  have hIdown : ∀ μ ∈ I, ∀ μ' ≤ μ, μ' ∈ I := fun μ hμ μ' hle x hx hA => by
    have := hμ x hx hA; nlinarith
  have hJup : ∀ μ ∈ J, ∀ μ', μ ≤ μ' → μ' ∈ J := fun μ hμ μ' hle x hx hA => by
    have := hμ x hx hA; nlinarith
  -- openness
  have hIopen : ∀ μ ∈ I, ∃ ε > 0, μ + ε ∈ I := by
    intro μ hμ
    rcases Sp.eq_empty_or_nonempty with he | hn
    · refine ⟨1, one_pos, fun x hx hA => ?_⟩
      have : x ∈ Sp := ⟨hx, hA⟩
      rw [he] at this; exact absurd this (notMem_empty x)
    obtain ⟨x0, hx0, hmin⟩ := hSpc.exists_isMinOn hn (hBc.sub (continuous_const.mul hAc)).continuousOn
    have hm : 0 < B x0 x0 - μ * A x0 x0 := hμ x0 hx0.1 hx0.2
    refine ⟨(B x0 x0 - μ * A x0 x0) / (‖A‖ + 1), by positivity, fun x hx hA => ?_⟩
    have h1 : B x0 x0 - μ * A x0 x0 ≤ B x x - μ * A x x := hmin ⟨hx, hA⟩
    have h2 := hAle x hx
    have h3 : (B x0 x0 - μ * A x0 x0) / (‖A‖ + 1) * A x x < B x0 x0 - μ * A x0 x0 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg A]
    nlinarith
  have hJopen : ∀ μ ∈ J, ∃ ε > 0, μ - ε ∈ J := by
    intro μ hμ
    rcases Sm.eq_empty_or_nonempty with he | hn
    · refine ⟨1, one_pos, fun x hx hA => ?_⟩
      have : x ∈ Sm := ⟨hx, hA⟩
      rw [he] at this; exact absurd this (notMem_empty x)
    obtain ⟨x0, hx0, hmin⟩ := hSmc.exists_isMinOn hn (hBc.sub (continuous_const.mul hAc)).continuousOn
    have hm : 0 < B x0 x0 - μ * A x0 x0 := hμ x0 hx0.1 hx0.2
    refine ⟨(B x0 x0 - μ * A x0 x0) / (‖A‖ + 1), by positivity, fun x hx hA => ?_⟩
    have h1 : B x0 x0 - μ * A x0 x0 ≤ B x x - μ * A x x := hmin ⟨hx, hA⟩
    have h2 := hAge x hx
    have h3 : (B x0 x0 - μ * A x0 x0) / (‖A‖ + 1) * (-A x x) < B x0 x0 - μ * A x0 x0 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg A]
    nlinarith
  -- a common point
  have hcommon : ∃ μ, μ ∈ I ∧ μ ∈ J := by
    by_contra hno
    push_neg at hno
    have hbdd : BddAbove I := ⟨Km, fun μ hμ => by
      by_contra hc; push_neg at hc
      exact hno μ hμ (hJup Km hJn μ hc.le)⟩
    set m := sSup I
    have hmI : m ∉ I := fun hm => by
      obtain ⟨ε, hε, hε'⟩ := hIopen m hm
      have := le_csSup hbdd hε'
      linarith
    have hmJ : m ∉ J := fun hm => by
      obtain ⟨ε, hε, hε'⟩ := hJopen m hm
      obtain ⟨μ, hμ, hμ'⟩ := exists_lt_of_lt_csSup ⟨-Kp, hIn⟩ (show m - ε < m by linarith)
      exact hno μ hμ (hJup _ hε' μ hμ'.le)
    simp only [hI, hJ, mem_setOf_eq, not_forall, not_lt] at hmI hmJ
    obtain ⟨x, hx, hAx, hBx⟩ := hmI
    obtain ⟨y, hy, hAy, hBy⟩ := hmJ
    set B' := B - m • A with hB'
    have hB'v : ∀ v, B' v v = B v v - m * A v v := fun v => by
      simp [hB', ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
    have h' : ∀ v : V, v ≠ 0 → A v v = 0 → 0 < B' v v := fun v hv hA => by
      rw [hB'v, hA, mul_zero, sub_zero]; exact h v hv hA
    have hAx' : 0 < A x x := by
      rcases hAx.lt_or_eq with h1 | h1
      · exact h1
      · have := h' x (hS0 x hx) h1.symm; rw [hB'v] at this; linarith
    have hAy' : A y y < 0 := by
      rcases hAy.lt_or_eq with h1 | h1
      · exact h1
      · have := h' y (hS0 y hy) h1; rw [hB'v] at this; linarith
    exact finsler_plane A B' hAx' hAy' (by rw [hB'v]; exact hBx) (by rw [hB'v]; exact hBy) h'
  obtain ⟨μ, hμI, hμJ⟩ := hcommon
  obtain ⟨c, hc, hcx⟩ := coercive_of_sphere (F := fun x => B x x - μ * A x x)
    (hBc.sub (continuous_const.mul hAc))
    (fun x r => by rw [diag_smul, diag_smul]; ring)
    (fun x hx => by
      rcases le_total 0 (A x x) with hA | hA
      · exact hμI x hx hA
      · exact hμJ x hx hA)
  exact ⟨μ, c, hc, hcx⟩

/-- Finsler with an extra linear constraint -/
theorem finsler_L (L : V →L[ℝ] ℝ)
    (h : ∀ v : V, v ≠ 0 → A v v = 0 → L v = 0 → 0 < B v v) :
    ∃ μ K c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ 2 ≤ B x x - μ * A x x + K * (L x) ^ 2 := by
  set S := sphere (0 : V) 1 ∩ {x | A x x = 0}
  have hSc : IsCompact S :=
    (isCompact_sphere (0 : V) 1).inter_right (isClosed_eq (continuous_diag A) continuous_const)
  obtain ⟨K, hK, hKS⟩ := pos_add_K hSc (g := fun x => (L x) ^ 2) (continuous_diag B).continuousOn
    ((L.continuous.pow 2)).continuousOn (fun x _ => sq_nonneg _)
    (fun x hx h0 => h x (fun h' => by
      have := hx.1; rw [h', mem_sphere_zero_iff_norm, norm_zero] at this; norm_num at this) hx.2
      (pow_eq_zero_iff two_ne_zero |>.1 h0))
  set LL : V →L[ℝ] V →L[ℝ] ℝ := ContinuousLinearMap.bilinearComp (ContinuousLinearMap.mul ℝ ℝ) L L
  have hLL : ∀ v, LL v v = (L v) ^ 2 := fun v => by simp [LL, sq]
  set B' := B + K • LL with hB'
  have hB'v : ∀ v, B' v v = B v v + K * (L v) ^ 2 := fun v => by
    simp [hB', hLL]
  have h' : ∀ v : V, v ≠ 0 → A v v = 0 → 0 < B' v v := by
    intro v hv hA
    have hu : ‖v‖⁻¹ • v ∈ S := ⟨by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)], by
        show A (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = 0; rw [diag_smul, hA, mul_zero]⟩
    have := hKS _ hu
    rw [← hB'v, diag_smul] at this
    exact pos_of_mul_pos_right this (sq_nonneg _)
  obtain ⟨μ, c, hc, hcx⟩ := finsler A B' h'
  exact ⟨μ, K, c, hc, fun x => by have := hcx x; rw [hB'v] at this; linarith⟩

end InverseProblemsLean.LinAlg
