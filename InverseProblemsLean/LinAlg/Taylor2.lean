import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Compactness.Compact
import InverseProblemsLean.LinAlg.MixedT

/-!
# Uniform second-order Taylor remainder in a parameter, with one space derivative

`F : ℝ × X → ℝ` of class `C³` near `{0} × K` (`K` compact).  Then, uniformly for `q ∈ K`,
`|F(t,q) - F(0,q) - t ∂_t F(0,q)| ≤ C t²` and the same for `∂_w F` (`‖w‖ ≤ 1`): the
`C¹`-in-space second-order remainder.
-/

open Set Filter Topology

namespace InverseProblemsLean.LinAlg

/-- second-order remainder from a bound on the second derivative -/
lemma taylor2_le {φ φ' φ'' : ℝ → ℝ} {δ M : ℝ}
    (h1 : ∀ s ∈ Icc (-δ) δ, HasDerivAt φ (φ' s) s)
    (h2 : ∀ s ∈ Icc (-δ) δ, HasDerivAt φ' (φ'' s) s) (hM : ∀ s ∈ Icc (-δ) δ, |φ'' s| ≤ M) :
    ∀ t ∈ Icc (-δ) δ, |φ t - φ 0 - t * φ' 0| ≤ M * t ^ 2 := by
  intro t ht
  have hδ : 0 ≤ δ := by linarith [ht.1, ht.2]
  have h0 : (0:ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ⟩
  have hsub : uIcc 0 t ⊆ Icc (-δ) δ := uIcc_subset_Icc h0 ht
  -- `|φ' s - φ' 0| ≤ M |s|`
  have hd1 : ∀ s ∈ uIcc 0 t, |φ' s - φ' 0| ≤ M * |t| := by
    intro s hs
    have hs' := hsub hs
    have := (convex_uIcc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (h2 x (hsub hx)).hasDerivWithinAt) (fun x hx => hM x (hsub hx))
      (left_mem_uIcc) hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at this
    refine this.trans ?_
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 h0)
    have : |s| ≤ |t| := by
      rcases le_total 0 t with h | h
      · rw [uIcc_of_le h] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h]; exact hs.2
      · rw [uIcc_of_ge h] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1]
    exact mul_le_mul_of_nonneg_left this hM0
  have := (convex_uIcc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => φ s - φ 0 - s * φ' 0) (f' := fun s => φ' s - φ' 0)
    (fun x hx => by
      have := ((h1 x (hsub hx)).sub_const (φ 0)).sub ((hasDerivAt_id x).mul_const (φ' 0))
      exact (this.congr_deriv (by ring)).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hd1 x hx) left_mem_uIcc right_mem_uIcc
  simp only [sub_self, zero_mul, sub_zero, Real.norm_eq_abs] at this
  calc |φ t - φ 0 - t * φ' 0| ≤ M * |t| * |t| := this
    _ = M * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxSynthPendingDepth 3 in
/-- **uniform `C¹`-in-space second-order remainder in the parameter** -/
theorem taylor2_uniform {F : ℝ × X → ℝ} {K : Set X} (hK : IsCompact K)
    (hF : ∀ q ∈ K, ContDiffAt ℝ 3 F ((0:ℝ), q)) :
    ∃ δ > 0, ∃ C, ∀ t ∈ Icc (-δ) δ, ∀ q ∈ K,
      |F (t, q) - F (0, q) - t * fderiv ℝ F (0, q) (1, 0)| ≤ C * t ^ 2 ∧
      ∀ w : X, |fderiv ℝ F (t, q) (0, w) - fderiv ℝ F (0, q) (0, w) -
        t * fderiv ℝ (fderiv ℝ F) (0, q) (1, 0) (0, w)| ≤ C * ‖w‖ * t ^ 2 := by
  -- an open neighbourhood of `{0} × K` where `F` is `C³`
  set N := {p : ℝ × X | ContDiffAt ℝ 3 F p}
  have hN : IsOpen N := isOpen_iff_mem_nhds.mpr fun p hp => hp.eventually (by simp)
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ N := by
    rintro ⟨t, q⟩ ⟨ht, hq⟩
    rw [mem_singleton_iff] at ht; subst ht; exact hF q hq
  obtain ⟨u, v, hu, hv, h0u, hKv, huv⟩ := generalized_tube_lemma isCompact_singleton hK hN hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hu 0 (h0u rfl)
  set δ' := δ / 2
  have hδ' : 0 < δ' := by positivity
  have hδδ : δ' < δ := by simp only [δ']; linarith
  have hI : Icc (-δ') δ' ⊆ u := fun s hs => hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have hC3 : ∀ p ∈ Icc (-δ') δ' ×ˢ K, ContDiffAt ℝ 3 F p := fun p hp =>
    huv ⟨hI hp.1, hKv hp.2⟩
  have hcomp : IsCompact (Icc (-δ') δ' ×ˢ K) := isCompact_Icc.prod hK
  -- bounds on the second and third derivatives
  have hc2 : ContinuousOn (fderiv ℝ (fderiv ℝ F)) (Icc (-δ') δ' ×ˢ K) := fun p hp =>
    (((hC3 p hp).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).continuousAt.continuousWithinAt
  have hc3 : ContinuousOn (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) (Icc (-δ') δ' ×ˢ K) := fun p hp =>
    ((((hC3 p hp).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨M2, hM2⟩ := hcomp.exists_bound_of_continuousOn hc2
  obtain ⟨M3, hM3⟩ := hcomp.exists_bound_of_continuousOn hc3
  refine ⟨δ', hδ', max M2 M3, fun t ht q hq => ?_⟩
  have hmem : ∀ s ∈ Icc (-δ') δ', ((s, q) : ℝ × X) ∈ Icc (-δ') δ' ×ˢ K := fun s hs => ⟨hs, hq⟩
  have hγ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((s, q) : ℝ × X)) ((1:ℝ), (0:X)) s :=
    fun s => (hasDerivAt_id s).prodMk (hasDerivAt_const s q)
  have hD1 : ∀ s ∈ Icc (-δ') δ', DifferentiableAt ℝ F (s, q) := fun s hs =>
    (hC3 _ (hmem s hs)).differentiableAt (by norm_num)
  have hD2 : ∀ s ∈ Icc (-δ') δ', DifferentiableAt ℝ (fderiv ℝ F) (s, q) := fun s hs =>
    ((hC3 _ (hmem s hs)).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hD3 : ∀ s ∈ Icc (-δ') δ', DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) (s, q) :=
    fun s hs => (((hC3 _ (hmem s hs)).fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : ‖((1:ℝ), (0:X))‖ = 1 := by simp [Prod.norm_def]
  constructor
  · -- `φ(s) = F(s, q)`
    refine taylor2_le (φ := fun s => F (s, q)) (M := max M2 M3)
      (φ' := fun s => fderiv ℝ F (s, q) (1, 0))
      (φ'' := fun s => fderiv ℝ (fderiv ℝ F) (s, q) (1, 0) (1, 0)) (fun s hs => ?_)
      (fun s hs => ?_) (fun s hs => ?_) t ht
    · exact HasFDerivAt.comp_hasDerivAt_of_eq (hl := (hD1 s hs).hasFDerivAt) (hf := hγ s)
        (hy := rfl)
    · have := (hD2 s hs).hasFDerivAt.clm_apply (hasFDerivAt_const ((1:ℝ), (0:X)) (s, q))
      have := HasFDerivAt.comp_hasDerivAt_of_eq (hl := this) (hf := hγ s) (hy := rfl)
      convert this using 1
      · rfl
      · simp
    · refine (le_trans ?_ (le_max_left M2 M3))
      have := (hM2 _ (hmem s hs))
      calc |fderiv ℝ (fderiv ℝ F) (s, q) (1, 0) (1, 0)|
          ≤ ‖fderiv ℝ (fderiv ℝ F) (s, q) (1, 0)‖ * ‖((1:ℝ), (0:X))‖ := by
            rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ F) (s, q)‖ * ‖((1:ℝ), (0:X))‖ * ‖((1:ℝ), (0:X))‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ M2 := by rw [he, mul_one, mul_one]; exact this
  · intro w
    have hb := taylor2_le (φ := fun s => fderiv ℝ F (s, q) (0, w))
      (φ' := fun s => fderiv ℝ (fderiv ℝ F) (s, q) (1, 0) (0, w))
      (φ'' := fun s => fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (s, q) (1, 0) (1, 0) (0, w))
      (M := max M2 M3 * ‖w‖) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) t ht
    · calc _ ≤ _ := hb
        _ = max M2 M3 * ‖w‖ * t ^ 2 := rfl
    · have := ((hD2 s hs).hasFDerivAt.clm_apply (hasFDerivAt_const ((0:ℝ), w) (s, q)))
      have := HasFDerivAt.comp_hasDerivAt_of_eq (hl := this) (hf := hγ s) (hy := rfl)
      convert this using 1
      · rfl
      · simp
    · have := ((hD3 s hs).hasFDerivAt.clm_apply (hasFDerivAt_const ((1:ℝ), (0:X)) (s, q))).clm_apply
        (hasFDerivAt_const ((0:ℝ), w) (s, q))
      have := HasFDerivAt.comp_hasDerivAt_of_eq (hl := this) (hf := hγ s) (hy := rfl)
      convert this using 1
      · rfl
      · simp
    · have hw : ‖((0:ℝ), w)‖ = ‖w‖ := by simp [Prod.norm_def]
      have := hM3 _ (hmem s hs)
      calc |fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (s, q) (1, 0) (1, 0) (0, w)|
          ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (s, q)‖ * ‖((1:ℝ), (0:X))‖ * ‖((1:ℝ), (0:X))‖
              * ‖((0:ℝ), w)‖ := by
            rw [← Real.norm_eq_abs]
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            gcongr
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ max M2 M3 * ‖w‖ := by
            rw [he, hw, mul_one, mul_one]
            gcongr
            exact this.trans (le_max_right _ _)

/-- `∂_w ∂_t F(0, q) = ∂_w u(q)` when `∂_t F(0, ·) = u` near `q` -/
lemma mixed_t_slice {F : ℝ × X → ℝ} {q : X} (hF : ContDiffAt ℝ 3 F ((0:ℝ), q)) {u : X → ℝ}
    (hu : ∀ᶠ q' in 𝓝 q, HasDerivAt (fun t => F (t, q')) (u q') 0) (w : X) :
    fderiv ℝ (fderiv ℝ F) (0, q) (1, 0) (0, w) = fderiv ℝ u q w := by
  have hsym := (hF.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num))
    ((1:ℝ), (0:X)) ((0:ℝ), w)
  rw [hsym]
  have hD2 : DifferentiableAt ℝ (fderiv ℝ F) ((0:ℝ), q) :=
    (hF.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  rw [← fderiv_apply_const hD2 ((1:ℝ), (0:X)) ((0:ℝ), w)]
  set g : ℝ × X → ℝ := fun p => fderiv ℝ F p (1, 0)
  have hg : DifferentiableAt ℝ g ((0:ℝ), q) :=
    (hD2.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).differentiableAt
  have hι : HasFDerivAt (fun q' : X => ((0:ℝ), q')) (ContinuousLinearMap.inr ℝ ℝ X) q :=
    hasFDerivAt_prodMk_right 0 q
  have hcomp := (HasFDerivAt.comp (x := q) (hg := hg.hasFDerivAt) (hf := hι)).fderiv
  have h3 : ∀ᶠ p in 𝓝 ((0:ℝ), q), ContDiffAt ℝ 3 F p := hF.eventually (by simp)
  have hcont : Tendsto (fun q' : X => ((0:ℝ), q')) (𝓝 q) (𝓝 ((0:ℝ), q)) :=
    (continuous_const.prodMk continuous_id).tendsto q
  have hgu : (fun q' => g (0, q')) =ᶠ[𝓝 q] u := by
    filter_upwards [hu, hcont.eventually h3] with q' hq hq3
    have hγq : HasDerivAt (fun t : ℝ => ((t, q') : ℝ × X)) ((1:ℝ), (0:X)) 0 :=
      (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) q')
    have hd := HasFDerivAt.comp_hasDerivAt_of_eq
      (hl := (hq3.differentiableAt (by norm_num)).hasFDerivAt) (hf := hγq) (hy := rfl)
    exact hd.unique hq
  rw [← hgu.fderiv_eq]
  rw [show (fun q' => g (0, q')) = g ∘ fun q' : X => ((0:ℝ), q') from rfl, hcomp]
  rfl

/-- `taylor2_uniform` with `∂_t F(0, ·) = u` -/
theorem taylor2_uniform_u {F : ℝ × X → ℝ} {K : Set X} (hK : IsCompact K)
    (hF : ∀ q ∈ K, ContDiffAt ℝ 3 F ((0:ℝ), q)) {u : X → ℝ}
    (hu : ∀ q ∈ K, ∀ᶠ q' in 𝓝 q, HasDerivAt (fun t => F (t, q')) (u q') 0) :
    ∃ δ > 0, ∃ C, ∀ t ∈ Icc (-δ) δ, ∀ q ∈ K,
      |F (t, q) - F (0, q) - t * u q| ≤ C * t ^ 2 ∧
      ∀ w : X, |fderiv ℝ F (t, q) (0, w) - fderiv ℝ F (0, q) (0, w) -
        t * fderiv ℝ u q w| ≤ C * ‖w‖ * t ^ 2 := by
  obtain ⟨δ, hδ, C, hC⟩ := taylor2_uniform hK hF
  refine ⟨δ, hδ, C, fun t ht q hq => ?_⟩
  obtain ⟨h1, h2⟩ := hC t ht q hq
  have hdt : fderiv ℝ F (0, q) (1, 0) = u q := by
    have hγq : HasDerivAt (fun t : ℝ => ((t, q) : ℝ × X)) ((1:ℝ), (0:X)) 0 :=
      (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) q)
    have hd := HasFDerivAt.comp_hasDerivAt_of_eq
      (hl := ((hF q hq).differentiableAt (by norm_num)).hasFDerivAt) (hf := hγq) (hy := rfl)
    exact hd.unique (hu q hq).self_of_nhds
  refine ⟨by rwa [hdt] at h1, fun w => ?_⟩
  have := h2 w
  rwa [mixed_t_slice (hF q hq) (hu q hq) w] at this

set_option maxSynthPendingDepth 3 in
/-- **Lipschitz dependence on the parameter in `C¹`** (uniform on a compact set) -/
theorem lip_t_uniform {F : ℝ × X → ℝ} {K : Set X} (hK : IsCompact K)
    (hF : ∀ q ∈ K, ContDiffAt ℝ 3 F ((0:ℝ), q)) :
    ∃ δ > 0, ∃ C, ∀ t ∈ Icc (-δ) δ, ∀ q ∈ K,
      |F (t, q) - F (0, q)| ≤ C * |t| ∧
      ∀ w : X, |fderiv ℝ F (t, q) (0, w) - fderiv ℝ F (0, q) (0, w)| ≤ C * ‖w‖ * |t| := by
  obtain ⟨δ, hδ, C, hC⟩ := taylor2_uniform hK hF
  have hι : Continuous fun q : X => ((0:ℝ), q) := continuous_const.prodMk continuous_id
  have hc1 : ContinuousOn (fun q : X => fderiv ℝ F ((0:ℝ), q)) K := fun q hq =>
    (((hF q hq).fderiv_right (m := 2) (by norm_num)).continuousAt.comp
      hι.continuousAt).continuousWithinAt
  have hc2 : ContinuousOn (fun q : X => fderiv ℝ (fderiv ℝ F) ((0:ℝ), q)) K := fun q hq =>
    ((((hF q hq).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).continuousAt.comp hι.continuousAt).continuousWithinAt
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hc1
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn hc2
  have hC0 : 0 ≤ |C| := abs_nonneg C
  refine ⟨δ, hδ, max M1 M2 + |C| * δ, fun t ht q hq => ?_⟩
  obtain ⟨h1, h2⟩ := hC t ht q hq
  have htδ : |t| ≤ δ := abs_le.mpr ht
  have he : ‖((1:ℝ), (0:X))‖ = 1 := by simp [Prod.norm_def]
  have ht2 : C * t ^ 2 ≤ |C| * δ * |t| := by
    calc C * t ^ 2 ≤ |C| * t ^ 2 := by gcongr; exact le_abs_self C
      _ = |C| * |t| * |t| := by rw [mul_assoc, ← sq, sq_abs]
      _ ≤ |C| * δ * |t| := by gcongr
  constructor
  · have hd : |fderiv ℝ F (0, q) (1, 0)| ≤ M1 := by
      have h0 := ContinuousLinearMap.le_opNorm (fderiv ℝ F ((0:ℝ), q)) ((1:ℝ), (0:X))
      rw [he, mul_one, Real.norm_eq_abs] at h0
      exact h0.trans (hM1 q hq)
    have : |F (t, q) - F (0, q)| ≤ |t| * |fderiv ℝ F (0, q) (1, 0)| + C * t ^ 2 := by
      have := abs_sub_abs_le_abs_sub (F (t, q) - F (0, q)) (t * fderiv ℝ F (0, q) (1, 0))
      rw [abs_mul] at this
      linarith
    calc _ ≤ |t| * |fderiv ℝ F (0, q) (1, 0)| + C * t ^ 2 := this
      _ ≤ |t| * max M1 M2 + |C| * δ * |t| := by
          gcongr
          exact hd.trans (le_max_left _ _)
      _ = _ := by ring
  · intro w
    have hd : |fderiv ℝ (fderiv ℝ F) (0, q) (1, 0) (0, w)| ≤ M2 * ‖w‖ := by
      have hw : ‖((0:ℝ), w)‖ = ‖w‖ := by simp [Prod.norm_def]
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [hw]
      gcongr
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [he, mul_one]; exact hM2 q hq
    have := h2 w
    have hb : |fderiv ℝ F (t, q) (0, w) - fderiv ℝ F (0, q) (0, w)| ≤
        |t| * |fderiv ℝ (fderiv ℝ F) (0, q) (1, 0) (0, w)| + C * ‖w‖ * t ^ 2 := by
      have := abs_sub_abs_le_abs_sub (fderiv ℝ F (t, q) (0, w) - fderiv ℝ F (0, q) (0, w))
        (t * fderiv ℝ (fderiv ℝ F) (0, q) (1, 0) (0, w))
      rw [abs_mul] at this
      linarith
    have hw0 := norm_nonneg w
    calc _ ≤ _ := hb
      _ ≤ |t| * (M2 * ‖w‖) + |C| * δ * |t| * ‖w‖ := by
          have e2 : C * ‖w‖ * t ^ 2 ≤ |C| * δ * |t| * ‖w‖ := by
            calc C * ‖w‖ * t ^ 2 = (C * t ^ 2) * ‖w‖ := by ring
              _ ≤ |C| * δ * |t| * ‖w‖ := mul_le_mul_of_nonneg_right ht2 hw0
          have e1 : |t| * |fderiv ℝ (fderiv ℝ F) (0, q) (1, 0) (0, w)| ≤ |t| * (M2 * ‖w‖) :=
            mul_le_mul_of_nonneg_left hd (abs_nonneg t)
          linarith
      _ ≤ (max M1 M2 + |C| * δ) * ‖w‖ * |t| := by
          have : M2 ≤ max M1 M2 := le_max_right _ _
          nlinarith [abs_nonneg t, mul_nonneg (abs_nonneg t) hw0]

end InverseProblemsLean.LinAlg
