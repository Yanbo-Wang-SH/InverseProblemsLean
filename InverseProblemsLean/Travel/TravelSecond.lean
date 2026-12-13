import InverseProblemsLean.Travel.TravelDeriv
import InverseProblemsLean.Travel.RayLip
import InverseProblemsLean.ODE.ShootLip

/-!
# Second-order remainder of travel time: `|Γ(t) - Γ(0) - t X_n h| ≤ C t²`

The envelope bounds `t X(γ_t) ≤ Γ_t - Γ_0 ≤ t X(γ_0)` give
`|Γ_t - Γ_0 - t X(γ_0)| ≤ |t| |X(γ_t) - X(γ_0)|`, and the rays (with velocities) and the
shooting solutions move by `O(|t|)` when the medium does, so `|X(γ_t) - X(γ_0)| = O(|t|)`.
-/

open Set Filter Topology InnerProductSpace Real
open scoped NNReal Gradient

namespace InverseProblemsLean.Travel

/-- the X-ray transform along nearby curves -/
lemma len_diff {E : Type*} [NormedAddCommGroup E] {h : E → ℝ} {Lh : ℝ≥0}
    (hlip : LipschitzWith Lh h) {Mh : ℝ} (hMh : ∀ x, |h x| ≤ Mh)
    {c₀ c₀' c₁ c₁' : ℝ → E} (h0 : Continuous c₀) (h0' : Continuous c₀') (h1 : Continuous c₁)
    (h1' : Continuous c₁') {d dv Mv : ℝ}
    (hd : ∀ s ∈ Icc (0:ℝ) 1, dist (c₁ s) (c₀ s) ≤ d)
    (hdv : ∀ s ∈ Icc (0:ℝ) 1, dist (c₁' s) (c₀' s) ≤ dv)
    (hMv : ∀ s ∈ Icc (0:ℝ) 1, ‖c₁' s‖ ≤ Mv) :
    |len h c₁ c₁' - len h c₀ c₀'| ≤ Lh * d * Mv + Mh * dv := by
  have hc : Continuous h := hlip.continuous
  unfold len
  have hi1 : IntervalIntegrable (fun s => h (c₁ s) * ‖c₁' s‖) MeasureTheory.volume 0 1 :=
    ((hc.comp h1).mul (continuous_norm.comp h1')).intervalIntegrable _ _
  have hi0 : IntervalIntegrable (fun s => h (c₀ s) * ‖c₀' s‖) MeasureTheory.volume 0 1 :=
    ((hc.comp h0).mul (continuous_norm.comp h0')).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hi1 hi0]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := Lh * d * Mv + Mh * dv)
    (f := fun s => h (c₁ s) * ‖c₁' s‖ - h (c₀ s) * ‖c₀' s‖) ?_
  · simpa using this
  intro s hs
  rw [uIoc_of_le zero_le_one] at hs
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have e1 : |h (c₁ s) - h (c₀ s)| ≤ Lh * d := by
    have := hlip.dist_le_mul (c₁ s) (c₀ s)
    rw [Real.dist_eq] at this
    exact this.trans (by gcongr; exact hd s hs')
  have e2 : |‖c₁' s‖ - ‖c₀' s‖| ≤ dv := by
    have := abs_norm_sub_norm_le (c₁' s) (c₀' s)
    rw [← dist_eq_norm] at this
    exact this.trans (hdv s hs')
  have hMv0 : 0 ≤ Mv := (norm_nonneg _).trans (hMv s hs')
  rw [Real.norm_eq_abs]
  calc |h (c₁ s) * ‖c₁' s‖ - h (c₀ s) * ‖c₀' s‖|
      = |(h (c₁ s) - h (c₀ s)) * ‖c₁' s‖ + h (c₀ s) * (‖c₁' s‖ - ‖c₀' s‖)| := by ring_nf
    _ ≤ |h (c₁ s) - h (c₀ s)| * ‖c₁' s‖ + |h (c₀ s)| * |‖c₁' s‖ - ‖c₀' s‖| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_norm]
    _ ≤ Lh * d * Mv + Mh * dv := by
        have hMh0 : 0 ≤ Mh := (abs_nonneg _).trans (hMh (c₀ s))
        have hd0 : 0 ≤ (Lh : ℝ) * d := (abs_nonneg _).trans e1
        exact add_le_add (mul_le_mul e1 (hMv s hs') (norm_nonneg _) hd0)
          (mul_le_mul (hMh _) e2 (abs_nonneg _) hMh0)

/-- envelope bounds from minimality -/
lemma envelope_bounds {E : Type*} [NormedAddCommGroup E] {n h : E → ℝ} (hn : Continuous n)
    (hh : Continuous h)
    {A : Set ((ℝ → E) × (ℝ → E))} (hA : ∀ c ∈ A, Continuous c.1 ∧ Continuous c.2)
    {Γ : ℝ → ℝ} {γ γ' : ℝ → ℝ → E} (hγA : ∀ᶠ t in 𝓝 (0:ℝ), (γ t, γ' t) ∈ A)
    (hreal : ∀ᶠ t in 𝓝 (0:ℝ), Γ t = len (fun x => n x + t * h x) (γ t) (γ' t))
    (hmin : ∀ᶠ t in 𝓝 (0:ℝ), ∀ c ∈ A, Γ t ≤ len (fun x => n x + t * h x) c.1 c.2) :
    ∀ᶠ t in 𝓝 (0:ℝ), |Γ t - Γ 0 - t * len h (γ 0) (γ' 0)| ≤
      |t| * |len h (γ t) (γ' t) - len h (γ 0) (γ' 0)| := by
  have hL : ∀ t c c', (c, c') ∈ A →
      len (fun x => n x + t * h x) c c' = len n c c' + t * len h c c' :=
    fun t c c' hc => len_add n h t hn hh (hA _ hc).1 (hA _ hc).2
  have hA0 := hγA.self_of_nhds
  have hΓ0 : Γ 0 = len n (γ 0) (γ' 0) := by rw [hreal.self_of_nhds]; simp
  have hmin0 := hmin.self_of_nhds
  filter_upwards [hγA, hreal, hmin] with t hAt hrt hmt
  have h1 := hmin0 _ hAt
  simp only [zero_mul, add_zero] at h1
  have h2 := hL t _ _ hAt
  have h3 := hmt _ hA0
  rw [hL t _ _ hA0] at h3
  have lo : t * len h (γ t) (γ' t) ≤ Γ t - Γ 0 := by
    rw [hrt, h2, hΓ0]; linarith
  have hi : Γ t - Γ 0 ≤ t * len h (γ 0) (γ' 0) := by rw [hΓ0]; linarith
  rw [← abs_mul, abs_le]
  constructor <;> nlinarith [neg_abs_le (t * (len h (γ t) (γ' t) - len h (γ 0) (γ' 0))),
    le_abs_self (t * (len h (γ t) (γ' t) - len h (γ 0) (γ' 0)))]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

lemma dist_fst_le' (p q : F × F) : dist p.1 q.1 ≤ dist p q := by
  rw [Prod.dist_eq]; exact le_max_left _ _

/-- **Second-order remainder of travel time.**  Under the hypotheses of `travel_time_deriv`,
with `h` compactly supported and a Lipschitz inverse `G 0` of the exponential map of `n`
near `x₁` (left inverse on `Kc`), `|Γ(t) - Γ(0) - t X_n h| ≤ C t²` for `t` near `0`. -/
theorem travel_time_second {n h : F → ℝ} (hn : ContDiff ℝ 3 n) (hh : ContDiff ℝ 3 h)
    (hhs : HasCompactSupport h)
    (hpos : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, 0 < n x + t * h x)
    {c : F × F → ℝ} (hc : ContDiff ℝ 2 c) (hcs : HasCompactSupport c)
    {φ : ℝ → ℝ → F × F → F × F} (hφ0 : ∀ t a, φ t 0 a = a)
    (hφc : ∀ t a, Continuous fun s => φ t s a)
    (hφd : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a, ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt (fun s => φ t s a)
      (rayVc (fun x => n x + t * h x) c (φ t s a)) (Ici s) s)
    (hφJ : ∀ᶠ t in 𝓝 (0:ℝ), ∀ b, ∃ J : ℝ → (F × F) →L[ℝ] (F × F), J 0 = ContinuousLinearMap.id ℝ _ ∧
      Continuous J ∧ (∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt J
        ((fderiv ℝ (rayVc (fun x => n x + t * h x) c) (φ t s b)).comp (J s)) (Ici s) s) ∧
      ∀ s ∈ Icc (0:ℝ) 1, HasFDerivAt (φ t s) (J s) b)
    (x₀ x₁ : F) {U : Set F} (hU : IsOpen U) (hx₁ : x₁ ∈ U)
    {W : ℝ → Set F} {G : ℝ → F → F}
    (hgeo : ∀ᶠ t in 𝓝 (0:ℝ), (∀ v ∈ W t, v ≠ 0) ∧
      (∀ v ∈ W t, ∀ s ∈ Icc (0:ℝ) 1, c =ᶠ[𝓝 (φ t s (x₀, v))] fun _ => 1) ∧
      (∀ v ∈ W t, Function.Injective (fderiv ℝ (fun w => (φ t 1 (x₀, w)).1) v)) ∧
      (∀ x ∈ U, G t x ∈ W t) ∧ (∀ x ∈ U, (φ t 1 (x₀, G t x)).1 = x) ∧
      ContinuousOn (G t) (insert x₀ U) ∧ G t x₀ = 0)
    {v : ℝ → F}
    (hshoot : ∀ᶠ t in 𝓝 (0:ℝ), v t ∈ W t ∧ (φ t 1 (x₀, v t)).1 = x₁ ∧ G t x₁ = v t ∧
      ∀ s ∈ Ioo (0:ℝ) 1, (φ t s (x₀, v t)).1 ∈ U)
    {Kc : Set F} (hK : IsCompact Kc) (hvK : ∀ᶠ t in 𝓝 (0:ℝ), v t ∈ Kc)
    (huniq : ∀ w ∈ Kc, (φ 0 1 (x₀, w)).1 = x₁ → w = v 0)
    {ρ LG : ℝ} (hρ : 0 < ρ) (hLG : 0 ≤ LG)
    (hGl : ∀ x ∈ Metric.ball x₁ ρ, ∀ x' ∈ Metric.ball x₁ ρ,
      dist (G 0 x) (G 0 x') ≤ LG * dist x x')
    (hGE : ∀ w ∈ Kc, (φ 0 1 (x₀, w)).1 ∈ Metric.ball x₁ ρ → G 0 (φ 0 1 (x₀, w)).1 = w) :
    ∃ C, ∀ᶠ t in 𝓝 (0:ℝ), |‖v t‖ / (n x₀ + t * h x₀) - ‖v 0‖ / (n x₀ + 0 * h x₀) -
      t * len h (fun s => (φ 0 s (x₀, v 0)).1) (fun s => (rayV n (φ 0 s (x₀, v 0))).1)|
        ≤ C * t ^ 2 := by
  set N : ℝ → F → ℝ := fun t x => n x + t * h x with hN
  have hN0 : N 0 = n := by funext x; simp [hN]
  have hNc : ∀ t, ContDiff ℝ 3 (N t) := fun t => hn.add (contDiff_const.mul hh)
  set γ : ℝ → ℝ → F := fun t s => (φ t s (x₀, v t)).1 with hγ
  set γ' : ℝ → ℝ → F := fun t s => (rayV (N t) (φ t s (x₀, v t))).1 with hγ'
  set A : Set ((ℝ → F) × (ℝ → F)) := {d | Continuous d.1 ∧ Continuous d.2 ∧
    (∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt d.1 (d.2 s) s) ∧ (∀ s ∈ Ioo (0:ℝ) 1, d.1 s ∈ U) ∧
    d.1 0 = x₀ ∧ d.1 1 = x₁} with hA
  have hpos0 : ∀ x, 0 < n x := fun x => by simpa using hpos.self_of_nhds x
  -- minimality of the rays (as in `travel_time_deriv`)
  have hray : ∀ᶠ t in 𝓝 (0:ℝ), (γ t, γ' t) ∈ A ∧
      ‖v t‖ / (n x₀ + t * h x₀) = len (N t) (γ t) (γ' t) ∧
      ∀ d ∈ A, ‖v t‖ / (n x₀ + t * h x₀) ≤ len (N t) d.1 d.2 := by
    filter_upwards [hpos, hgeo, hshoot, hφd, hφJ] with t hpt hg hs hdt hJt
    obtain ⟨hW0, hc1, hinj, hGW, hEG, hGc, hG0⟩ := hg
    obtain ⟨hvW, hv1, hGv, hvU⟩ := hs
    have hR := ray_min (n := N t) (hNc t) hpt (φ := φ t) (hφ0 t) (hφc t) hdt hJt x₀ hU
      hW0 hc1 hinj hGW hEG hGc hG0 hvW (by rw [hv1]; exact hx₁) (by rw [hv1]; exact hGv)
    obtain ⟨hr0, hrd, hlen, hmin⟩ := hR
    have hγc : Continuous (γ t) := continuous_fst.comp (hφc t _)
    have hγ'c : Continuous (γ' t) :=
      continuous_fst.comp ((contDiff_rayV (hNc t) hpt).continuous.comp (hφc t _))
    refine ⟨⟨hγc, hγ'c, hrd, hvU, hr0, hv1⟩, hlen.symm, fun d hd => ?_⟩
    obtain ⟨hd1, hd2, hdd, hdU, hd0, hd1'⟩ := hd
    rw [← hlen]
    exact hmin hd1 hd2 hdd hdU hd0 (by rw [hd1']; exact hv1.symm)
  have heb := envelope_bounds (n := n) (h := h) hn.continuous hh.continuous (A := A)
    (fun d hd => ⟨hd.1, hd.2.1⟩) (Γ := fun t => ‖v t‖ / (n x₀ + t * h x₀)) (γ := γ) (γ' := γ')
    (by filter_upwards [hray] with t ht using ht.1)
    (by filter_upwards [hray] with t ht using ht.2.1)
    (by filter_upwards [hray] with t ht using ht.2.2)
  -- the cut-off is `1` along the rays
  have hone : ∀ᶠ t in 𝓝 (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      (rayVc (fun x => n x + t * h x) c (φ t s (x₀, v t))).1 = γ' t s := by
    filter_upwards [hgeo, hshoot] with t hg hs s hs'
    have := (hg.2.1 (v t) hs.1 s hs').self_of_nhds
    simp [rayVc, this, hγ', hN]
  -- the fields
  set V : ℝ → F × F → F × F := fun t => rayVc (fun x => n x + t * h x) c with hVdef
  have hV0 : V 0 = rayVc n c := by simp only [hVdef, zero_mul, add_zero]
  have hV2 : ContDiff ℝ 2 (rayVc n c) := contDiff_rayVc hn hpos0 hc hcs
  have hVs : HasCompactSupport (rayVc n c) := hasCompactSupport_rayVc hn hpos0 hc hcs
  obtain ⟨K, hKL⟩ := hV2.lipschitzWith_of_hasCompactSupport hVs (by norm_num)
  have hL : LipschitzWith K (V 0) := by rw [hV0]; exact hKL
  obtain ⟨M0, hM0⟩ := hV2.continuous.bounded_above_of_compact_support hVs
  obtain ⟨ε, hε, hεpos⟩ := Metric.eventually_nhds_iff.mp hpos
  have hposr : ∀ t ∈ Ioo (-ε) ε, ∀ x, 0 < n x + t * h x := by
    intro t ht x
    exact hεpos (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht) x
  obtain ⟨C₁, hC₁⟩ := rayVc_lin (hn.of_le (by norm_num)) (hh.of_le (by norm_num)) hε hposr
    (hc.of_le (by norm_num)) hcs
  have hIcc : Icc (-(ε / 2)) (ε / 2) ∈ 𝓝 (0:ℝ) :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hVl : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, dist (V t z) (V 0 z) ≤ C₁ * |t| := by
    filter_upwards [hIcc] with t ht z
    rw [hV0]; exact hC₁ t ht z
  have hφc' : ∀ t a, ContinuousOn (fun s => φ t s a) (Icc 0 1) :=
    fun t a => (hφc t a).continuousOn
  obtain ⟨V', φ', hEq, h0', hc', hd'⟩ := flow_bridge (V := V) hφ0 hφc' hφd
  have hE0 := hEq.self_of_nhds
  have hL' : LipschitzWith K (V' 0) := by rw [hE0.1]; exact hL
  have hVl2 : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, dist (V' t z) (V' 0 z) ≤ C₁ * |t| := by
    filter_upwards [hVl, hEq] with t ht he z
    rw [he.1, hE0.1]; exact ht z
  -- shooting solutions move by `O(|t|)`
  have hι : LipschitzWith 1 fun w : F => ((x₀, w) : F × F) :=
    LipschitzWith.of_dist_le_mul fun w w' => by
      rw [Prod.dist_eq, dist_self]; simp
  have hv1 : ∀ᶠ t in 𝓝 (0:ℝ), (φ t 1 (x₀, v t)).1 = x₁ := by
    filter_upwards [hshoot] with t ht using ht.2.1
  have hv1' : ∀ᶠ t in 𝓝 (0:ℝ), (φ' t 1 (x₀, v t)).1 = x₁ := by
    filter_upwards [hv1, hEq] with t ht he
    rw [he.2]; exact ht
  have hsl := ODE.shoot_lip hL' hVl2 hc' hd' h0' hι LipschitzWith.prod_fst hv1' hK hvK
    (by rw [hE0.2]; exact huniq) hρ hLG hGl (by rw [hE0.2]; exact hGE)
  set Lv := LG * ((1 : ℝ≥0) * (C₁ * exp (K + 1))) with hLv
  have ha : ∀ᶠ t in 𝓝 (0:ℝ), dist ((x₀, v t) : F × F) (x₀, v 0) ≤ Lv * |t| := by
    filter_upwards [hsl] with t ht
    rw [Prod.dist_eq, dist_self]; simpa [hLv] using ht
  have htr0 := ODE.traj_lip_t hL' hVl2 hc' hd' h0' ha
  have hvl0 := ODE.vel_lip_t hL' hVl2 hc' hd' h0' ha
  have htr : ∀ᶠ t in 𝓝 (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      dist (φ t s (x₀, v t)) (φ 0 s (x₀, v 0)) ≤ (Lv + C₁) * exp (K + 1) * |t| := by
    filter_upwards [htr0, hEq] with t ht he
    rw [he.2, hE0.2] at ht; exact ht
  have hvl : ∀ᶠ t in 𝓝 (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      dist (V t (φ t s (x₀, v t))) (V 0 (φ 0 s (x₀, v 0))) ≤
        (C₁ + K * ((Lv + C₁) * exp (K + 1))) * |t| := by
    filter_upwards [hvl0, hEq] with t ht he
    rw [he.1, he.2, hE0.1, hE0.2] at ht; exact ht
  obtain ⟨Lh, hLh⟩ := (hh.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).lipschitzWith_of_hasCompactSupport
    hhs (by norm_num)
  obtain ⟨Mh, hMh⟩ := hh.continuous.bounded_above_of_compact_support hhs
  set Dγ := (Lv + C₁) * exp (K + 1)
  set Dv := C₁ + K * ((Lv + C₁) * exp (K + 1))
  refine ⟨Lh * Dγ * (M0 + |C₁|) + Mh * Dv, ?_⟩
  have h1 : Icc (-1 : ℝ) 1 ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [heb, hray, hone, htr, hvl, hVl, h1] with t heb' hr ho htr' hvl' hVl' ht1
  have hr0 := hray.self_of_nhds
  have ho0 := hone.self_of_nhds
  have hγ'0 : γ' 0 = fun s => (rayV n (φ 0 s (x₀, v 0))).1 := by
    funext s; simp [hγ', hN0]
  -- `|X(γ_t) - X(γ_0)| ≤ C |t|`
  have hX := len_diff hLh (Mh := Mh) (fun x => by simpa using hMh x) hr0.1.1 hr0.1.2.1
    hr.1.1 hr.1.2.1 (d := Dγ * |t|) (dv := Dv * |t|) (Mv := M0 + |C₁|)
    (fun s hs => (dist_fst_le' _ _).trans (htr' s hs))
    (fun s hs => by
      show dist (γ' t s) (γ' 0 s) ≤ Dv * |t|
      rw [← ho s hs, ← ho0 s hs]
      exact (dist_fst_le' _ _).trans (hvl' s hs))
    (fun s hs => by
      show ‖γ' t s‖ ≤ M0 + |C₁|
      rw [← ho s hs]
      refine (norm_fst_le _).trans ?_
      have e1 := norm_le_norm_add_norm_sub' (V t (φ t s (x₀, v t))) (V 0 (φ t s (x₀, v t)))
      rw [← dist_eq_norm] at e1
      have e2 := hM0 (φ t s (x₀, v t))
      rw [← hV0] at e2
      have e3 := hVl' (φ t s (x₀, v t))
      have e4 : C₁ * |t| ≤ |C₁| := by
        calc C₁ * |t| ≤ |C₁| * |t| := by
              gcongr; exact le_abs_self _
          _ ≤ |C₁| * 1 := by gcongr; exact abs_le.mpr ht1
          _ = |C₁| := mul_one _
      show ‖V t (φ t s (x₀, v t))‖ ≤ M0 + |C₁|
      linarith)
  rw [hγ'0] at heb'
  rw [hγ'0] at hX
  refine heb'.trans ?_
  calc |t| * |len h (γ t) (γ' t) - len h (γ 0) fun s => (rayV n (φ 0 s (x₀, v 0))).1|
      ≤ |t| * (↑Lh * (Dγ * |t|) * (M0 + |C₁|) + Mh * (Dv * |t|)) := by
        gcongr
    _ = (↑Lh * Dγ * (M0 + |C₁|) + Mh * Dv) * t ^ 2 := by
        rw [← sq_abs t]; ring

end InverseProblemsLean.Travel
