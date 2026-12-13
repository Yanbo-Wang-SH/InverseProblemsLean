import InverseProblemsLean.Travel.RayConv

/-!
# The derivative of travel time with respect to the medium, from the ray geometry

Local (eventual in `t`) versions of `envelope` and `first_variation`, and the assembled
theorem: for media `n + t h`, the travel time `Γ(t)` from `x₀` to `x₁` is differentiable at
`t = 0` with derivative the X-ray transform `∫ h(γ₀)|γ₀'|` along the ray of `n`.  The geometric
inputs are now only: the exponential maps have continuous local inverses on a common open set
(no conjugate points), the rays stay in it, and the shooting problem for `n` has a unique
solution in a compact set containing the shooting solutions for `n + t h`.
-/

open Set Filter Topology Asymptotics MeasureTheory intervalIntegral InnerProductSpace Real
open scoped NNReal Gradient

namespace InverseProblemsLean.Travel

theorem envelope_ev {F g : ℝ → ℝ} {a : ℝ}
    (h : ∀ᶠ t in 𝓝 (0:ℝ), t * g t ≤ F t - F 0 ∧ F t - F 0 ≤ t * a)
    (hg : Tendsto g (𝓝 0) (𝓝 a)) : HasDerivAt F a 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, smul_eq_mul]
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), ‖F t - F 0 - t * a‖ ≤ ‖g t - a‖ * ‖t‖ := by
    filter_upwards [h] with t ht
    obtain ⟨h1, h2⟩ := ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    constructor
    · rcases le_total 0 t with ht | ht
      · nlinarith [neg_abs_le (g t - a), abs_nonneg (g t - a), abs_of_nonneg ht]
      · nlinarith [le_abs_self (g t - a), abs_nonneg (g t - a), abs_of_nonpos ht]
    · rcases le_total 0 t with ht | ht
      · nlinarith [abs_nonneg (g t - a), abs_of_nonneg ht]
      · nlinarith [abs_nonneg (g t - a), abs_of_nonpos ht]
  have hg0 : Tendsto (fun t => g t - a) (𝓝 0) (𝓝 0) := by
    simpa using hg.sub_const a
  refine IsLittleO.of_bound fun ε hε => ?_
  have := (hg0.eventually (Metric.ball_mem_nhds 0 hε))
  filter_upwards [this, hb] with t ht hbt
  have ht' : ‖g t - a‖ < ε := by simpa [dist_zero_right] using ht
  exact hbt.trans (mul_le_mul_of_nonneg_right ht'.le (norm_nonneg _))

theorem first_variation_ev {E : Type*} [NormedAddCommGroup E]
    {n h : E → ℝ} (hn : Continuous n) (hh : Continuous h)
    {A : Set ((ℝ → E) × (ℝ → E))} (hA : ∀ c ∈ A, Continuous c.1 ∧ Continuous c.2)
    {Γ : ℝ → ℝ} {γ γ' : ℝ → ℝ → E} (hγA : ∀ᶠ t in 𝓝 (0:ℝ), (γ t, γ' t) ∈ A)
    (hreal : ∀ᶠ t in 𝓝 (0:ℝ), Γ t = len (fun x => n x + t * h x) (γ t) (γ' t))
    (hmin : ∀ᶠ t in 𝓝 (0:ℝ), ∀ c ∈ A, Γ t ≤ len (fun x => n x + t * h x) c.1 c.2)
    (hconv : ∀ s ∈ Icc (0:ℝ) 1, Tendsto (fun t => γ t s) (𝓝 0) (𝓝 (γ 0 s)) ∧
      Tendsto (fun t => γ' t s) (𝓝 0) (𝓝 (γ' 0 s)))
    {B : ℝ} (hB : ∀ᶠ t in 𝓝 0, ∀ s ∈ Icc (0:ℝ) 1, |h (γ t s)| * ‖γ' t s‖ ≤ B) :
    HasDerivAt Γ (len h (γ 0) (γ' 0)) 0 := by
  have hL : ∀ t c c', (c, c') ∈ A →
      len (fun x => n x + t * h x) c c' = len n c c' + t * len h c c' :=
    fun t c c' hc => len_add n h t hn hh (hA _ hc).1 (hA _ hc).2
  have hA0 := hγA.self_of_nhds
  have hΓ0 : Γ 0 = len n (γ 0) (γ' 0) := by rw [hreal.self_of_nhds]; simp
  have hmin0 := hmin.self_of_nhds
  refine envelope_ev (g := fun t => len h (γ t) (γ' t)) ?_ ?_
  · filter_upwards [hγA, hreal, hmin] with t hAt hrt hmt
    refine ⟨?_, ?_⟩
    · have h1 := hmin0 _ hAt
      have h2 := hL t _ _ hAt
      simp only [zero_mul, add_zero] at h1
      rw [hrt, h2, hΓ0]
      have : len n (γ 0) (γ' 0) ≤ len n (γ t) (γ' t) := by rw [← hΓ0]; exact h1
      linarith
    · have h1 := hmt _ hA0
      rw [hL t _ _ hA0] at h1
      rw [hΓ0]; linarith
  · unfold len
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [hγA] with t ht
      exact ((hh.comp (hA _ ht).1).mul (continuous_norm.comp (hA _ ht).2)).aestronglyMeasurable
    · filter_upwards [hB] with t ht
      refine ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le zero_le_one] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_norm]
      exact ht s ⟨hs.1.le, hs.2⟩
    · refine ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le zero_le_one] at hs
      obtain ⟨c1, c2⟩ := hconv s ⟨hs.1.le, hs.2⟩
      exact ((hh.tendsto _).comp c1).mul ((continuous_norm.tendsto _).comp c2)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The travel time is differentiable in the medium, with derivative the X-ray transform.**
Media `n_t = n + t h`; `φ t` is the cut-off ray flow of `n_t` (e.g. from `flow_C1_of_cs`).
For `t` near `0`: `G t` is a continuous local inverse of the exponential map of `n_t` at `x₀`
on the open set `U ∋ x₁` (no conjugate points), and `v t` is the initial momentum of the ray
of `n_t` from `x₀` to `x₁`, which runs in `U`.  The `v t` stay in a compact set `Kc` in which
the shooting problem for `n` has a unique solution.  Then the travel time
`Γ(t) = ‖v t‖ / n_t(x₀)` satisfies `Γ'(0) = ∫₀¹ h(γ₀)|γ₀'|`, `γ₀` the ray of `n`. -/
theorem travel_time_deriv {n h : F → ℝ} (hn : ContDiff ℝ 3 n) (hh : ContDiff ℝ 3 h)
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
    (huniq : ∀ w ∈ Kc, (φ 0 1 (x₀, w)).1 = x₁ → w = v 0) :
    HasDerivAt (fun t => ‖v t‖ / (n x₀ + t * h x₀))
      (len h (fun s => (φ 0 s (x₀, v 0)).1) (fun s => (rayV n (φ 0 s (x₀, v 0))).1)) 0 := by
  set N : ℝ → F → ℝ := fun t x => n x + t * h x with hN
  have hN0 : N 0 = n := by funext x; simp [hN]
  have hNc : ∀ t, ContDiff ℝ 3 (N t) := fun t => hn.add (contDiff_const.mul hh)
  set γ : ℝ → ℝ → F := fun t s => (φ t s (x₀, v t)).1 with hγ
  set γ' : ℝ → ℝ → F := fun t s => (rayV (N t) (φ t s (x₀, v t))).1 with hγ'
  set A : Set ((ℝ → F) × (ℝ → F)) := {d | Continuous d.1 ∧ Continuous d.2 ∧
    (∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt d.1 (d.2 s) s) ∧ (∀ s ∈ Ioo (0:ℝ) 1, d.1 s ∈ U) ∧
    d.1 0 = x₀ ∧ d.1 1 = x₁} with hA
  have hpos0 : ∀ x, 0 < n x := fun x => by simpa using hpos.self_of_nhds x
  -- the rays of `n_t` are minimal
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
  -- continuous dependence on the medium
  have hφc' : ∀ t a, ContinuousOn (fun s => φ t s a) (Icc 0 1) :=
    fun t a => (hφc t a).continuousOn
  have hv1 : ∀ᶠ t in 𝓝 (0:ℝ), (φ t 1 (x₀, v t)).1 = x₁ := by
    filter_upwards [hshoot] with t ht using ht.2.1
  obtain ⟨-, hconv, hbd⟩ := rays_converge hn hpos0 (hh.of_le (by norm_num)) hc hcs hφ0 hφc' hφd
    x₀ x₁ hv1 hK hvK huniq
  -- along the rays the cut-off is `1`
  have hone : ∀ᶠ t in 𝓝 (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      (rayVc (fun x => n x + t * h x) c (φ t s (x₀, v t))).1 = γ' t s := by
    filter_upwards [hgeo, hshoot] with t hg hs s hs'
    have := (hg.2.1 (v t) hs.1 s hs').self_of_nhds
    simp [rayVc, this, hγ', hN]
  have hone0 := hone.self_of_nhds
  have hconv' : ∀ s ∈ Icc (0:ℝ) 1, Tendsto (fun t => γ t s) (𝓝 0) (𝓝 (γ 0 s)) ∧
      Tendsto (fun t => γ' t s) (𝓝 0) (𝓝 (γ' 0 s)) := by
    intro s hs
    refine ⟨(hconv s hs).1, ?_⟩
    have h2 := (hconv s hs).2
    have hl : (rayVc n c (φ 0 s (x₀, v 0))).1 = γ' 0 s := by
      have := hone0 s hs
      simpa using this
    rw [hl] at h2
    refine h2.congr' ?_
    filter_upwards [hone] with t ht using ht s hs
  obtain ⟨B, hB⟩ := hbd hh.continuous
  have hB' : ∀ᶠ t in 𝓝 (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, |h (γ t s)| * ‖γ' t s‖ ≤ B := by
    filter_upwards [hB, hone] with t ht ho s hs
    rw [← ho s hs]
    exact ht s hs
  have hfv := first_variation_ev (n := n) (h := h) hn.continuous hh.continuous
    (A := A) (fun d hd => ⟨hd.1, hd.2.1⟩) (Γ := fun t => ‖v t‖ / (n x₀ + t * h x₀))
    (γ := γ) (γ' := γ')
    (by filter_upwards [hray] with t ht using ht.1)
    (by filter_upwards [hray] with t ht using ht.2.1)
    (by filter_upwards [hray] with t ht using ht.2.2)
    hconv' hB'
  have hγ'0 : γ' 0 = fun s => (rayV n (φ 0 s (x₀, v 0))).1 := by
    funext s; simp [hγ', hN0]
  rw [hγ'0] at hfv
  exact hfv

end InverseProblemsLean.Travel
