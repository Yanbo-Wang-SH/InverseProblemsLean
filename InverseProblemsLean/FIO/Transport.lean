import InverseProblemsLean.FIO.Lag

/-!
# Transport equations along the characteristics

`transport`: given the characteristics `X(τ, z, η)` (velocity `V`) with inverse `Z(τ, x, η)` and
smooth `γ, f` on `(−T, T) × B(x₀, r) × annO`, there are `T' > 0` and a smooth `B` on
`(−T', T') × B(x₀, r/4) × annO` with `B(0) = b₀` and `∂_τ B + D_x B · V = γ B + f`.
`B(τ, x, η) = β(Z(τ,x,η), η, τ)`, `β` the solution of the linear ODE along `X` (`lagB`).
-/

open Set Filter Topology Metric
open scoped ContDiff InnerProductSpace

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- the tube bound for the characteristics -/
lemma char_tube {Xc : ℝ → E → E → E}
    (hXs : ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => Xc w.1 w.2.1 w.2.2) (Ioo (-1) 1 ×ˢ univ))
    (hX0 : ∀ z η, Xc 0 z η = z) (x0 : E) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T' : ℝ, 0 < T' ∧ T' < 1 ∧ ∀ s ∈ Icc (-T') T', ∀ z ∈ closedBall x0 R, ∀ η ∈ (annA : Set E),
      ‖Xc s z η - z‖ < δ := by
  have hK : IsCompact (closedBall x0 R ×ˢ (annA : Set E)) := (isCompact_closedBall x0 R).prod isCompact_annA
  have hloc : ∀ q ∈ closedBall x0 R ×ˢ (annA : Set E),
      ∀ᶠ w : ℝ × (E × E) in 𝓝 ((0 : ℝ), q), ‖Xc w.1 w.2.1 w.2.2 - w.2.1‖ < δ := by
    intro q _
    have hc : ContinuousAt (fun w : ℝ × (E × E) => ‖Xc w.1 w.2.1 w.2.2 - w.2.1‖) ((0 : ℝ), q) := by
      have h1 : ContinuousAt (fun w : ℝ × (E × E) => Xc w.1 w.2.1 w.2.2) ((0 : ℝ), q) :=
        hXs.continuousOn.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨by norm_num, mem_univ _⟩)
      exact (h1.sub (continuous_fst.comp continuous_snd).continuousAt).norm
    exact hc.eventually (gt_mem_nhds (by simp [hX0, hδ]))
  have htube := hK.eventually_forall_of_forall_eventually
    (P := fun (s : ℝ) (q : E × E) => ‖Xc s q.1 q.2 - q.1‖ < δ) hloc
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 htube
  refine ⟨min (1 / 2) (ε / 2), lt_min (by norm_num) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun s hs z hz η hη => ?_⟩
  refine hεP ?_ (z, η) ⟨hz, hη⟩
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith [hs.1, hs.2, min_le_right (1 / 2 : ℝ) (ε / 2)]

/-- **the transport equation** -/
theorem transport {x0 : E} {R r T₁ T : ℝ} (hr : 0 < r) (hrR : r ≤ R / 2) (hT : 0 < T) (hTT : T ≤ T₁)
    {Xc Zc Vf : ℝ → E → E → E}
    (hXs : ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => Xc w.1 w.2.1 w.2.2) (Ioo (-1) 1 ×ˢ univ))
    (hZs : ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => Zc w.1 w.2.1 w.2.2)
      (Ioo (-T₁) T₁ ×ˢ (ball x0 (R / 2) ×ˢ annO)))
    (hX0 : ∀ z η, Xc 0 z η = z)
    (hsol : ∀ τ ∈ Ioo (-T₁) T₁, ∀ x ∈ ball x0 (R / 2), ∀ η ∈ (annO : Set E),
      Zc τ x η ∈ ball x0 R ∧ Xc τ (Zc τ x η) η = x)
    (hinvd : ∀ τ ∈ Ioo (-T₁) T₁, ∀ η ∈ (annO : Set E), ∀ z ∈ closedBall x0 R, Xc τ z η ∈ ball x0 (R / 2) →
      Zc τ (Xc τ z η) η = z ∧ HasDerivAt (fun s => Xc s z η) (Vf τ (Xc τ z η) η) τ)
    {γ f : ℝ → E → E → ℂ}
    (hγ : ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => γ w.1 w.2.1 w.2.2) (Ioo (-T) T ×ˢ (ball x0 r ×ˢ annO)))
    (hf : ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => f w.1 w.2.1 w.2.2) (Ioo (-T) T ×ˢ (ball x0 r ×ˢ annO)))
    {b0 : E → E → ℂ} (hb : ContDiffOn ℝ ∞ (fun w : E × E => b0 w.1 w.2) (ball x0 r ×ˢ annO)) :
    ∃ T' : ℝ, 0 < T' ∧ T' ≤ T ∧ ∃ B : ℝ → E → E → ℂ,
      ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => B w.1 w.2.1 w.2.2) (Ioo (-T') T' ×ˢ (ball x0 (r / 4) ×ˢ annO)) ∧
      (∀ x ∈ ball x0 (r / 4), ∀ η ∈ (annO : Set E), B 0 x η = b0 x η) ∧
      (∀ τ ∈ Ioo (-T') T', ∀ x ∈ ball x0 (r / 4), ∀ η ∈ (annO : Set E),
        fderiv ℝ (fun w : ℝ × E => B w.1 w.2 η) (τ, x) ((1 : ℝ), Vf τ x η) =
          γ τ x η * B τ x η + f τ x η) := by
  obtain ⟨T0, hT0, hT01, htube⟩ := char_tube hXs hX0 x0 R (δ := r / 4) (by positivity)
  set T' := min T0 T
  have hT' : 0 < T' := lt_min hT0 hT
  have hT'T : T' ≤ T := min_le_right _ _
  have hT'0 : T' ≤ T0 := min_le_left _ _
  have hTT1 : T' ≤ T₁ := hT'T.trans hTT
  set u : Set (E × E) := ball x0 (r / 2) ×ˢ annO
  have hu : IsOpen u := isOpen_ball.prod isOpen_annO
  set γL : E × E → ℝ → ℂ := fun h s => γ s (Xc s h.1 h.2) h.2
  set fL : E × E → ℝ → ℂ := fun h s => f s (Xc s h.1 h.2) h.2
  set b0L : E × E → ℂ := fun h => b0 h.1 h.2
  have hIcc : ∀ s ∈ Ioo (-T') T', s ∈ Icc (-T0) T0 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hzR : ∀ z ∈ ball x0 (r / 2), z ∈ closedBall x0 R := fun z hz =>
    ball_subset_closedBall (ball_subset_ball (by linarith) hz)
  -- characteristics from `u` stay in `B(x₀, 3r/4)`
  have hstay : ∀ s ∈ Ioo (-T') T', ∀ z ∈ ball x0 (r / 2), ∀ η ∈ (annO : Set E),
      Xc s z η ∈ ball x0 (3 * r / 4) := by
    intro s hs z hz η hη
    have h1 := htube s (hIcc s hs) z (hzR z hz) η (annO_sub_annA hη)
    rw [mem_ball, dist_eq_norm] at hz ⊢
    calc ‖Xc s z η - x0‖ = ‖(Xc s z η - z) + (z - x0)‖ := by congr 1; abel
      _ ≤ ‖Xc s z η - z‖ + ‖z - x0‖ := norm_add_le _ _
      _ < r / 4 + r / 2 := by linarith
      _ = 3 * r / 4 := by ring
  have hm : ContDiffOn ℝ ∞ (fun w : (E × E) × ℝ => ((w.2, (Xc w.2 w.1.1 w.1.2, w.1.2)) : ℝ × (E × E)))
      (u ×ˢ Ioo (-T') T') := by
    have h1 : ContDiffOn ℝ ∞ (fun w : (E × E) × ℝ => Xc w.2 w.1.1 w.1.2) (u ×ˢ Ioo (-T') T') := by
      have hmm : ContDiff ℝ ∞ (fun w : (E × E) × ℝ => ((w.2, (w.1.1, w.1.2)) : ℝ × (E × E))) := by fun_prop
      refine hXs.comp hmm.contDiffOn ?_
      rintro ⟨h, s⟩ ⟨-, hs⟩
      exact ⟨⟨by linarith [hs.1, hT01, hT'0], by linarith [hs.2, hT01, hT'0]⟩, mem_univ _⟩
    exact contDiffOn_snd.prodMk (h1.prodMk (contDiffOn_fst.snd))
  have hmaps : MapsTo (fun w : (E × E) × ℝ => ((w.2, (Xc w.2 w.1.1 w.1.2, w.1.2)) : ℝ × (E × E)))
      (u ×ˢ Ioo (-T') T') (Ioo (-T) T ×ˢ (ball x0 r ×ˢ annO)) := by
    rintro ⟨⟨z, η⟩, s⟩ ⟨⟨hz, hη⟩, hs⟩
    refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_, hη⟩
    exact ball_subset_ball (by linarith) (hstay s hs z hz η hη)
  have hγL : ContDiffOn ℝ ∞ (fun w : (E × E) × ℝ => γL w.1 w.2) (u ×ˢ Ioo (-T') T') :=
    hγ.comp hm hmaps
  have hfL : ContDiffOn ℝ ∞ (fun w : (E × E) × ℝ => fL w.1 w.2) (u ×ˢ Ioo (-T') T') :=
    hf.comp hm hmaps
  have hbL : ContDiffOn ℝ ∞ b0L u := hb.mono fun h hh => ⟨ball_subset_ball (by linarith) hh.1, hh.2⟩
  have hβ := lag_contDiffOn hu hγL hfL hbL
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ → E → E → ℂ, B = fun τ x η => lagB γL fL b0L (Zc τ x η, η) τ := ⟨_, rfl⟩
  -- where `Z` lands
  have hZin : ∀ τ ∈ Ioo (-T') T', ∀ x ∈ ball x0 (r / 4), ∀ η ∈ (annO : Set E),
      Zc τ x η ∈ ball x0 (r / 2) ∧ Xc τ (Zc τ x η) η = x := by
    intro τ hτ x hx η hη
    have hτ1 : τ ∈ Ioo (-T₁) T₁ := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hxR : x ∈ ball x0 (R / 2) := ball_subset_ball (by linarith) hx
    obtain ⟨hZ, hXZ⟩ := hsol τ hτ1 x hxR η hη
    refine ⟨?_, hXZ⟩
    have h1 := htube τ (hIcc τ hτ) _ (ball_subset_closedBall hZ) η (annO_sub_annA hη)
    rw [hXZ] at h1
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖Zc τ x η - x0‖ = ‖(x - x0) - (x - Zc τ x η)‖ := by congr 1; abel
      _ ≤ ‖x - x0‖ + ‖x - Zc τ x η‖ := norm_sub_le _ _
      _ < r / 4 + r / 4 := by linarith
      _ = r / 2 := by ring
  set D2 : Set (ℝ × (E × E)) := Ioo (-T') T' ×ˢ (ball x0 (r / 4) ×ˢ annO)
  have hD2 : IsOpen D2 := isOpen_Ioo.prod (isOpen_ball.prod isOpen_annO)
  have hBs : ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => B w.1 w.2.1 w.2.2) D2 := by
    have hn : ContDiffOn ℝ ∞ (fun w : ℝ × (E × E) => (((Zc w.1 w.2.1 w.2.2, w.2.2), w.1) : (E × E) × ℝ)) D2 := by
      refine ((hZs.mono ?_).prodMk contDiffOn_snd.snd).prodMk contDiffOn_fst
      rintro ⟨τ, x, η⟩ ⟨hτ, hx, hη⟩
      exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ball_subset_ball (by linarith) hx, hη⟩
    have hmp : MapsTo (fun w : ℝ × (E × E) => (((Zc w.1 w.2.1 w.2.2, w.2.2), w.1) : (E × E) × ℝ)) D2
        (u ×ˢ Ioo (-T') T') := by
      rintro ⟨τ, x, η⟩ ⟨hτ, hx, hη⟩
      exact ⟨⟨(hZin τ hτ x hx η hη).1, hη⟩, hτ⟩
    have := hβ.comp hn hmp
    rw [hBdef]
    exact this
  refine ⟨T', hT', hT'T, B, hBs, fun x hx η hη => ?_, fun τ hτ x hx η hη => ?_⟩
  · have h0 : (0 : ℝ) ∈ Ioo (-T₁) T₁ := ⟨by linarith, by linarith⟩
    have hxR : x ∈ closedBall x0 R := ball_subset_closedBall (ball_subset_ball (by linarith) hx)
    have hxb : Xc 0 x η ∈ ball x0 (R / 2) := by rw [hX0]; exact ball_subset_ball (by linarith) hx
    have hZ0 := (hinvd 0 h0 η hη x hxR hxb).1
    rw [hX0] at hZ0
    rw [hBdef]; simp only [hZ0, lag_zero]; rfl
  · obtain ⟨hZb, hXZ⟩ := hZin τ hτ x hx η hη
    set z := Zc τ x η
    set c : ℝ → E := fun s => Xc s z η
    have hcs : ∀ s ∈ Ioo (-T') T', Zc s (c s) η = z ∧ HasDerivAt c (Vf s (c s) η) s := by
      intro s hs
      have hs1 : s ∈ Ioo (-T₁) T₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact hinvd s hs1 η hη z (hzR z hZb) (ball_subset_ball (by linarith) (hstay s hs z hZb η hη))
    -- along the characteristic
    have hval : ∀ s ∈ Ioo (-T') T', B s (c s) η = lagB γL fL b0L (z, η) s := fun s hs => by
      rw [hBdef]; simp only [(hcs s hs).1]
    have hdβ := lag_hasDerivAt (b0 := b0L) hu hγL hfL (h := (z, η)) ⟨hZb, hη⟩ hτ
    set Ψ : ℝ × E → ℂ := fun w => B w.1 w.2 η
    have hΨd : DifferentiableAt ℝ Ψ (τ, x) := by
      have h1 : ContDiffAt ℝ ∞ (fun w : ℝ × (E × E) => B w.1 w.2.1 w.2.2) (τ, (x, η)) :=
        hBs.contDiffAt (hD2.mem_nhds ⟨hτ, hx, hη⟩)
      have h2 : DifferentiableAt ℝ (fun w : ℝ × E => ((w.1, (w.2, η)) : ℝ × (E × E))) (τ, x) := by fun_prop
      exact (h1.differentiableAt (by simp)).comp (τ, x) h2
    have hc2 : HasDerivAt (fun s => ((s, c s) : ℝ × E)) ((1 : ℝ), Vf τ x η) τ := by
      have := (hasDerivAt_id τ).prodMk (hcs τ hτ).2
      rw [show c τ = x from hXZ] at this
      exact this
    have hΨ' : HasFDerivAt Ψ (fderiv ℝ Ψ (τ, x)) ((τ, c τ) : ℝ × E) := by
      rw [show c τ = x from hXZ]; exact hΨd.hasFDerivAt
    have h1 := hΨ'.comp_hasDerivAt τ hc2
    have h2 : HasDerivAt (fun s => Ψ (s, c s)) (γL (z, η) τ * lagB γL fL b0L (z, η) τ + fL (z, η) τ) τ :=
      hdβ.congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs using hval s hs)
    have heq := h1.unique h2
    rw [heq]
    have hv := hval τ hτ
    rw [show c τ = x from hXZ] at hv
    rw [hv]
    show γ τ (Xc τ z η) η * _ + f τ (Xc τ z η) η = _
    rw [hXZ]

end InverseProblemsLean.FIO
