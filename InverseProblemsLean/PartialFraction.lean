/-
  部分分式唯一性：
  若 |a_n| → ∞、a_n 两两不同且非零、∑|b_n|/|a_n| < ∞，并且
      θ/z = ∑ b_n/(z + a_n)
  在某个非空开集 V 上成立，则所有 b_n = 0 且 θ = 0。
  证明：右端在 ℂ \ ({0} ∪ {-a_n}) 上解析（局部一致收敛），该集合连通（可数集之补），
  由恒等定理恒等式处处成立；在 -a_m 处比较留数得 b_m = 0。
-/
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open Filter Topology Metric Set

namespace InverseProblemsLean.PartialFraction

variable {a : ℕ → ℂ} (ha : Tendsto (fun n => ‖a n‖) atTop atTop)
include ha

lemma norm_le_add (z w : ℂ) : ‖w‖ ≤ ‖z + w‖ + ‖z‖ := by
  calc ‖w‖ = ‖(z + w) - z‖ := by rw [add_sub_cancel_left]
    _ ≤ _ := norm_sub_le _ _

/-- 极点分离：在 z 处，满足 P 的极点与 z 的距离一致有正下界。 -/
lemma exists_sep (z : ℂ) (P : ℕ → Prop) (hz : ∀ n, P n → z + a n ≠ 0) :
    ∃ ρ > 0, ∀ n, P n → ρ ≤ ‖z + a n‖ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.eventually_ge_atTop (‖z‖ + 1))
  have hbig : ∀ n ≥ N, 1 ≤ ‖z + a n‖ := by
    intro n hn
    have h1 := hN n hn
    have h2 := norm_le_add ha z (a n)
    linarith
  classical
  set s := (Finset.range N).filter P
  by_cases hs : s.Nonempty
  · obtain ⟨n0, hn0, hmin⟩ := s.exists_min_image (fun n => ‖z + a n‖) hs
    have hn0P : P n0 := (Finset.mem_filter.mp hn0).2
    have hpos : 0 < ‖z + a n0‖ := norm_pos_iff.mpr (hz n0 hn0P)
    refine ⟨min 1 ‖z + a n0‖, lt_min one_pos hpos, fun n hn => ?_⟩
    by_cases hnN : n < N
    · exact (min_le_right _ _).trans
        (hmin n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, hn⟩))
    · exact (min_le_left _ _).trans (hbig n (not_lt.mp hnN))
  · refine ⟨1, one_pos, fun n hn => ?_⟩
    by_cases hnN : n < N
    · exact absurd ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, hn⟩⟩ hs
    · exact hbig n (not_lt.mp hnN)

variable {b : ℕ → ℂ} (hb : Summable (fun n => ‖b n‖ / ‖a n‖))
include hb

lemma summable_bound (z : ℂ) : Summable (fun n => 2 * ‖b n‖ / ‖z + a n‖) := by
  refine Summable.of_norm_bounded_eventually (hb.mul_left 4) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ha.eventually_ge_atTop (2 * ‖z‖), ha.eventually_gt_atTop 0] with n hn hpos
  have h1 := norm_le_add ha z (a n)
  have h2pos : 0 < ‖z + a n‖ := by linarith
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ h2pos]
  have h3 : 4 * (‖b n‖ / ‖a n‖) * (‖a n‖ / 2) = 2 * ‖b n‖ := by field_simp; ring
  have h4 : 4 * (‖b n‖ / ‖a n‖) * (‖a n‖ / 2) ≤ 4 * (‖b n‖ / ‖a n‖) * ‖z + a n‖ := by
    gcongr; linarith
  linarith

lemma summable_div (z : ℂ) (hz : ∀ n, b n ≠ 0 → z + a n ≠ 0) :
    Summable (fun n => b n / (z + a n)) := by
  refine Summable.of_norm_bounded (summable_bound ha hb z) fun n => ?_
  by_cases hbn : b n = 0
  · simp [hbn]
  · have hpos : 0 < ‖z + a n‖ := norm_pos_iff.mpr (hz n hbn)
    rw [norm_div, div_le_div_iff_of_pos_right hpos]
    linarith [norm_nonneg (b n)]

/-- 级数 `∑ b_n/(w + a_n)` 在不是（有效）极点的点处解析。 -/
lemma analyticAt_tsum (z : ℂ) (hz : ∀ n, b n ≠ 0 → z + a n ≠ 0) :
    AnalyticAt ℂ (fun w => ∑' n, b n / (w + a n)) z := by
  obtain ⟨ρ, hρ, hsep⟩ := exists_sep ha z (fun n => b n ≠ 0) hz
  have hd : DifferentiableOn ℂ (fun w => ∑' n, b n / (w + a n)) (ball z (ρ / 2)) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (F := fun n w => b n / (w + a n))
      (summable_bound ha hb z) (fun n => ?_) isOpen_ball (fun n w hw => ?_)
    · by_cases hbn : b n = 0
      · simp only [hbn, zero_div]; exact differentiableOn_const 0
      · intro w hw
        have hne : w + a n ≠ 0 := by
          intro h0
          have h1 := hsep n hbn
          rw [mem_ball, dist_eq_norm] at hw
          have : ‖z + a n‖ ≤ ‖w - z‖ := by
            have e : z + a n = -(w - z) + (w + a n) := by ring
            rw [e, show (w + a n) = 0 from h0, add_zero, norm_neg]
          linarith
        exact ((differentiableAt_id.add_const (a n)).inv hne).const_mul (b n)
          |>.differentiableWithinAt |>.congr (fun y _ => div_eq_mul_inv _ _) (div_eq_mul_inv _ _)
    · by_cases hbn : b n = 0
      · simp [hbn]
      · have h1 := hsep n hbn
        rw [mem_ball, dist_eq_norm] at hw
        have hlow : ‖z + a n‖ ≤ ‖w + a n‖ + ‖w - z‖ := by
          calc ‖z + a n‖ = ‖(w + a n) - (w - z)‖ := by congr 1; ring
            _ ≤ _ := norm_sub_le _ _
        have hpos : 0 < ‖z + a n‖ := by linarith
        have hwpos : 0 < ‖w + a n‖ := by linarith
        rw [norm_div, div_le_div_iff₀ hwpos hpos]
        nlinarith [norm_nonneg (b n)]
  exact hd.analyticAt (ball_mem_nhds z (by linarith))

/-- **部分分式唯一性**（只需恒等式在某个正则点 z₀ 的去心邻域中频繁成立，例如在一条线段上）。 -/
theorem partial_fraction_unique_freq (θ : ℂ) (ha_inj : Function.Injective a) (ha0 : ∀ n, a n ≠ 0)
    {z0 : ℂ} (hz0 : z0 ≠ 0 ∧ ∀ n, z0 + a n ≠ 0)
    (hfreq0 : ∃ᶠ z in 𝓝[≠] z0, θ / z = ∑' n, b n / (z + a n)) :
    (∀ n, b n = 0) ∧ θ = 0 := by
  obtain ⟨U, hUdef⟩ : ∃ U : Set ℂ, U = (insert 0 (range fun n => -a n))ᶜ := ⟨_, rfl⟩
  have hUmem : ∀ z, z ∈ U ↔ z ≠ 0 ∧ ∀ n, z + a n ≠ 0 := by
    intro z
    rw [hUdef]
    simp only [mem_compl_iff, mem_insert_iff, mem_range, not_or, not_exists]
    constructor
    · rintro ⟨h0, h⟩; exact ⟨h0, fun n hn => h n (by linear_combination -hn)⟩
    · rintro ⟨h0, h⟩; exact ⟨h0, fun n hn => h n (by linear_combination -hn)⟩
  have hUconn : IsPreconnected U := by
    rw [hUdef]
    refine (Set.Countable.isConnected_compl_of_one_lt_rank ?_ ?_).isPreconnected
    · rw [Complex.rank_real_complex]; norm_num
    · exact (countable_range _).insert 0
  have hfan : AnalyticOnNhd ℂ (fun z => θ / z - ∑' n, b n / (z + a n)) U := by
    intro z hz
    rw [hUmem] at hz
    exact (analyticAt_const.div analyticAt_id hz.1).sub
      (analyticAt_tsum ha hb z (fun n _ => hz.2 n))
  have hz0U : z0 ∈ U := (hUmem z0).mpr hz0
  have hfreq : ∃ᶠ z in 𝓝[≠] z0, (fun z => θ / z - ∑' n, b n / (z + a n)) z = 0 :=
    hfreq0.mono fun z hz => by simp only [hz, sub_self]
  have hzero := hfan.eqOn_zero_of_preconnected_of_frequently_eq_zero hUconn hz0U hfreq
  have hb0 : ∀ m, b m = 0 := by
    intro m
    obtain ⟨b', hb'⟩ : ∃ b' : ℕ → ℂ, b' = Function.update b m 0 := ⟨_, rfl⟩
    have hb'sum : Summable (fun n => ‖b' n‖ / ‖a n‖) := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hb
      by_cases h : n = m
      · rw [hb', Function.update_apply, if_pos h, norm_zero, zero_div]; positivity
      · rw [hb', Function.update_apply, if_neg h]
    have hb'm : ∀ n, b' n ≠ 0 → n ≠ m := by
      rintro n hn rfl; apply hn; rw [hb', Function.update_apply, if_pos rfl]
    have hg : AnalyticAt ℂ (fun w => ∑' n, b' n / (w + a n)) (-a m) := by
      refine analyticAt_tsum ha hb'sum (-a m) (fun n hn => ?_)
      intro h; apply hb'm n hn; apply ha_inj
      show a n = a m
      linear_combination h
    have hsplit : ∀ z ∈ U, b m = (z + a m) * (θ / z - ∑' n, b' n / (z + a n)) := by
      intro z hz
      rw [hUmem] at hz
      have hs : Summable (fun n => b n / (z + a n)) := summable_div ha hb z (fun n _ => hz.2 n)
      have hsum : ∑' n, b n / (z + a n) = b m / (z + a m) + ∑' n, b' n / (z + a n) := by
        rw [Summable.tsum_eq_add_tsum_ite' (f := fun n => b n / (z + a n)) m (hs.update m 0)]
        congr 1
        refine tsum_congr fun n => ?_
        by_cases h : n = m
        · subst h; simp [hb']
        · simp [hb', h]
      have h0 : θ / z - ∑' n, b n / (z + a n) = 0 := hzero ((hUmem z).mpr hz)
      rw [hsum] at h0
      have hzm : z + a m ≠ 0 := hz.2 m
      have h1 : b m / (z + a m) = θ / z - ∑' n, b' n / (z + a n) := by linear_combination -h0
      rw [← h1]; field_simp
    obtain ⟨ρ, hρ, hsep⟩ := exists_sep ha (-a m) (fun n => n ≠ m) (fun n hn h => hn
      (ha_inj (show a n = a m by linear_combination h)))
    have ham : 0 < ‖a m‖ := norm_pos_iff.mpr (ha0 m)
    have hev : ∀ᶠ z in 𝓝[≠] (-a m), z ∈ U := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [ball_mem_nhds (-a m) (lt_min hρ ham)] with z hz hne
      rw [mem_ball, dist_eq_norm, lt_min_iff] at hz
      rw [hUmem]
      refine ⟨fun h0 => ?_, fun n => ?_⟩
      · rw [h0, zero_sub, neg_neg] at hz; linarith [hz.2]
      · by_cases hnm : n = m
        · subst hnm; intro h; apply hne; show z = -a n; linear_combination h
        · intro h
          have h1 := hsep n hnm
          have : -a m + a n = -(z - -a m) := by linear_combination h
          rw [this, norm_neg] at h1
          linarith [hz.1]
    have hcont : ContinuousAt (fun z => (z + a m) * (θ / z - ∑' n, b' n / (z + a n))) (-a m) :=
      (continuousAt_id.add continuousAt_const).mul
        ((continuousAt_const.div continuousAt_id (neg_ne_zero.mpr (ha0 m))).sub hg.continuousAt)
    have hlim : Tendsto (fun z => (z + a m) * (θ / z - ∑' n, b' n / (z + a n)))
        (𝓝[≠] (-a m)) (𝓝 0) := by
      have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {-a m}ᶜ))
      simpa using this
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [hev] with z hz
    exact hsplit z hz
  refine ⟨hb0, ?_⟩
  have hne : ∀ᶠ z in 𝓝[≠] z0, z ≠ 0 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz0.1)
  obtain ⟨z, hz, hz0'⟩ := (hfreq0.and_eventually hne).exists
  simp only [hb0, zero_div, tsum_zero] at hz
  exact (div_eq_zero_iff.mp hz).resolve_right hz0'


/-- **部分分式唯一性**。 -/
theorem partial_fraction_unique (θ : ℂ) (ha_inj : Function.Injective a) (ha0 : ∀ n, a n ≠ 0)
    {V : Set ℂ} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVU : ∀ z ∈ V, z ≠ 0 ∧ ∀ n, z + a n ≠ 0)
    (heq : ∀ z ∈ V, θ / z = ∑' n, b n / (z + a n)) :
    (∀ n, b n = 0) ∧ θ = 0 := by
  obtain ⟨z0, hz0⟩ := hVne
  refine partial_fraction_unique_freq ha hb θ ha_inj ha0 (hVU z0 hz0) ?_
  refine Filter.Eventually.frequently ?_
  exact (Filter.eventually_of_mem (hV.mem_nhds hz0) heq).filter_mono nhdsWithin_le_nhds

/-- 恒等式只需在正实轴上成立（若诸 `-a_n` 都不是正实数）。 -/
theorem partial_fraction_unique_pos (θ : ℂ) (ha_inj : Function.Injective a) (ha0 : ∀ n, a n ≠ 0)
    (hpos : ∀ n (r : ℝ), 0 < r → (r : ℂ) + a n ≠ 0)
    (heq : ∀ r : ℝ, 0 < r → θ / r = ∑' n, b n / ((r : ℂ) + a n)) :
    (∀ n, b n = 0) ∧ θ = 0 := by
  refine partial_fraction_unique_freq ha hb θ ha_inj ha0 (z0 := 1)
    ⟨one_ne_zero, fun n => by simpa using hpos n 1 one_pos⟩ ?_
  set u : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1)
  have hu0 : ∀ n, 0 < u n := fun n => by positivity
  have hu1 : ∀ n, (u n : ℂ) ≠ 1 := fun n h => by
    have : u n = 1 := by exact_mod_cast h
    simp only [u] at this
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hlim : Tendsto (fun n => (u n : ℂ)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hu1⟩
    have h1 : Tendsto u atTop (𝓝 1) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (1 : ℝ)
      simpa [u] using this
    have := (Complex.continuous_ofReal.tendsto 1).comp h1
    simpa [Function.comp_def] using this
  exact hlim.frequently (Frequently.of_forall fun n => heq (u n) (hu0 n))

end InverseProblemsLean.PartialFraction
