import InverseProblemsLean.ODE.ParamCk
import InverseProblemsLean.ODE.Global

/-!
# Two-sided smooth flows of compactly supported smooth fields

`cs_flow`: for `V ∈ C_c^∞(F, F)` there is `G : ℝ → F → F` with `G 0 = id`, `(τ, q) ↦ G τ q` of
class `C^k` on `(-1, 1) × F` for every `k`, and `∂_τ G τ q = V (G τ q)`.  Built from the flows of
the parametrised fields `λ V` at time `1` (`flow_param_contDiff`) and the rescaling identity
`ψ(λ, c u) = ψ(cλ, u)`.
-/

open Set Filter Topology
open scoped NNReal ContDiff

namespace InverseProblemsLean.FIO

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- solutions of `x' = f(t, x)` with two-sided derivatives inside and a right derivative at `a` -/
lemma exists_solution_both {f : ℝ → F → F} (hfc : Continuous (Function.uncurry f)) {K : ℝ≥0}
    (hK : ∀ t, LipschitzWith K (f t)) {a b : ℝ} (hab : a ≤ b) (x0 : F) :
    ∃ x : ℝ → F, Continuous x ∧ x a = x0 ∧
      (∀ t ∈ Ico a b, HasDerivWithinAt x (f t (x t)) (Ici t) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt x (f t (x t)) t) := by
  obtain ⟨x, hxc, hx⟩ := ODE.exists_solution hfc hK hab x0
  have hc : Continuous fun s => f s (x s) := hfc.comp (continuous_id.prodMk hxc)
  refine ⟨x, hxc, by simpa using hx a ⟨le_rfl, hab⟩, fun t ht => ?_, fun t ht => ?_⟩
  · have hI := ((hc.integral_hasStrictDerivAt a t).hasDerivAt.const_add x0).hasDerivWithinAt
      (s := Icc a b)
    have h2 : HasDerivWithinAt x (f t (x t)) (Icc a b) t :=
      hI.congr (fun s hs => hx s hs) (hx t (Ico_subset_Icc_self ht))
    exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · have hI := (hc.integral_hasStrictDerivAt a t).hasDerivAt
    refine (hI.const_add x0).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hx s ⟨hs.1.le, hs.2.le⟩

/-- **two-sided smooth flow** of a compactly supported smooth field -/
theorem cs_flow {V : F → F} (hV : ContDiff ℝ ∞ V) (hs : HasCompactSupport V) :
    ∃ G : ℝ → F → F, (∀ q, G 0 q = q) ∧
      (∀ k : ℕ, ContDiffOn ℝ k (fun x : ℝ × F => G x.1 x.2) (Ioo (-1) 1 ×ˢ univ)) ∧
      (∀ q, ∀ τ ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun τ => G τ q) (V (G τ q)) τ) := by
  obtain ⟨K, hK⟩ := (hV.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).lipschitzWith_of_hasCompactSupport
    hs (by norm_num)
  have hVc : Continuous V := hV.continuous
  have hLip : ∀ l : ℝ, LipschitzWith (‖l‖₊ * K) fun z => l • V z := fun l =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_smul₀]; push_cast
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hK.dist_le_mul x y) (norm_nonneg _)
  have hsol : ∀ (l : ℝ) (a : F), ∃ x : ℝ → F, Continuous x ∧ x 0 = a ∧
      (∀ t ∈ Ico (0 : ℝ) 2, HasDerivWithinAt x (l • V (x t)) (Ici t) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 2, HasDerivAt x (l • V (x t)) t) := fun l a =>
    exists_solution_both (f := fun _ z => l • V z) (by fun_prop) (fun _ => hLip l) (by norm_num) a
  choose ψ hψc hψ0 hψw hψd using hsol
  -- rescaling
  have hres : ∀ (l c : ℝ) (a : F), 0 < c → c ≤ 2 → ψ l a c = ψ (c * l) a 1 := by
    intro l c a hc hc2
    have hU := ODE.sol_unique (hLip (c * l)) (T := 1) (f := fun u => ψ l a (c * u))
      (g := fun u => ψ (c * l) a u)
      ((hψc l a).comp (continuous_const.mul continuous_id)).continuousOn
      (fun u hu => by
        have h1 := hψw l a (c * u) ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
        have h2 : HasDerivWithinAt (fun u : ℝ => c * u) c (Ici u) u := by
          simpa using (hasDerivWithinAt_id u (Ici u)).const_mul c
        have h3 := h1.scomp_of_eq u h2 (fun v hv => by simp only [mem_Ici] at hv ⊢; nlinarith) rfl
        rw [smul_smul] at h3; exact h3)
      (hψc (c * l) a).continuousOn
      (fun u hu => hψw (c * l) a u ⟨hu.1, by linarith [hu.2]⟩)
      (by simp [hψ0]) 1 ⟨zero_le_one, le_rfl⟩
    simpa using hU
  have hsm : ∀ k : ℕ, ContDiffOn ℝ k (fun x : ℝ × F => ψ x.1 x.2 1) (Ioo (-1) 1 ×ˢ univ) := by
    intro k
    have hW : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) (fun q : ℝ × F => q.1 • V q.2) (Ioo (-3) 3 ×ˢ univ) :=
      (contDiff_fst.smul ((hV.of_le (by exact_mod_cast le_top)).comp contDiff_snd)).contDiffOn
    have h := ODE.flow_param_contDiff k (V := fun τ z => τ • V z) (r := 3) (by norm_num) hW hs.isCompact
      (fun τ z hz => by rw [image_eq_zero_of_notMem_tsupport hz, smul_zero]) (T := 2) (by norm_num)
      (φ := fun τ s a => ψ τ a s) (fun τ a => hψ0 τ a) (fun τ a => hψc τ a) (fun τ a => hψw τ a) 1 ⟨zero_le_one, by norm_num⟩
    convert h using 3 <;> norm_num
  refine ⟨fun τ q => ψ τ q 1, fun q => ?_, fun k => ?_, fun q τ hτ => ?_⟩
  · -- `ψ 0 · q` is constant
    have hU := ODE.sol_unique (hLip 0) (T := 1) (f := fun u => ψ 0 q u) (g := fun _ => q)
      (hψc 0 q).continuousOn (fun u hu => by
        have := hψw 0 q u ⟨hu.1, by linarith [hu.2]⟩; simpa using this)
      continuousOn_const (fun u _ => by simpa using hasDerivWithinAt_const u (Ici u) q)
      (hψ0 0 q) 1 ⟨zero_le_one, le_rfl⟩
    simpa using hU
  · exact hsm k
  · have hne : ∀ τ0 : ℝ, τ0 ≠ 0 → HasDerivAt (fun τ => ψ τ q 1) (V (ψ τ0 q 1)) τ0 := by
      intro τ0 h0
      have hev : (fun τ => ψ τ q 1) =ᶠ[𝓝 τ0] fun τ => ψ τ0 q (τ / τ0) := by
        have hc : Tendsto (fun τ => τ / τ0) (𝓝 τ0) (𝓝 1) := by
          simpa [div_self h0] using (tendsto_id (x := 𝓝 τ0)).div_const τ0
        filter_upwards [hc (Ioo_mem_nhds (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 2))] with τ hτ
        have := hres τ0 (τ / τ0) q hτ.1 hτ.2.le
        rw [this, div_mul_cancel₀ τ h0]
      have hd := hψd τ0 q 1 ⟨one_pos, by norm_num⟩
      have h2 : HasDerivAt (fun τ => τ / τ0) (1 / τ0) τ0 := by
        simpa using (hasDerivAt_id τ0).div_const τ0
      have hd' : HasDerivAt (ψ τ0 q) (τ0 • V (ψ τ0 q 1)) (τ0 / τ0) := by rw [div_self h0]; exact hd
      have hcomp := HasDerivAt.scomp (h := fun τ => τ / τ0) τ0 hd' h2
      rw [smul_smul, one_div_mul_cancel h0, one_smul] at hcomp
      exact hcomp.congr_of_eventuallyEq hev
    by_cases h0 : τ = 0
    · subst h0
      set g : ℝ → F := fun τ => ψ τ q 1
      have hg1 : ContDiffOn ℝ 1 g (Ioo (-1) 1) :=
        (hsm 1).comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun τ hτ => ⟨hτ, mem_univ _⟩)
      have hm : Ioo (-1 : ℝ) 1 ∈ 𝓝 0 := Ioo_mem_nhds (by norm_num) (by norm_num)
      have hdiff : DifferentiableAt ℝ g 0 :=
        (hg1.differentiableOn (by norm_num)).differentiableAt hm
      have hgc : ContinuousAt g 0 := hdiff.continuousAt
      have hcont : ContinuousOn (deriv g) (Ioo (-1) 1) :=
        hg1.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
      have h1 : Tendsto (deriv g) (𝓝[≠] 0) (𝓝 (deriv g 0)) :=
        (hcont.continuousAt hm).tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun τ => V (g τ)) (𝓝[≠] 0) (𝓝 (V (g 0))) :=
        ((hVc.continuousAt).comp hgc).tendsto.mono_left nhdsWithin_le_nhds
      have h3 : deriv g =ᶠ[𝓝[≠] 0] fun τ => V (g τ) := by
        filter_upwards [self_mem_nhdsWithin] with τ hτ using (hne τ hτ).deriv
      have hval : deriv g 0 = V (g 0) := tendsto_nhds_unique (h1.congr' h3) h2
      rw [← hval]; exact hdiff.hasDerivAt
    · exact hne τ h0

end InverseProblemsLean.FIO
