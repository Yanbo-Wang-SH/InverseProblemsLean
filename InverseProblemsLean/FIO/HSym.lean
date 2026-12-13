import InverseProblemsLean.FIO.HomSym

/-!
# Classical amplitudes: sums of homogeneous terms, with parameters

`HSym U μ a`: `a` smooth on `U × E`, `a(p, ξ) = 0` for `|ξ| < 1`, and for `t ≥ T₀`, `1/2 < |η| < 2`,
`a(p, tη) = Σⱼ t^{μⱼ} Hⱼ(p, η)` with `μⱼ ≤ μ` and `Hⱼ` smooth.  Closed under sums, products,
smooth multipliers `c(p)`, directional `p`-derivatives, and multiplication by functions
homogeneous of degree one in `ξ` (order `+1`).  `HSym.bound`: symbol estimates (`homog_symbol`).
-/

open Set Filter Topology Metric
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.FIO

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- the annulus `1/2 < |η| < 2` -/
def Ann : Set E := {η | 1 / 2 < ‖η‖ ∧ ‖η‖ < 2}

lemma isOpen_Ann : IsOpen (Ann : Set E) :=
  show IsOpen ({η : E | 1 / 2 < ‖η‖} ∩ {η : E | ‖η‖ < 2}) from
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma Ann_ne {η : E} (h : η ∈ (Ann : Set E)) : η ≠ 0 := by
  intro h0; have := h.1; rw [h0, norm_zero] at this; norm_num at this

/-- classical amplitudes of order `μ` -/
structure HSym (U : Set P) (μ : ℝ) (a : P → E → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun q : P × E => a q.1 q.2) (U ×ˢ univ)
  vanish : ∀ p ∈ U, ∀ ξ : E, ‖ξ‖ < 1 → a p ξ = 0
  rep : ∃ (ι : Type) (s : Finset ι) (μj : ι → ℝ) (H : ι → P × E → ℂ) (T0 : ℝ), 1 ≤ T0 ∧
    (∀ j ∈ s, μj j ≤ μ) ∧ (∀ j ∈ s, ContDiffOn ℝ ∞ (H j) (U ×ˢ Ann)) ∧
    ∀ p ∈ U, ∀ t : ℝ, T0 ≤ t → ∀ η ∈ (Ann : Set E),
      a p (t • η) = ∑ j ∈ s, ((t ^ μj j : ℝ) : ℂ) * H j (p, η)

lemma cd_fst {U : Set P} {S : Set E} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {c : P → G}
    (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (fun q : P × E => c q.1) (U ×ˢ S) :=
  hc.comp contDiffOn_fst (fun q hq => hq.1)

namespace HSym

variable {U : Set P} {μ ν : ℝ} {a b : P → E → ℂ}

lemma mono (h : HSym U μ a) (hμ : μ ≤ ν) : HSym U ν a := by
  obtain ⟨ι, s, μj, H, T0, hT, hμj, hH, hrep⟩ := h.rep
  exact ⟨h.smooth, h.vanish, ι, s, μj, H, T0, hT, fun j hj => (hμj j hj).trans hμ, hH, hrep⟩

lemma add (ha : HSym U μ a) (hb : HSym U μ b) : HSym U μ (fun p ξ => a p ξ + b p ξ) := by
  obtain ⟨ι, s, μj, H, T0, hT, hμj, hH, hrep⟩ := ha.rep
  obtain ⟨ι', s', μj', H', T0', hT', hμj', hH', hrep'⟩ := hb.rep
  refine ⟨ha.smooth.add hb.smooth, fun p hp ξ hξ => by simp [ha.vanish p hp ξ hξ, hb.vanish p hp ξ hξ],
    ι ⊕ ι', s.disjSum s', Sum.elim μj μj', fun j => Sum.elim H H' j, max T0 T0', le_max_of_le_left hT,
    ?_, ?_, ?_⟩
  · intro j hj
    rcases j with j | j
    · exact hμj j (by simpa using hj)
    · exact hμj' j (by simpa using hj)
  · intro j hj
    rcases j with j | j
    · exact hH j (by simpa using hj)
    · exact hH' j (by simpa using hj)
  · intro p hp t ht η hη
    rw [Finset.sum_disjSum, hrep p hp t (le_of_max_le_left ht) η hη,
      hrep' p hp t (le_of_max_le_right ht) η hη]
    rfl

lemma mul (ha : HSym U μ a) (hb : HSym U ν b) : HSym U (μ + ν) (fun p ξ => a p ξ * b p ξ) := by
  obtain ⟨ι, s, μj, H, T0, hT, hμj, hH, hrep⟩ := ha.rep
  obtain ⟨ι', s', μj', H', T0', hT', hμj', hH', hrep'⟩ := hb.rep
  refine ⟨ha.smooth.mul hb.smooth, fun p hp ξ hξ => by simp [ha.vanish p hp ξ hξ],
    ι × ι', s ×ˢ s', fun j => μj j.1 + μj' j.2, fun j q => H j.1 q * H' j.2 q, max T0 T0',
    le_max_of_le_left hT, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · rw [Finset.mem_product] at hj; exact add_le_add (hμj _ hj.1) (hμj' _ hj.2)
  · rw [Finset.mem_product] at hj; exact (hH _ hj.1).mul (hH' _ hj.2)
  · intro p hp t ht η hη
    have ht0 : 0 < t := by linarith [le_max_left T0 T0', hT]
    rw [hrep p hp t (le_of_max_le_left ht) η hη, hrep' p hp t (le_of_max_le_right ht) η hη,
      Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Real.rpow_add ht0]; push_cast; ring

lemma cmul {c : P → ℂ} (hc : ContDiffOn ℝ ∞ c U) (ha : HSym U μ a) :
    HSym U μ (fun p ξ => c p * a p ξ) := by
  obtain ⟨ι, s, μj, H, T0, hT, hμj, hH, hrep⟩ := ha.rep
  refine ⟨(cd_fst hc).mul ha.smooth,
    fun p hp ξ hξ => by simp [ha.vanish p hp ξ hξ], ι, s, μj, fun j q => c q.1 * H j q, T0, hT, hμj,
    fun j hj => (cd_fst hc).mul (hH j hj), ?_⟩
  intro p hp t ht η hη
  rw [hrep p hp t ht η hη, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma sum {ι : Type*} (s : Finset ι) {f : ι → P → E → ℂ} (h0 : HSym U μ fun (_ : P) (_ : E) => (0 : ℂ))
    (hf : ∀ i ∈ s, HSym U μ (f i)) : HSym U μ (fun p ξ => ∑ i ∈ s, f i p ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma zero : HSym U μ (fun (_ : P) (_ : E) => (0 : ℂ)) :=
  ⟨contDiffOn_const, fun _ _ _ _ => rfl, Empty, ∅, fun _ => 0, fun _ _ => 0, 1, le_rfl,
    fun j hj => by simp at hj, fun j hj => by simp at hj, fun _ _ _ _ _ _ => by simp⟩

/-- partial derivative in `p` as a full derivative -/
lemma fderiv_partial {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : P × E → G} {p : P} {ξ : E} (h : DifferentiableAt ℝ F (p, ξ)) (v : P) :
    fderiv ℝ (fun p' => F (p', ξ)) p v = fderiv ℝ F (p, ξ) (v, 0) := by
  have hi : HasFDerivAt (fun p' : P => ((p', ξ) : P × E))
      ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] E)) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const ξ p)
  rw [show (fun p' => F (p', ξ)) = F ∘ (fun p' : P => ((p', ξ) : P × E)) from rfl,
    (h.hasFDerivAt.comp p hi).fderiv]; rfl

/-- directional derivative in the parameter -/
lemma dP (hU : IsOpen U) (ha : HSym U μ a) {v : P → P} (hv : ContDiffOn ℝ ∞ v U) :
    HSym U μ (fun p ξ => fderiv ℝ (fun p' => a p' ξ) p (v p)) := by
  obtain ⟨ι, s, μj, H, T0, hT, hμj, hH, hrep⟩ := ha.rep
  have hUE : IsOpen (U ×ˢ (univ : Set E)) := hU.prod isOpen_univ
  have hdiff : ∀ p ∈ U, ∀ ξ : E, DifferentiableAt ℝ (fun q : P × E => a q.1 q.2) (p, ξ) :=
    fun p hp ξ => (ha.smooth.contDiffAt (hUE.mem_nhds ⟨hp, mem_univ ξ⟩)).differentiableAt (by simp)
  refine ⟨?_, ?_, ι, s, μj, fun j q => fderiv ℝ (H j) q (v q.1, 0), T0, hT, hμj, ?_, ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun q : P × E => fderiv ℝ (fun q : P × E => a q.1 q.2) q (v q.1, 0))
        (U ×ˢ univ) :=
      (ha.smooth.fderiv_of_isOpen hUE (by simp)).clm_apply
        ((cd_fst hv).prodMk contDiffOn_const)
    refine h1.congr fun q hq => ?_
    exact fderiv_partial (F := fun q : P × E => a q.1 q.2) (hdiff q.1 hq.1 q.2) _
  · intro p hp ξ hξ
    have hev : (fun p' => a p' ξ) =ᶠ[𝓝 p] fun _ => 0 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hp) fun p' hp' => ha.vanish p' hp' ξ hξ
    simp [hev.fderiv_eq]
  · intro j hj
    exact ((hH j hj).fderiv_of_isOpen (hU.prod isOpen_Ann) (by simp)).clm_apply
      ((cd_fst hv).prodMk contDiffOn_const)
  · intro p hp t ht η hη
    have hHd : ∀ j ∈ s, DifferentiableAt ℝ (H j) (p, η) := fun j hj =>
      ((hH j hj).contDiffAt ((hU.prod isOpen_Ann).mem_nhds ⟨hp, hη⟩)).differentiableAt (by simp)
    have hev : (fun p' => a p' (t • η)) =ᶠ[𝓝 p]
        fun p' => ∑ j ∈ s, ((t ^ μj j : ℝ) : ℂ) * H j (p', η) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hp) fun p' hp' => hrep p' hp' t ht η hη
    have hsum : HasFDerivAt (fun p' => ∑ j ∈ s, ((t ^ μj j : ℝ) : ℂ) * H j (p', η))
        (∑ j ∈ s, ((t ^ μj j : ℝ) : ℂ) • fderiv ℝ (fun p' => H j (p', η)) p) p := by
      apply HasFDerivAt.fun_sum
      intro j hj
      have hi : DifferentiableAt ℝ (fun p' => H j (p', η)) p :=
        (hHd j hj).comp p ((differentiableAt_id).prodMk (differentiableAt_const η))
      exact hi.hasFDerivAt.const_mul _
    simp only
    rw [hev.fderiv_eq, hsum.fderiv, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, fderiv_partial (hHd j hj)]

/-- multiplication by a function homogeneous of degree one in `ξ` -/
lemma hom1 (hU : IsOpen U) (ha : HSym U μ a) {G : P × E → ℂ}
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ {ξ : E | ξ ≠ 0}))
    (hhom : ∀ p ∈ U, ∀ t : ℝ, 0 < t → ∀ η : E, η ≠ 0 → G (p, t • η) = t * G (p, η)) :
    HSym U (μ + 1) (fun p ξ => G (p, ξ) * a p ξ) := by
  obtain ⟨ι, s, μj, H, T0, hT, hμj, hH, hrep⟩ := ha.rep
  have hUE : IsOpen (U ×ˢ (univ : Set E)) := hU.prod isOpen_univ
  have hne : IsOpen (U ×ˢ {ξ : E | ξ ≠ 0}) := hU.prod isOpen_ne
  refine ⟨?_, fun p hp ξ hξ => by simp [ha.vanish p hp ξ hξ], ι, s, fun j => μj j + 1,
    fun j q => G q * H j q, T0, hT, fun j hj => by linarith [hμj j hj],
    fun j hj => (hG.mono (prod_mono subset_rfl fun η hη => Ann_ne hη)).mul (hH j hj), ?_⟩
  · intro q hq
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_ge ‖q.2‖ 1 with h1 | h1
    · have hopen : IsOpen (U ×ˢ {ξ : E | ‖ξ‖ < 1}) := hU.prod (isOpen_lt continuous_norm continuous_const)
      have hev : (fun q : P × E => G (q.1, q.2) * a q.1 q.2) =ᶠ[𝓝 q] fun _ => 0 :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨hq.1, h1⟩) fun q' hq' => by
          simp [ha.vanish q'.1 hq'.1 q'.2 hq'.2]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hq0 : q.2 ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
      have h2 : ContDiffAt ℝ ∞ G q := hG.contDiffAt (hne.mem_nhds ⟨hq.1, hq0⟩)
      have h3 : ContDiffAt ℝ ∞ (fun q : P × E => a q.1 q.2) q := ha.smooth.contDiffAt (hUE.mem_nhds hq)
      simpa using h2.mul h3
  · intro p hp t ht η hη
    have ht0 : 0 < t := by linarith
    rw [hhom p hp t ht0 η (Ann_ne hη), hrep p hp t ht η hη, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.rpow_add ht0, Real.rpow_one]; push_cast; ring

variable [FiniteDimensional ℝ E]

/-- symbol bounds for classical amplitudes -/
lemma bound (hU : IsOpen U) (ha : HSym U μ a) {K : Set P} (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ p ∈ K, ∀ ξ, ‖iteratedFDeriv ℝ k (a p) ξ‖ ≤ A * (1 + ‖ξ‖) ^ (μ - k) := by
  obtain ⟨ι, s, μj, H, T0, hT, hμj, hH, hrep⟩ := ha.rep
  exact homog_symbol hU hK hKU ha.smooth s μj hμj H hH hT
    (fun p hp t ht η h1 h2 => hrep p hp t ht η ⟨h1, h2⟩) k

lemma contDiff (hU : IsOpen U) (ha : HSym U μ a) {p : P} (hp : p ∈ U) : ContDiff ℝ ∞ (a p) := by
  rw [contDiff_iff_contDiffAt]; intro ξ
  have h1 := ha.smooth.contDiffAt ((hU.prod isOpen_univ).mem_nhds
    (show (p, ξ) ∈ U ×ˢ univ from ⟨hp, mem_univ ξ⟩))
  exact h1.comp ξ (by fun_prop : ContDiffAt ℝ ∞ (fun ξ : E => ((p, ξ) : P × E)) ξ)

end HSym

end InverseProblemsLean.FIO
