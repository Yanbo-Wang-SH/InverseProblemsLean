/-
  分数阶微积分基础设施 · Riemann–Liouville 导数及其与 Caputo 导数的关系

  RL 导数 `D^γ f(t) = d/dt I^{1-γ} f(t)`（0 < γ < 1）。

  1. `integrableOn_rlIntegral`：φ ∈ L¹(0,T) ⇒ I^δ φ ∈ L¹(0,T)。
  2. `rlIntegral_one_sub_eq`：f = f(0) + ∫₀ˢ f'（f' ∈ L¹）⇒
        I^{1-γ} f(t) = f(0) t^{1-γ}/Γ(2-γ) + ∫₀ᵗ ∂^γ f。
  3. `hasDerivAt_rlIntegral_one_sub` / `rlDeriv_eq`：若 ∂^γ f 在 (0,T) 上连续，则对 0 < t < T，
        D^γ f(t) = ∂^γ f(t) + f(0) t^{-γ}/Γ(1-γ)。
-/
import InverseProblemsLean.Fractional.SemigroupL1
import InverseProblemsLean.Fractional.Modal

open Real MeasureTheory Set Filter Topology

namespace InverseProblemsLean.Fractional

/-- Riemann–Liouville 导数 `D^γ f = d/dt I^{1-γ} f`。 -/
noncomputable def rlDeriv (γ : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv (fun τ => rlIntegral (1 - γ) f τ) t

lemma rlIntegral_one_eq_integral (φ : ℝ → ℂ) (s : ℝ) :
    rlIntegral 1 φ s = ∫ r in (0:ℝ)..s, φ r := by
  simp [rlIntegral, Real.Gamma_one]

lemma intervalIntegrable_kernelC {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    IntervalIntegrable (fun s => (((t - s) ^ (β - 1) : ℝ) : ℂ)) volume 0 t := by
  have h := intervalIntegrable_rl_kernel hβ (by norm_num : (-1:ℝ) < 0) ht
  have h' : IntervalIntegrable (fun s => (t - s) ^ (β - 1)) volume 0 t :=
    h.congr (fun s _ => by simp)
  exact ⟨h'.1.ofReal, h'.2.ofReal⟩

/-- `φ ∈ L¹(0,T)` ⇒ `I^δ φ ∈ L¹(0,T)`。 -/
lemma integrableOn_rlIntegral {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T) {φ : ℝ → ℂ}
    (hφm : Measurable φ) (hφ : IntegrableOn φ (Ioc 0 T)) :
    IntegrableOn (fun s => rlIntegral δ φ s) (Ioc 0 T) := by
  have key := (integral_rlIntegral_mul_weight (a := 1) (δ := δ) (T := T) (C := 1)
    (e := fun _ => (1:ℂ)) one_pos hδ (by linarith) hT hφm hφ measurable_const
    (fun _ _ => by simp)).1
  refine key.congr_fun (fun s _ => ?_) measurableSet_Ioc
  simp

/-- `I^{1-γ} f(t) = f(0) t^{1-γ}/Γ(2-γ) + ∫₀ᵗ ∂^γ f`。 -/
theorem rlIntegral_one_sub_eq {γ t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 < t)
    {f f' : ℝ → ℂ} (hm : Measurable f') (hi : IntegrableOn f' (Ioc 0 t))
    (hf : ∀ s ∈ Icc (0:ℝ) t, f s = f 0 + ∫ r in (0:ℝ)..s, f' r) :
    rlIntegral (1 - γ) f t
      = f 0 * ((t ^ (1 - γ) / Real.Gamma (2 - γ) : ℝ) : ℂ) + ∫ s in (0:ℝ)..t, caputo γ f' s := by
  have hβ : 0 < 1 - γ := by linarith
  set F : ℝ → ℂ := fun s => ∫ r in (0:ℝ)..s, f' r with hF
  have hFc : ContinuousOn F (uIcc 0 t) :=
    intervalIntegral.continuousOn_primitive_interval
      (by rw [uIcc_of_le ht.le]; exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr hi)
  have hK := intervalIntegrable_kernelC hβ ht
  rw [rlIntegral_congr_on (g := fun s => f 0 + F s) ht.le hf,
    rlIntegral_add (1 - γ) (fun _ => f 0) F t (hK.mul_continuousOn continuousOn_const)
      (hK.mul_continuousOn hFc)]
  have h1 : rlIntegral (1 - γ) (fun _ => f 0) t
      = f 0 * ((t ^ (1 - γ) / Real.Gamma (2 - γ) : ℝ) : ℂ) := by
    have := rlIntegral_one hβ ht
    rw [show (1 - γ) + 1 = 2 - γ by ring] at this
    rw [show (fun _ : ℝ => f 0) = fun _ => f 0 * (1:ℂ) by funext; ring, rlIntegral_const_mul, this]
  have h2 : rlIntegral (1 - γ) F t = ∫ s in (0:ℝ)..t, caputo γ f' s := by
    have e1 : F = fun s => rlIntegral 1 f' s := by funext s; rw [rlIntegral_one_eq_integral]
    rw [e1, rlIntegral_rlIntegral_L1 hβ one_pos (by linarith) ht hm hi,
      ← rlIntegral_one_eq_integral]
    show _ = rlIntegral 1 (fun s => rlIntegral (1 - γ) f' s) t
    rw [rlIntegral_rlIntegral_L1 one_pos hβ (by linarith) ht hm hi,
      show (1:ℝ) + (1 - γ) = 1 - γ + 1 by ring]
  rw [h1, h2]

/-- **RL 导数与 Caputo 导数**：`D^γ f(t) = f(0) t^{-γ}/Γ(1-γ) + ∂^γ f(t)`（HasDerivAt 形式）。 -/
theorem hasDerivAt_rlIntegral_one_sub {γ T t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 < t)
    (htT : t < T) {f f' : ℝ → ℂ} (hm : Measurable f') (hi : IntegrableOn f' (Ioc 0 T))
    (hf : ∀ s ∈ Icc (0:ℝ) T, f s = f 0 + ∫ r in (0:ℝ)..s, f' r)
    (hc : ContinuousOn (fun s => caputo γ f' s) (Ioo 0 T)) :
    HasDerivAt (fun τ => rlIntegral (1 - γ) f τ)
      (f 0 * ((t ^ (-γ) / Real.Gamma (1 - γ) : ℝ) : ℂ) + caputo γ f' t) t := by
  have hβ : 0 < 1 - γ := by linarith
  have hT : 0 < T := ht.trans htT
  have hci : IntervalIntegrable (fun s => caputo γ f' s) volume 0 t := by
    have h := (integrableOn_rlIntegral hβ hT hm hi).mono_set (Ioc_subset_Ioc_right htT.le)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr h
  have hd1 : HasDerivAt (fun τ => ∫ s in (0:ℝ)..τ, caputo γ f' s) (caputo γ f' t) t :=
    intervalIntegral.integral_hasDerivAt_right hci
      (hc.stronglyMeasurableAtFilter isOpen_Ioo t ⟨ht, htT⟩)
      (hc.continuousAt (Ioo_mem_nhds ht htT))
  have e : (1 - γ) * t ^ (1 - γ - 1) / Real.Gamma (2 - γ) = t ^ (-γ) / Real.Gamma (1 - γ) := by
    rw [show (1:ℝ) - γ - 1 = -γ by ring, show (2:ℝ) - γ = (1 - γ) + 1 by ring,
      Real.Gamma_add_one hβ.ne']
    have := (Real.Gamma_pos_of_pos hβ).ne'
    field_simp
  have hd2 := (((Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl ht.ne')).div_const
    (Real.Gamma (2 - γ))).ofReal_comp).const_mul (f 0)
  rw [e] at hd2
  have heq : (fun τ => rlIntegral (1 - γ) f τ) =ᶠ[𝓝 t]
      fun τ => f 0 * ((τ ^ (1 - γ) / Real.Gamma (2 - γ) : ℝ) : ℂ)
        + ∫ s in (0:ℝ)..τ, caputo γ f' s := by
    filter_upwards [Ioo_mem_nhds ht htT] with τ hτ
    exact rlIntegral_one_sub_eq hγ0 hγ1 hτ.1 hm (hi.mono_set (Ioc_subset_Ioc_right hτ.2.le))
      (fun s hs => hf s ⟨hs.1, hs.2.trans hτ.2.le⟩)
  exact (hd2.add hd1).congr_of_eventuallyEq heq

/-- **`D^γ f = ∂^γ f + f(0) t^{-γ}/Γ(1-γ)`**。 -/
theorem rlDeriv_eq {γ T t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 < t) (htT : t < T)
    {f f' : ℝ → ℂ} (hm : Measurable f') (hi : IntegrableOn f' (Ioc 0 T))
    (hf : ∀ s ∈ Icc (0:ℝ) T, f s = f 0 + ∫ r in (0:ℝ)..s, f' r)
    (hc : ContinuousOn (fun s => caputo γ f' s) (Ioo 0 T)) :
    rlDeriv γ f t = caputo γ f' t + f 0 * ((t ^ (-γ) / Real.Gamma (1 - γ) : ℝ) : ℂ) := by
  unfold rlDeriv
  rw [(hasDerivAt_rlIntegral_one_sub hγ0 hγ1 ht htT hm hi hf hc).deriv]
  ring

end InverseProblemsLean.Fractional
