import InverseProblemsLean.PDE.NonStat
import InverseProblemsLean.LinAlg.Finsler

/-!
# A Carleman estimate for second-order operators with real coefficients

`L w = div(a ∇w)` with `a(x)` symmetric.  For the weight `e^{τΨ}`, the conjugated operator is
`e^{τΨ} L (e^{−τΨ} w) = S w − B w` with `S w = Lw + τ² q w` (`q = a∇Ψ·∇Ψ`) symmetric and
`B w = b·∇w + (div b/2) w` (`b = 2τ a∇Ψ`) antisymmetric (`conj_eq`), and
`∫ Sw·Bw = −(τ/2)∫ G(∇w) − (τ³/2)∫ G(∇Ψ) w² + (1/4)∫ w² div(a∇div b)` (`int_SB`), where
`G(ζ) = 4 (a'[aζ]ζ)·∇Ψ + 4 ∇²Ψ(aζ, aζ) − 2 (a'[a∇Ψ]ζ)·ζ = {p,{p,Ψ}}(ζ)`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- derivative of the gradient -/
lemma inner_fderiv_gradv {w : E → ℝ} {x : E} (hw : DifferentiableAt ℝ (fderiv ℝ w) x) (h k : E) :
    ⟪fderiv ℝ (gradv w) x h, k⟫_ℝ = fderiv ℝ (fderiv ℝ w) x h k := by
  have hg : HasFDerivAt (gradv w)
      (∑ i, ((fderiv ℝ (fderiv ℝ w) x).flip (bas E i)).smulRight (bas E i)) x := by
    have e : gradv w = fun y => ∑ i, fderiv ℝ w y (bas E i) • bas E i := rfl
    rw [e]
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have h1 : HasFDerivAt (fun y => fderiv ℝ w y (bas E i)) ((fderiv ℝ (fderiv ℝ w) x).flip (bas E i)) x := by
      have := hw.hasFDerivAt.clm_apply (hasFDerivAt_const (bas E i) x)
      simpa using this
    exact h1.smul_const (bas E i)
  rw [hg.fderiv]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply, sum_inner, real_inner_smul_left]
  conv_rhs => rw [← (bas E).sum_repr' k]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- symmetry of the derivative of a symmetric field -/
lemma fderiv_sym {a : E → E →L[ℝ] E} (hsym : ∀ x u v, ⟪a x u, v⟫_ℝ = ⟪u, a x v⟫_ℝ) {x : E}
    (ha : DifferentiableAt ℝ a x) (h u v : E) :
    ⟪fderiv ℝ a x h u, v⟫_ℝ = ⟪u, fderiv ℝ a x h v⟫_ℝ := by
  have h1 : HasFDerivAt (fun y => ⟪a y u, v⟫_ℝ) ((innerSL ℝ v).comp
      ((ContinuousLinearMap.apply ℝ E u).comp (fderiv ℝ a x))) x := by
    have := ((ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp x ha.hasFDerivAt)
    have := (innerSL ℝ v).hasFDerivAt.comp x this
    convert this using 1
    funext y; simp [real_inner_comm]
  have h2 : HasFDerivAt (fun y => ⟪u, a y v⟫_ℝ) ((innerSL ℝ u).comp
      ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ a x))) x :=
    (innerSL ℝ u).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp x ha.hasFDerivAt)
  have e : (fun y => ⟪a y u, v⟫_ℝ) = fun y => ⟪u, a y v⟫_ℝ := funext fun y => hsym y u v
  rw [e] at h1
  have := congrArg (fun L => L h) (h1.unique h2)
  simpa [real_inner_comm] using this

lemma contDiff_gradv {n : ℕ} {w : E → ℝ} (hw : ContDiff ℝ (n + 1) w) : ContDiff ℝ n (gradv w) := by
  have e : gradv w = fun y => ∑ i, fderiv ℝ w y (bas E i) • bas E i := rfl
  rw [e]
  exact ContDiff.sum fun i _ =>
    ((hw.fderiv_right (m := n) le_rfl).clm_apply contDiff_const).smul contDiff_const

lemma contDiff_divg {n : ℕ} {X : E → E} (hX : ContDiff ℝ (n + 1) X) : ContDiff ℝ n (divg X) := by
  unfold divg
  exact ContDiff.sum fun i _ =>
    ((hX.fderiv_right (m := n) le_rfl).clm_apply contDiff_const).inner ℝ contDiff_const

lemma fderiv_clm_field {a : E → E →L[ℝ] E} {V : E → E} {x : E} (ha : DifferentiableAt ℝ a x)
    (hV : DifferentiableAt ℝ V x) (h : E) :
    fderiv ℝ (fun y => a y (V y)) x h = fderiv ℝ a x h (V x) + a x (fderiv ℝ V x h) := by
  rw [(ha.hasFDerivAt.clm_apply hV.hasFDerivAt).fderiv]
  simp [add_comm]

lemma fderiv_dir_field {w : E → ℝ} {Y : E → E} {x : E} (hw : DifferentiableAt ℝ (fderiv ℝ w) x)
    (hY : DifferentiableAt ℝ Y x) (h : E) :
    fderiv ℝ (fun y => fderiv ℝ w y (Y y)) x h =
      fderiv ℝ (fderiv ℝ w) x h (Y x) + fderiv ℝ w x (fderiv ℝ Y x h) := by
  rw [(hw.hasFDerivAt.clm_apply hY.hasFDerivAt).fderiv]
  simp [add_comm]

lemma fderiv_inner_field {U V : E → E} {x : E} (hU : DifferentiableAt ℝ U x)
    (hV : DifferentiableAt ℝ V x) (h : E) :
    fderiv ℝ (fun y => ⟪U y, V y⟫_ℝ) x h = ⟪fderiv ℝ U x h, V x⟫_ℝ + ⟪U x, fderiv ℝ V x h⟫_ℝ := by
  rw [fderiv_inner_apply ℝ hU hV]; ring

section ops

variable (a : E → E →L[ℝ] E) (Ψ : E → ℝ) (τ : ℝ)

/-- `b = 2τ a∇Ψ` -/
noncomputable def bv (x : E) : E := (2 * τ) • a x (gradv Ψ x)

/-- `q = a∇Ψ·∇Ψ` -/
noncomputable def qf (x : E) : ℝ := ⟪a x (gradv Ψ x), gradv Ψ x⟫_ℝ

/-- `L w = div (a ∇w)` -/
noncomputable def Lop (w : E → ℝ) (x : E) : ℝ := divg (fun y => a y (gradv w y)) x

/-- the symmetric part `S w = Lw + τ² q w` -/
noncomputable def Sop (w : E → ℝ) (x : E) : ℝ := Lop a w x + τ ^ 2 * qf a Ψ x * w x

/-- the antisymmetric part `B w = b·∇w + (div b / 2) w` -/
noncomputable def Bop (w : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ w x (bv a Ψ τ x) + divg (bv a Ψ τ) x / 2 * w x

/-- `G(ζ) = {p, {p, Ψ}}(x, ζ)` -/
noncomputable def Gf (x ζ : E) : ℝ :=
  4 * ⟪fderiv ℝ a x (a x ζ) ζ, gradv Ψ x⟫_ℝ + 4 * fderiv ℝ (fderiv ℝ Ψ) x (a x ζ) (a x ζ) -
    2 * ⟪fderiv ℝ a x (a x (gradv Ψ x)) ζ, ζ⟫_ℝ

end ops

lemma gradv_eq_of_fderiv {u : E → ℝ} {x : E} {g : E} (h : ∀ v, fderiv ℝ u x v = ⟪g, v⟫_ℝ) :
    gradv u x = g := by
  apply ext_inner_right ℝ
  intro v; rw [gradv_inner, h]

lemma divg_const_smul {X : E → E} {x : E} (c : ℝ) (hX : DifferentiableAt ℝ X x) :
    divg (fun y => c • X y) x = c * divg X x := by
  unfold divg
  rw [show (fun y => c • X y) = c • X from rfl, fderiv_const_smul hX c, Finset.mul_sum]
  simp [real_inner_smul_left]

lemma divg_sub {F G : E → E} {x : E} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divg (fun y => F y - G y) x = divg F x - divg G x := by
  unfold divg
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun y => F y - G y) = F - G from rfl, fderiv_sub hF hG]
  simp [inner_sub_left]

/-- **conjugation**: `e^{τΨ} L(e^{−τΨ} w) = S w − B w` -/
lemma conj_eq {a : E → E →L[ℝ] E} (hsym : ∀ x u v, ⟪a x u, v⟫_ℝ = ⟪u, a x v⟫_ℝ)
    (ha : ContDiff ℝ 1 a) {Ψ : E → ℝ} (hΨ : ContDiff ℝ 2 Ψ) (τ : ℝ) {w : E → ℝ}
    (hw : ContDiff ℝ 2 w) (x : E) :
    Lop a (fun y => Real.exp (-τ * Ψ y) * w y) x =
      Real.exp (-τ * Ψ x) * (Sop a Ψ τ w x - Bop a Ψ τ w x) := by
  have hΨ1 : ContDiff ℝ 1 Ψ := hΨ.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hE : ContDiff ℝ 2 fun y => Real.exp (-τ * Ψ y) := Real.contDiff_exp.comp (contDiff_const.mul hΨ)
  have hgΨ : ContDiff ℝ 1 (gradv Ψ) := contDiff_gradv (n := 1) hΨ
  have hgw : ContDiff ℝ 1 (gradv w) := contDiff_gradv (n := 1) hw
  -- the gradient of `e^{−τΨ} w`
  have hgrad : ∀ y, gradv (fun y => Real.exp (-τ * Ψ y) * w y) y =
      Real.exp (-τ * Ψ y) • (gradv w y - (τ * w y) • gradv Ψ y) := fun y => by
    apply gradv_eq_of_fderiv
    intro v
    have h1 : HasFDerivAt (fun y => Real.exp (-τ * Ψ y))
        (Real.exp (-τ * Ψ y) • (-τ • fderiv ℝ Ψ y)) y := by
      have := ((hΨ1.differentiable one_ne_zero y).hasFDerivAt.const_mul (-τ)).exp
      simpa [smul_smul] using this
    rw [show fderiv ℝ (fun y => Real.exp (-τ * Ψ y) * w y) y = _ from
      (h1.mul (hw1.differentiable one_ne_zero y).hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      inner_smul_left, inner_sub_left, gradv_inner, RCLike.conj_to_real]
    ring
  set F : E → E := fun y => a y (gradv w y) - (τ * w y) • a y (gradv Ψ y) with hF
  have hF1 : ContDiff ℝ 1 F :=
    (ha.clm_apply hgw).sub ((contDiff_const.mul hw1).smul (ha.clm_apply hgΨ))
  have he : (fun y => a y (gradv (fun y => Real.exp (-τ * Ψ y) * w y) y)) =
      fun y => Real.exp (-τ * Ψ y) • F y := by
    funext y; rw [hgrad, map_smul, map_sub, map_smul]
  unfold Lop
  rw [he, divg_smul_field ((hE.differentiable (by norm_num)) x) (hF1.differentiable one_ne_zero x)]
  have hdF : divg F x = divg (fun y => a y (gradv w y)) x -
      (τ * w x * divg (fun y => a y (gradv Ψ y)) x + τ * fderiv ℝ w x (a x (gradv Ψ x))) := by
    have hA1 : ContDiff ℝ 1 (fun y => a y (gradv w y)) := ha.clm_apply hgw
    have hG1 : ContDiff ℝ 1 (fun y => (τ * w y) • a y (gradv Ψ y)) :=
      (contDiff_const.mul hw1).smul (ha.clm_apply hgΨ)
    have hm1 : ContDiff ℝ 1 (fun y => τ * w y) := contDiff_const.mul hw1
    have hP1 : ContDiff ℝ 1 (fun y => a y (gradv Ψ y)) := ha.clm_apply hgΨ
    rw [hF, divg_sub (hA1.differentiable one_ne_zero x) (hG1.differentiable one_ne_zero x)]
    rw [divg_smul_field (hm1.differentiable one_ne_zero x) (hP1.differentiable one_ne_zero x)]
    rw [fderiv_const_mul ((hw1.differentiable one_ne_zero) x)]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hdE : fderiv ℝ (fun y => Real.exp (-τ * Ψ y)) x (F x) =
      Real.exp (-τ * Ψ x) * (-τ * (fderiv ℝ Ψ x (a x (gradv w x)) - τ * w x * qf a Ψ x)) := by
    have h1 : HasFDerivAt (fun y => Real.exp (-τ * Ψ y))
        (Real.exp (-τ * Ψ x) • (-τ • fderiv ℝ Ψ x)) x := by
      have := ((hΨ1.differentiable one_ne_zero x).hasFDerivAt.const_mul (-τ)).exp
      simpa [smul_smul] using this
    rw [h1.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hF, map_sub, map_smul, qf,
      ← gradv_inner]
    rw [real_inner_comm (a x (gradv Ψ x)) (gradv Ψ x)]
    ring
  have hsymΨ : fderiv ℝ Ψ x (a x (gradv w x)) = fderiv ℝ w x (a x (gradv Ψ x)) := by
    rw [← gradv_inner, ← gradv_inner, ← hsym, real_inner_comm]
  have hdivb : divg (bv a Ψ τ) x = 2 * τ * divg (fun y => a y (gradv Ψ y)) x := by
    unfold bv
    exact divg_const_smul (2 * τ) ((ha.clm_apply hgΨ).differentiable one_ne_zero x)
  rw [hdF, hdE, Sop, Bop, hdivb, Lop, hsymΨ]
  simp only [bv, map_smul, smul_eq_mul]
  ring

/-- `S w · w = div(w a∇w) − a∇w·∇w + τ² q w²` -/
lemma pi_Sw {a : E → E →L[ℝ] E} (ha : ContDiff ℝ 1 a) {Ψ : E → ℝ} (τ : ℝ) {w : E → ℝ}
    (hw : ContDiff ℝ 2 w) (x : E) :
    Sop a Ψ τ w x * w x = divg (fun y => w y • a y (gradv w y)) x -
      ⟪a x (gradv w x), gradv w x⟫_ℝ + τ ^ 2 * qf a Ψ x * w x ^ 2 := by
  have hgw : ContDiff ℝ 1 (gradv w) := contDiff_gradv (n := 1) hw
  have hA : ContDiff ℝ 1 (fun y => a y (gradv w y)) := ha.clm_apply hgw
  rw [divg_smul_field ((hw.of_le (by norm_num)).differentiable one_ne_zero x)
    (hA.differentiable one_ne_zero x), ← gradv_inner, real_inner_comm]
  simp only [Sop, Lop]; ring

/-- **the pointwise identity behind `∫ S w · B w`** -/
lemma pi_SB {a : E → E →L[ℝ] E} (hsym : ∀ x u v, ⟪a x u, v⟫_ℝ = ⟪u, a x v⟫_ℝ)
    (ha : ContDiff ℝ 3 a) {Ψ : E → ℝ} (hΨ : ContDiff ℝ 4 Ψ) (τ : ℝ) {w : E → ℝ}
    (hw : ContDiff ℝ 3 w) (x : E) :
    Sop a Ψ τ w x * Bop a Ψ τ w x =
      divg (fun y => Bop a Ψ τ w y • a y (gradv w y) -
        (1 / 2 : ℝ) • (fderiv ℝ w y (a y (gradv w y)) • bv a Ψ τ y) -
        (1 / 4 : ℝ) • (w y ^ 2 • a y (gradv (divg (bv a Ψ τ)) y)) +
        (τ ^ 2 / 2) • ((w y ^ 2 * qf a Ψ y) • bv a Ψ τ y)) x -
      τ / 2 * Gf a Ψ x (gradv w x) - τ ^ 3 / 2 * Gf a Ψ x (gradv Ψ x) * w x ^ 2 +
      1 / 4 * w x ^ 2 * divg (fun y => a y (gradv (divg (bv a Ψ τ)) y)) x := by
  -- regularity
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have ha2 : ContDiff ℝ 2 a := ha.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hgw : ContDiff ℝ 2 (gradv w) := contDiff_gradv (n := 2) hw
  have hgΨ : ContDiff ℝ 3 (gradv Ψ) := contDiff_gradv (n := 3) hΨ
  have hΨ2 : ContDiff ℝ 2 Ψ := hΨ.of_le (by norm_num)
  set aW : E → E := fun y => a y (gradv w y) with haWdef
  set aG : E → E := fun y => a y (gradv Ψ y) with haGdef
  have haW : ContDiff ℝ 2 aW := ha2.clm_apply hgw
  have haG : ContDiff ℝ 3 aG := ha.clm_apply hgΨ
  have hbv : ContDiff ℝ 3 (bv a Ψ τ) := contDiff_const.smul haG
  set dB := divg (bv a Ψ τ) with hdBdef
  have hdB : ContDiff ℝ 2 dB := contDiff_divg (n := 2) hbv
  set Y : E → E := fun y => a y (gradv dB y) with hYdef
  have hY : ContDiff ℝ 1 Y := ha1.clm_apply (contDiff_gradv (n := 1) hdB)
  have hdw : ContDiff ℝ 2 (fderiv ℝ w) := hw.fderiv_right (m := 2) (by norm_num)
  set Eq : E → ℝ := fun y => fderiv ℝ w y (aW y) with hEqdef
  have hEq : ContDiff ℝ 1 Eq := (hdw.clm_apply haW).of_le (by norm_num)
  have hBop : ContDiff ℝ 1 (Bop a Ψ τ w) :=
    ((hdw.clm_apply (hbv.of_le (by norm_num))).of_le (by norm_num)).add
      (((hdB.of_le (by norm_num)).div_const 2).mul hw1)
  have hq : ContDiff ℝ 1 (qf a Ψ) :=
    ((haG.of_le (by norm_num)).inner ℝ (hgΨ.of_le (by norm_num)))
  have hwsq : ContDiff ℝ 1 fun y => w y ^ 2 := hw1.pow 2
  -- differentiability at `x`
  have dA : DifferentiableAt ℝ a x := ha1.differentiable one_ne_zero x
  have dgw : DifferentiableAt ℝ (gradv w) x := (hgw.of_le (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero x
  have dgΨ : DifferentiableAt ℝ (gradv Ψ) x := (hgΨ.of_le (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero x
  have ddw : DifferentiableAt ℝ (fderiv ℝ w) x := (hdw.of_le (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero x
  have ddΨ : DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
    ((hΨ.fderiv_right (m := 1) (by norm_num)) : ContDiff ℝ 1 _).differentiable one_ne_zero x
  have dbv : DifferentiableAt ℝ (bv a Ψ τ) x := (hbv.of_le (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero x
  have daW : DifferentiableAt ℝ aW x := (haW.of_le (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero x
  have daG : DifferentiableAt ℝ aG x := (haG.of_le (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero x
  have ddB : DifferentiableAt ℝ dB x := (hdB.of_le (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero x
  have dw : DifferentiableAt ℝ w x := hw1.differentiable one_ne_zero x
  -- derivative formulas
  have DaW : ∀ h, fderiv ℝ aW x h = fderiv ℝ a x h (gradv w x) + a x (fderiv ℝ (gradv w) x h) :=
    fun h => fderiv_clm_field dA dgw h
  have DaG : ∀ h, fderiv ℝ aG x h = fderiv ℝ a x h (gradv Ψ x) + a x (fderiv ℝ (gradv Ψ) x h) :=
    fun h => fderiv_clm_field dA dgΨ h
  have Dbv : ∀ h, fderiv ℝ (bv a Ψ τ) x h = (2 * τ) • fderiv ℝ aG x h := fun h => by
    have : bv a Ψ τ = fun y => (2 * τ) • aG y := rfl
    rw [this, show (fun y => (2 * τ) • aG y) = (2 * τ) • aG from rfl, fderiv_const_smul daG]
    rfl
  have DEq : ∀ h, fderiv ℝ Eq x h = fderiv ℝ (fderiv ℝ w) x h (aW x) + fderiv ℝ w x (fderiv ℝ aW x h) :=
    fun h => fderiv_dir_field ddw daW h
  have DBop : ∀ h, fderiv ℝ (Bop a Ψ τ w) x h = fderiv ℝ (fderiv ℝ w) x h (bv a Ψ τ x) +
      fderiv ℝ w x (fderiv ℝ (bv a Ψ τ) x h) + fderiv ℝ dB x h / 2 * w x + dB x / 2 * fderiv ℝ w x h := by
    intro h
    have e : Bop a Ψ τ w = fun y => fderiv ℝ w y (bv a Ψ τ y) + (1 / 2 : ℝ) * (dB y * w y) := by
      funext y; simp only [Bop, hdBdef]; ring
    have d1 : DifferentiableAt ℝ (fun y => fderiv ℝ w y (bv a Ψ τ y)) x := ddw.clm_apply dbv
    have d2 : DifferentiableAt ℝ (fun y => dB y * w y) x := ddB.mul dw
    rw [e, fderiv_fun_add d1 (d2.const_mul _), ContinuousLinearMap.add_apply,
      fderiv_dir_field ddw dbv, fderiv_const_mul d2, fderiv_fun_mul ddB dw]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
    ring
  have Dq : ∀ h, fderiv ℝ (qf a Ψ) x h = ⟪fderiv ℝ aG x h, gradv Ψ x⟫_ℝ + ⟪aG x, fderiv ℝ (gradv Ψ) x h⟫_ℝ :=
    fun h => fderiv_inner_field daG dgΨ h
  have DdB : ∀ h, fderiv ℝ dB x h = ⟪gradv dB x, h⟫_ℝ := fun h => (gradv_inner dB x h).symm
  have Dwsq : ∀ h, fderiv ℝ (fun y => w y ^ 2) x h = 2 * w x * fderiv ℝ w x h := fun h => by
    rw [fderiv_fun_pow 2 dw]; simp
  have dwsq : DifferentiableAt ℝ (fun y => w y ^ 2) x := dw.pow 2
  have dq : DifferentiableAt ℝ (qf a Ψ) x := hq.differentiable one_ne_zero x
  have Dwq : ∀ h, fderiv ℝ (fun y => w y ^ 2 * qf a Ψ y) x h =
      2 * w x * fderiv ℝ w x h * qf a Ψ x + w x ^ 2 * fderiv ℝ (qf a Ψ) x h := fun h => by
    rw [fderiv_fun_mul dwsq dq]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [Dwsq]; ring
  -- divergences
  have dBop : DifferentiableAt ℝ (Bop a Ψ τ w) x := hBop.differentiable one_ne_zero x
  have dEq : DifferentiableAt ℝ Eq x := hEq.differentiable one_ne_zero x
  have dY : DifferentiableAt ℝ Y x := hY.differentiable one_ne_zero x
  have dwq : DifferentiableAt ℝ (fun y => w y ^ 2 * qf a Ψ y) x := dwsq.mul dq
  have dZ1 : DifferentiableAt ℝ (fun y => Bop a Ψ τ w y • aW y) x := dBop.smul daW
  have dZ2 : DifferentiableAt ℝ (fun y => (1 / 2 : ℝ) • (Eq y • bv a Ψ τ y)) x := (dEq.smul dbv).const_smul _
  have dZ3 : DifferentiableAt ℝ (fun y => (1 / 4 : ℝ) • (w y ^ 2 • Y y)) x := (dwsq.smul dY).const_smul _
  have dZ4 : DifferentiableAt ℝ (fun y => (τ ^ 2 / 2) • ((w y ^ 2 * qf a Ψ y) • bv a Ψ τ y)) x :=
    (dwq.smul dbv).const_smul _
  have divZ : divg (fun y => Bop a Ψ τ w y • aW y - (1 / 2 : ℝ) • (Eq y • bv a Ψ τ y) -
      (1 / 4 : ℝ) • (w y ^ 2 • Y y) + (τ ^ 2 / 2) • ((w y ^ 2 * qf a Ψ y) • bv a Ψ τ y)) x =
      (Bop a Ψ τ w x * divg aW x + fderiv ℝ (Bop a Ψ τ w) x (aW x)) -
      1 / 2 * (Eq x * dB x + fderiv ℝ Eq x (bv a Ψ τ x)) -
      1 / 4 * (w x ^ 2 * divg Y x + fderiv ℝ (fun y => w y ^ 2) x (Y x)) +
      τ ^ 2 / 2 * (w x ^ 2 * qf a Ψ x * dB x + fderiv ℝ (fun y => w y ^ 2 * qf a Ψ y) x (bv a Ψ τ x)) := by
    have dEb : DifferentiableAt ℝ (fun y => Eq y • bv a Ψ τ y) x := dEq.smul dbv
    have dwY : DifferentiableAt ℝ (fun y => w y ^ 2 • Y y) x := dwsq.smul dY
    have dwqb : DifferentiableAt ℝ (fun y => (w y ^ 2 * qf a Ψ y) • bv a Ψ τ y) x := dwq.smul dbv
    have d12 : DifferentiableAt ℝ (fun y => Bop a Ψ τ w y • aW y -
        (1 / 2 : ℝ) • (Eq y • bv a Ψ τ y)) x := dZ1.sub dZ2
    have d123 : DifferentiableAt ℝ (fun y => Bop a Ψ τ w y • aW y -
        (1 / 2 : ℝ) • (Eq y • bv a Ψ τ y) - (1 / 4 : ℝ) • (w y ^ 2 • Y y)) x := d12.sub dZ3
    rw [divg_add d123 dZ4, divg_sub d12 dZ3, divg_sub dZ1 dZ2,
      divg_const_smul _ dEb, divg_const_smul _ dwY, divg_const_smul _ dwqb,
      divg_smul_field dBop daW, divg_smul_field dEq dbv, divg_smul_field dwsq dY,
      divg_smul_field dwq dbv]
  rw [divZ]
  -- symmetry facts
  have s1 : ∀ h, fderiv ℝ w x (a x (fderiv ℝ (gradv w) x h)) = fderiv ℝ (fderiv ℝ w) x h (aW x) := by
    intro h
    rw [← gradv_inner, ← hsym, real_inner_comm, inner_fderiv_gradv ddw]
  have s2 : fderiv ℝ (fderiv ℝ w) x (bv a Ψ τ x) (aW x) = fderiv ℝ (fderiv ℝ w) x (aW x) (bv a Ψ τ x) :=
    D2_symm hw2 x _ _
  have s3 : ∀ h k, fderiv ℝ w x (fderiv ℝ a x h k) = ⟪fderiv ℝ a x h (gradv w x), k⟫_ℝ := by
    intro h k
    rw [← gradv_inner, ← fderiv_sym hsym dA]
  have s4 : ∀ h, fderiv ℝ w x (a x (fderiv ℝ (gradv Ψ) x h)) =
      fderiv ℝ (fderiv ℝ Ψ) x h (aW x) := by
    intro h
    rw [← gradv_inner, ← hsym, real_inner_comm, inner_fderiv_gradv ddΨ]
  have s5 : fderiv ℝ dB x (aW x) = fderiv ℝ w x (Y x) := by
    rw [DdB, ← gradv_inner, real_inner_comm, ← hsym, real_inner_comm]
  have s6 : ∀ h, ⟪a x (fderiv ℝ (gradv Ψ) x h), gradv Ψ x⟫_ℝ = fderiv ℝ (fderiv ℝ Ψ) x h (aG x) := by
    intro h
    rw [hsym, real_inner_comm, ← inner_fderiv_gradv ddΨ, real_inner_comm]
  have s7 : ∀ h, ⟪aG x, fderiv ℝ (gradv Ψ) x h⟫_ℝ = fderiv ℝ (fderiv ℝ Ψ) x h (aG x) := by
    intro h
    rw [real_inner_comm, inner_fderiv_gradv ddΨ]
  have hbvx : bv a Ψ τ x = (2 * τ) • aG x := rfl
  have hEqx : Eq x = fderiv ℝ w x (aW x) := rfl
  rw [DBop, DEq, Dwsq, Dwq, Dq, s5, hEqx]
  rw [Dbv, map_smul, DaG, map_add, s3, s4, DaW, map_add, s3, s1, s2, DaG, inner_add_left, s6, s7]
  rw [hbvx]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  simp only [Sop, Lop, Bop, Gf, hbvx, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- the pointwise form `F_x(ζ, t) = G(ζ) + t² G(∇Ψ) − 2μ(aζ·ζ − t² q) + K (a∇Ψ·ζ)²` -/
noncomputable def Fx (a : E → E →L[ℝ] E) (Ψ : E → ℝ) (μ K : ℝ) (x ζ : E) (t : ℝ) : ℝ :=
  Gf a Ψ x ζ + t ^ 2 * Gf a Ψ x (gradv Ψ x) - 2 * μ * (⟪a x ζ, ζ⟫_ℝ - t ^ 2 * qf a Ψ x) +
    K * ⟪a x (gradv Ψ x), ζ⟫_ℝ ^ 2

/-- the field in the divergence term of the pointwise Carleman inequality -/
noncomputable def Zc (a : E → E →L[ℝ] E) (Ψ : E → ℝ) (τ μ : ℝ) (w : E → ℝ) (y : E) : E :=
  (2 * μ * τ) • (w y • a y (gradv w y)) - (2 : ℝ) • (Bop a Ψ τ w y • a y (gradv w y) -
    (1 / 2 : ℝ) • (fderiv ℝ w y (a y (gradv w y)) • bv a Ψ τ y) -
    (1 / 4 : ℝ) • (w y ^ 2 • a y (gradv (divg (bv a Ψ τ)) y)) +
    (τ ^ 2 / 2) • ((w y ^ 2 * qf a Ψ y) • bv a Ψ τ y))

/-- **the pointwise Carleman inequality** -/
lemma pi_main {a : E → E →L[ℝ] E} (hsym : ∀ x u v, ⟪a x u, v⟫_ℝ = ⟪u, a x v⟫_ℝ)
    (ha : ContDiff ℝ 3 a) {Ψ : E → ℝ} (hΨ : ContDiff ℝ 4 Ψ) {τ μ K : ℝ} (hτ : 0 ≤ τ)
    (hK : K ≤ 2 * τ) {w : E → ℝ} (hw : ContDiff ℝ 3 w) (x : E) :
    divg (Zc a Ψ τ μ w) x + τ * Fx a Ψ μ K x (gradv w x) (τ * w x) -
      (μ ^ 2 * τ ^ 2 + divg (bv a Ψ τ) x ^ 2 / 4 +
        |divg (fun y => a y (gradv (divg (bv a Ψ τ)) y)) x| / 2) * w x ^ 2 ≤
      (Sop a Ψ τ w x - Bop a Ψ τ w x) ^ 2 := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hgw : ContDiff ℝ 2 (gradv w) := contDiff_gradv (n := 2) hw
  have hgΨ : ContDiff ℝ 3 (gradv Ψ) := contDiff_gradv (n := 3) hΨ
  have haW : ContDiff ℝ 2 (fun y => a y (gradv w y)) := (ha.of_le (by norm_num)).clm_apply hgw
  have haG : ContDiff ℝ 3 (fun y => a y (gradv Ψ y)) := ha.clm_apply hgΨ
  have hbv : ContDiff ℝ 3 (bv a Ψ τ) := contDiff_const.smul haG
  have hdB : ContDiff ℝ 2 (divg (bv a Ψ τ)) := contDiff_divg (n := 2) hbv
  have hY : ContDiff ℝ 1 (fun y => a y (gradv (divg (bv a Ψ τ)) y)) :=
    ha1.clm_apply (contDiff_gradv (n := 1) hdB)
  have hdw : ContDiff ℝ 2 (fderiv ℝ w) := hw.fderiv_right (m := 2) (by norm_num)
  have hBop : ContDiff ℝ 1 (Bop a Ψ τ w) :=
    ((hdw.clm_apply (hbv.of_le (by norm_num))).of_le (by norm_num)).add
      (((hdB.of_le (by norm_num)).div_const 2).mul hw1)
  have hq : ContDiff ℝ 1 (qf a Ψ) := ((haG.of_le (by norm_num)).inner ℝ (hgΨ.of_le (by norm_num)))
  have hEq : ContDiff ℝ 1 (fun y => fderiv ℝ w y (a y (gradv w y))) :=
    (hdw.clm_apply haW).of_le (by norm_num)
  -- the divergence of `Zc`
  have d1 : DifferentiableAt ℝ (fun y => w y • a y (gradv w y)) x :=
    (hw1.smul (haW.of_le (by norm_num))).differentiable one_ne_zero x
  have d2 : DifferentiableAt ℝ (fun y => Bop a Ψ τ w y • a y (gradv w y) -
      (1 / 2 : ℝ) • (fderiv ℝ w y (a y (gradv w y)) • bv a Ψ τ y) -
      (1 / 4 : ℝ) • (w y ^ 2 • a y (gradv (divg (bv a Ψ τ)) y)) +
      (τ ^ 2 / 2) • ((w y ^ 2 * qf a Ψ y) • bv a Ψ τ y)) x := by
    have : ContDiff ℝ 1 (fun y => Bop a Ψ τ w y • a y (gradv w y) -
      (1 / 2 : ℝ) • (fderiv ℝ w y (a y (gradv w y)) • bv a Ψ τ y) -
      (1 / 4 : ℝ) • (w y ^ 2 • a y (gradv (divg (bv a Ψ τ)) y)) +
      (τ ^ 2 / 2) • ((w y ^ 2 * qf a Ψ y) • bv a Ψ τ y)) :=
      (((hBop.smul (haW.of_le (by norm_num))).sub
        (contDiff_const.smul (hEq.smul (hbv.of_le (by norm_num))))).sub
        (contDiff_const.smul ((hw1.pow 2).smul hY))).add
        (contDiff_const.smul (((hw1.pow 2).mul hq).smul (hbv.of_le (by norm_num))))
    exact this.differentiable one_ne_zero x
  have hdivZ : divg (Zc a Ψ τ μ w) x = 2 * μ * τ * divg (fun y => w y • a y (gradv w y)) x -
      2 * divg (fun y => Bop a Ψ τ w y • a y (gradv w y) -
      (1 / 2 : ℝ) • (fderiv ℝ w y (a y (gradv w y)) • bv a Ψ τ y) -
      (1 / 4 : ℝ) • (w y ^ 2 • a y (gradv (divg (bv a Ψ τ)) y)) +
      (τ ^ 2 / 2) • ((w y ^ 2 * qf a Ψ y) • bv a Ψ τ y)) x := by
    have d1' : DifferentiableAt ℝ (fun y => (2 * μ * τ) • (w y • a y (gradv w y))) x := d1.const_smul _
    have d2' : DifferentiableAt ℝ (fun y => (2 : ℝ) • (Bop a Ψ τ w y • a y (gradv w y) -
      (1 / 2 : ℝ) • (fderiv ℝ w y (a y (gradv w y)) • bv a Ψ τ y) -
      (1 / 4 : ℝ) • (w y ^ 2 • a y (gradv (divg (bv a Ψ τ)) y)) +
      (τ ^ 2 / 2) • ((w y ^ 2 * qf a Ψ y) • bv a Ψ τ y))) x := d2.const_smul _
    unfold Zc
    rw [divg_sub d1' d2', divg_const_smul _ d1, divg_const_smul _ d2]
  have hSB := pi_SB hsym ha hΨ τ hw x
  have hSw := pi_Sw ha1 (Ψ := Ψ) τ hw2 x
  -- `B` in terms of `a∇Ψ·∇w`
  have hB : Bop a Ψ τ w x = 2 * τ * ⟪a x (gradv Ψ x), gradv w x⟫_ℝ + divg (bv a Ψ τ) x / 2 * w x := by
    simp only [Bop, bv, map_smul, smul_eq_mul, ← gradv_inner, real_inner_comm (gradv w x)]
  set S := Sop a Ψ τ w x
  set B := Bop a Ψ τ w x
  set L := ⟪a x (gradv Ψ x), gradv w x⟫_ℝ
  set dB := divg (bv a Ψ τ) x
  set dY := divg (fun y => a y (gradv (divg (bv a Ψ τ)) y)) x
  have hB2 : 0 ≤ B ^ 2 - 2 * τ ^ 2 * L ^ 2 + dB ^ 2 / 4 * w x ^ 2 := by
    rw [hB]; nlinarith [sq_nonneg (2 * τ * L + dB * w x), sq_nonneg (dB * w x)]
  have hdY : 0 ≤ |dY| / 2 * w x ^ 2 - 1 / 2 * w x ^ 2 * dY := by
    have := le_abs_self dY; nlinarith [sq_nonneg (w x)]
  have hL : 0 ≤ (2 * τ ^ 2 - τ * K) * L ^ 2 := by
    apply mul_nonneg _ (sq_nonneg _); nlinarith
  have hLc : ⟪gradv w x, a x (gradv Ψ x)⟫_ℝ = L := real_inner_comm _ _
  rw [hdivZ]
  simp only [Fx]
  set D1 := divg (fun y => w y • a y (gradv w y)) x
  set D2 := divg (fun y => Bop a Ψ τ w y • a y (gradv w y) -
      (1 / 2 : ℝ) • (fderiv ℝ w y (a y (gradv w y)) • bv a Ψ τ y) -
      (1 / 4 : ℝ) • (w y ^ 2 • a y (gradv (divg (bv a Ψ τ)) y)) +
      (τ ^ 2 / 2) • ((w y ^ 2 * qf a Ψ y) • bv a Ψ τ y)) x
  have key : (S - B) ^ 2 - (2 * μ * τ * D1 - 2 * D2 + τ * (Gf a Ψ x (gradv w x) +
      (τ * w x) ^ 2 * Gf a Ψ x (gradv Ψ x) - 2 * μ * (⟪a x (gradv w x), gradv w x⟫_ℝ -
      (τ * w x) ^ 2 * qf a Ψ x) + K * L ^ 2) -
      (μ ^ 2 * τ ^ 2 + dB ^ 2 / 4 + |dY| / 2) * w x ^ 2) =
      (S - μ * τ * w x) ^ 2 + (B ^ 2 - 2 * τ ^ 2 * L ^ 2 + dB ^ 2 / 4 * w x ^ 2) +
      (2 * τ ^ 2 - τ * K) * L ^ 2 + (|dY| / 2 * w x ^ 2 - 1 / 2 * w x ^ 2 * dY) := by
    linear_combination (2 * μ * τ) * hSw - 2 * hSB
  nlinarith [sq_nonneg (S - μ * τ * w x), key, hB2, hL, hdY]

/-- a bilinear map on a finite-dimensional space is continuous -/
noncomputable def mkBil {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (f : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).toLinearMap ∘ₗ f)

lemma mkBil_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (f : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v : V) : mkBil f u v = f u v := by
  simp [mkBil, LinearMap.coe_toContinuousLinearMap']

lemma Gf_smul (a : E → E →L[ℝ] E) (Ψ : E → ℝ) (x ζ : E) (s : ℝ) :
    Gf a Ψ x (s • ζ) = s ^ 2 * Gf a Ψ x ζ := by
  simp only [Gf, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  ring

lemma Fx_smul (a : E → E →L[ℝ] E) (Ψ : E → ℝ) (μ K : ℝ) (x ζ : E) (t s : ℝ) :
    Fx a Ψ μ K x (s • ζ) (s * t) = s ^ 2 * Fx a Ψ μ K x ζ t := by
  simp only [Fx, Gf_smul, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    smul_eq_mul]
  ring

/-- **coercivity of `F_x` near `q`** from the strong pseudoconvexity of `Ψ` at `q` -/
lemma fx_coercive {a : E → E →L[ℝ] E} (ha : ContDiff ℝ 1 a) {Ψ : E → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (q : E) (hpc : ∀ (ζ : E) (t : ℝ), (ζ, t) ≠ 0 → ⟪a q ζ, ζ⟫_ℝ - t ^ 2 * qf a Ψ q = 0 →
      ⟪a q (gradv Ψ q), ζ⟫_ℝ = 0 → 0 < Gf a Ψ q ζ + t ^ 2 * Gf a Ψ q (gradv Ψ q)) :
    ∃ μ K c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ x ∈ ball q r, ∀ (ζ : E) (t : ℝ),
      c * (‖ζ‖ ^ 2 + t ^ 2) ≤ Fx a Ψ μ K x ζ t := by
  set A0 := a q
  set D0 := fderiv ℝ a q
  set g := gradv Ψ q
  set H0 := fderiv ℝ (fderiv ℝ Ψ) q
  set q0 := qf a Ψ q
  set G0 := Gf a Ψ q (gradv Ψ q)
  -- the forms at `q`
  let fA : (E × ℝ) →ₗ[ℝ] (E × ℝ) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun u v => ⟪A0 u.1, v.1⟫_ℝ - u.2 * v.2 * q0)
    (fun u u' v => by simp [inner_add_left]; ring)
    (fun c u v => by simp [inner_smul_left]; ring)
    (fun u v v' => by simp [inner_add_right]; ring)
    (fun c u v => by simp [inner_smul_right]; ring)
  let fB : (E × ℝ) →ₗ[ℝ] (E × ℝ) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun u v => 4 * ⟪D0 (A0 u.1) v.1, g⟫_ℝ + 4 * H0 (A0 u.1) (A0 v.1) -
      2 * ⟪D0 (A0 g) u.1, v.1⟫_ℝ + u.2 * v.2 * G0)
    (fun u u' v => by simp [inner_add_left]; ring)
    (fun c u v => by simp [inner_smul_left]; ring)
    (fun u v v' => by simp [inner_add_right, inner_add_left]; ring)
    (fun c u v => by simp [inner_smul_right, inner_smul_left]; ring)
  set Aq := mkBil fA
  set Bq := mkBil fB
  set Lq : (E × ℝ) →L[ℝ] ℝ := (innerSL ℝ (A0 g)).comp (ContinuousLinearMap.fst ℝ E ℝ)
  have hAq : ∀ v : E × ℝ, Aq v v = ⟪A0 v.1, v.1⟫_ℝ - v.2 ^ 2 * q0 := fun v => by
    simp only [Aq, mkBil_apply, fA, LinearMap.mk₂_apply]; ring
  have hBq : ∀ v : E × ℝ, Bq v v = Gf a Ψ q v.1 + v.2 ^ 2 * G0 := fun v => by
    simp only [Bq, mkBil_apply, fB, LinearMap.mk₂_apply, Gf]; ring
  have hLq : ∀ v : E × ℝ, Lq v = ⟪A0 g, v.1⟫_ℝ := fun v => by simp [Lq]
  obtain ⟨μ, K, c, hc, hcv⟩ := LinAlg.finsler_L Aq Bq Lq (fun v hv hA hL => by
    rw [hBq]; rw [hAq] at hA; rw [hLq] at hL
    exact hpc v.1 v.2 (by simpa using hv) hA hL)
  -- the form at `q` is coercive
  set Hf : E → E × ℝ → ℝ := fun x v => Fx a Ψ (μ / 2) K x v.1 v.2
  have hFq : ∀ v : E × ℝ, c * ‖v‖ ^ 2 ≤ Hf q v := fun v => by
    have := hcv v
    rw [hAq, hBq, hLq] at this
    simp only [Hf, Fx]
    have e : qf a Ψ q = q0 := rfl
    linarith
  -- continuity
  have hgΨ : Continuous (gradv Ψ) := (contDiff_gradv (n := 1) hΨ).continuous
  have hda : Continuous (fderiv ℝ a) := ha.continuous_fderiv one_ne_zero
  have hdΨ : Continuous (fderiv ℝ (fderiv ℝ Ψ)) :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hac := ha.continuous
  have hHc : Continuous fun p : E × (E × ℝ) => Hf p.1 p.2 := by
    simp only [Hf, Fx, Gf, qf]
    fun_prop
  -- tube lemma
  have hS : IsCompact (sphere (0 : E × ℝ) 1) := isCompact_sphere _ _
  have hev : ∀ᶠ x in 𝓝 q, ∀ v ∈ sphere (0 : E × ℝ) 1, c / 2 < Hf x v := by
    refine hS.eventually_forall_of_forall_eventually fun v hv => ?_
    have h1 : c / 2 < Hf q v := by
      have := hFq v
      rw [mem_sphere_zero_iff_norm.1 hv] at this
      linarith
    exact (hHc.continuousAt (x := (q, v))).eventually (lt_mem_nhds h1)
  obtain ⟨r, hr, hrv⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨μ / 2, K, c / 4, r, by positivity, hr, fun x hx ζ t => ?_⟩
  have hx' := hrv (mem_ball.1 hx)
  by_cases hv : (ζ, t) = 0
  · have h1 : ζ = 0 := congrArg Prod.fst hv
    have h2 : t = 0 := congrArg Prod.snd hv
    subst h1; subst h2
    simp [Fx, Gf, qf]
  · set v : E × ℝ := (ζ, t)
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hu : ‖v‖⁻¹ • v ∈ sphere (0 : E × ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h1 := hx' _ hu
    have h2 : Hf x v = ‖v‖ ^ 2 * Hf x (‖v‖⁻¹ • v) := by
      simp only [Hf, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [Fx_smul]
      have : ‖v‖ ^ 2 * ‖v‖⁻¹ ^ 2 = 1 := by field_simp
      rw [← mul_assoc, this, one_mul]
    have h3 : ‖ζ‖ ^ 2 + t ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
      have e1 : ‖ζ‖ ≤ ‖v‖ := le_max_left _ _
      have e2 : ‖t‖ ≤ ‖v‖ := le_max_right _ _
      rw [Real.norm_eq_abs] at e2
      nlinarith [norm_nonneg ζ, abs_nonneg t, sq_abs t]
    have : Hf x v = Fx a Ψ (μ / 2) K x ζ t := rfl
    rw [← this]
    nlinarith [h1, h2, h3, sq_nonneg ‖v‖]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- integration by parts against a `C¹` field, one factor compactly supported -/
lemma ibp {X : E → E} (hX : ContDiff ℝ 1 X) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) :
    ∫ x, divg X x * f x = -∫ x, fderiv ℝ f x (X x) := by
  have h := integral_fderiv_field univ isOpen_univ hf hfs (subset_univ _) hX.contDiffOn
  have hdc : Continuous (divg X) := by
    unfold divg
    exact continuous_finsetSum _ fun i _ =>
      ((hX.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner continuous_const
  have i1 : Integrable fun x => fderiv ℝ f x (X x) :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply hX.continuous).integrable_of_hasCompactSupport
      ((hfs.fderiv (𝕜 := ℝ)).mono' fun x hx =>
        subset_tsupport _ fun h0 => hx (by simp only [h0, ContinuousLinearMap.zero_apply]))
  have i2 : Integrable fun x => f x * divg X x :=
    (hf.continuous.mul hdc).integrable_of_hasCompactSupport hfs.mul_right
  rw [integral_add i1 i2] at h
  have e : ∫ x, divg X x * f x = ∫ x, f x * divg X x := by congr 1; funext x; ring
  rw [e]; linarith

/-- everything vanishes off the support of `w` -/
lemma vanish_of_notMem {a : E → E →L[ℝ] E} {Ψ : E → ℝ} {τ : ℝ} {w : E → ℝ} {x : E}
    (hx : x ∉ tsupport w) :
    w x = 0 ∧ gradv w x = 0 ∧ fderiv ℝ w x = 0 ∧ Sop a Ψ τ w x = 0 ∧ Bop a Ψ τ w x = 0 := by
  have h0 : w =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  have hd : fderiv ℝ w x = 0 := by rw [h0.fderiv_eq]; exact fderiv_const_apply 0
  have hg : ∀ y, w =ᶠ[𝓝 y] (fun _ => 0) → gradv w y = 0 := fun y hy => by
    simp [gradv, hy.fderiv_eq]
  have haW : (fun y => a y (gradv w y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h0.eventually_nhds] with y hy
    rw [hg y hy, map_zero]
  have hL : Lop a w x = 0 := by
    simp [Lop, divg, haW.fderiv_eq]
  refine ⟨h0.self_of_nhds, hg x h0, hd, ?_, ?_⟩
  · simp [Sop, hL, h0.self_of_nhds]
  · simp [Bop, hd, h0.self_of_nhds]

lemma divg_bv {a : E → E →L[ℝ] E} {Ψ : E → ℝ} (τ : ℝ) {x : E}
    (hd : DifferentiableAt ℝ (fun y => a y (gradv Ψ y)) x) :
    divg (bv a Ψ τ) x = 2 * τ * divg (fun y => a y (gradv Ψ y)) x :=
  divg_const_smul (2 * τ) hd

/-- `div (a ∇ div b) = 2τ div (a ∇ div (a∇Ψ))` -/
lemma divY_eq {a : E → E →L[ℝ] E} (ha : ContDiff ℝ 3 a) {Ψ : E → ℝ} (hΨ : ContDiff ℝ 4 Ψ) (τ : ℝ)
    (x : E) :
    divg (fun y => a y (gradv (divg (bv a Ψ τ)) y)) x =
      2 * τ * divg (fun y => a y (gradv (divg (fun z => a z (gradv Ψ z))) y)) x := by
  have hgΨ : ContDiff ℝ 3 (gradv Ψ) := contDiff_gradv (n := 3) hΨ
  have haG : ContDiff ℝ 3 (fun y => a y (gradv Ψ y)) := ha.clm_apply hgΨ
  have hD : ContDiff ℝ 2 (divg (fun z => a z (gradv Ψ z))) := contDiff_divg (n := 2) haG
  have e1 : divg (bv a Ψ τ) = fun y => 2 * τ * divg (fun z => a z (gradv Ψ z)) y := funext fun y =>
    divg_bv τ ((haG.of_le (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero y)
  have e2 : ∀ y, gradv (divg (bv a Ψ τ)) y = (2 * τ) • gradv (divg (fun z => a z (gradv Ψ z))) y := by
    intro y
    rw [e1]
    apply gradv_eq_of_fderiv
    intro v
    rw [fderiv_const_mul ((hD.of_le (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero y)]
    simp [inner_smul_left, gradv_inner]
  have e3 : (fun y => a y (gradv (divg (bv a Ψ τ)) y)) =
      fun y => (2 * τ) • a y (gradv (divg (fun z => a z (gradv Ψ z))) y) := by
    funext y; rw [e2, map_smul]
  rw [e3]
  exact divg_const_smul _ (((ha.of_le (by norm_num) : ContDiff ℝ 1 a).clm_apply
    (contDiff_gradv (n := 1) hD)).differentiable one_ne_zero x)

lemma Zc_contDiff {a : E → E →L[ℝ] E} (ha : ContDiff ℝ 3 a) {Ψ : E → ℝ} (hΨ : ContDiff ℝ 4 Ψ)
    (τ μ : ℝ) {w : E → ℝ} (hw : ContDiff ℝ 3 w) : ContDiff ℝ 1 (Zc a Ψ τ μ w) := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hgw : ContDiff ℝ 2 (gradv w) := contDiff_gradv (n := 2) hw
  have hgΨ : ContDiff ℝ 3 (gradv Ψ) := contDiff_gradv (n := 3) hΨ
  have haW : ContDiff ℝ 2 (fun y => a y (gradv w y)) := (ha.of_le (by norm_num)).clm_apply hgw
  have haG : ContDiff ℝ 3 (fun y => a y (gradv Ψ y)) := ha.clm_apply hgΨ
  have hbv : ContDiff ℝ 3 (bv a Ψ τ) := contDiff_const.smul haG
  have hdB : ContDiff ℝ 2 (divg (bv a Ψ τ)) := contDiff_divg (n := 2) hbv
  have hY : ContDiff ℝ 1 (fun y => a y (gradv (divg (bv a Ψ τ)) y)) :=
    ha1.clm_apply (contDiff_gradv (n := 1) hdB)
  have hdw : ContDiff ℝ 2 (fderiv ℝ w) := hw.fderiv_right (m := 2) (by norm_num)
  have hBop : ContDiff ℝ 1 (Bop a Ψ τ w) :=
    ((hdw.clm_apply (hbv.of_le (by norm_num))).of_le (by norm_num)).add
      (((hdB.of_le (by norm_num)).div_const 2).mul hw1)
  have hq : ContDiff ℝ 1 (qf a Ψ) := ((haG.of_le (by norm_num)).inner ℝ (hgΨ.of_le (by norm_num)))
  have hEq : ContDiff ℝ 1 (fun y => fderiv ℝ w y (a y (gradv w y))) :=
    (hdw.clm_apply haW).of_le (by norm_num)
  unfold Zc
  exact (contDiff_const.smul (hw1.smul (haW.of_le (by norm_num)))).sub (contDiff_const.smul
    ((((hBop.smul (haW.of_le (by norm_num))).sub
        (contDiff_const.smul (hEq.smul (hbv.of_le (by norm_num))))).sub
        (contDiff_const.smul ((hw1.pow 2).smul hY))).add
        (contDiff_const.smul (((hw1.pow 2).mul hq).smul (hbv.of_le (by norm_num))))))

lemma Zc_zero {a : E → E →L[ℝ] E} {Ψ : E → ℝ} {τ μ : ℝ} {w : E → ℝ} {x : E}
    (hx : x ∉ tsupport w) : Zc a Ψ τ μ w x = 0 := by
  obtain ⟨h1, h2, h3, -, h5⟩ := vanish_of_notMem (a := a) (Ψ := Ψ) (τ := τ) hx
  simp [Zc, h1, h2, h3, h5]

lemma SB_continuous {a : E → E →L[ℝ] E} (ha : ContDiff ℝ 3 a) {Ψ : E → ℝ} (hΨ : ContDiff ℝ 4 Ψ)
    (τ : ℝ) {w : E → ℝ} (hw : ContDiff ℝ 3 w) :
    Continuous fun x => Sop a Ψ τ w x - Bop a Ψ τ w x := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hgw : ContDiff ℝ 2 (gradv w) := contDiff_gradv (n := 2) hw
  have hgΨ : ContDiff ℝ 3 (gradv Ψ) := contDiff_gradv (n := 3) hΨ
  have haW : ContDiff ℝ 2 (fun y => a y (gradv w y)) := (ha.of_le (by norm_num)).clm_apply hgw
  have haG : ContDiff ℝ 3 (fun y => a y (gradv Ψ y)) := ha.clm_apply hgΨ
  have hbv : ContDiff ℝ 3 (bv a Ψ τ) := contDiff_const.smul haG
  have hdB : ContDiff ℝ 2 (divg (bv a Ψ τ)) := contDiff_divg (n := 2) hbv
  have hdw : ContDiff ℝ 2 (fderiv ℝ w) := hw.fderiv_right (m := 2) (by norm_num)
  have hL : Continuous (Lop a w) := (contDiff_divg (n := 1) haW).continuous
  have hq : Continuous (qf a Ψ) := (haG.continuous.inner hgΨ.continuous)
  have hB : Continuous (Bop a Ψ τ w) :=
    (hdw.continuous.clm_apply hbv.continuous).add ((hdB.continuous.div_const 2).mul hw1.continuous)
  exact ((hL.add ((continuous_const.mul hq).mul hw1.continuous)).sub hB)

/-- **the Carleman estimate**: for `w ∈ C³` supported near `q`, with `Ψ` strongly pseudoconvex
at `q` in the sense of `hpc`, `τ ∫ (|∇w|² + τ² w²) ≤ C ∫ |e^{τΨ} L (e^{−τΨ} w)|²` -/
theorem carleman {a : E → E →L[ℝ] E} (hsym : ∀ x u v, ⟪a x u, v⟫_ℝ = ⟪u, a x v⟫_ℝ)
    (ha : ContDiff ℝ 3 a) {Ψ : E → ℝ} (hΨ : ContDiff ℝ 4 Ψ) (q : E)
    (hpc : ∀ (ζ : E) (t : ℝ), (ζ, t) ≠ 0 → ⟪a q ζ, ζ⟫_ℝ - t ^ 2 * qf a Ψ q = 0 →
      ⟪a q (gradv Ψ q), ζ⟫_ℝ = 0 → 0 < Gf a Ψ q ζ + t ^ 2 * Gf a Ψ q (gradv Ψ q)) :
    ∃ r C τ₀ : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ τ : ℝ, τ₀ ≤ τ → ∀ w : E → ℝ, ContDiff ℝ 3 w →
      tsupport w ⊆ ball q r →
      τ * ∫ x, (‖gradv w x‖ ^ 2 + τ ^ 2 * w x ^ 2) ≤
        C * ∫ x, (Sop a Ψ τ w x - Bop a Ψ τ w x) ^ 2 := by
  obtain ⟨μ, K, c, r, hc, hr, hcoer⟩ := fx_coercive (ha.of_le (by norm_num)) (hΨ.of_le (by norm_num)) q hpc
  have hgΨ : ContDiff ℝ 3 (gradv Ψ) := contDiff_gradv (n := 3) hΨ
  have haG : ContDiff ℝ 3 (fun y => a y (gradv Ψ y)) := ha.clm_apply hgΨ
  have hD0 : ContDiff ℝ 2 (divg (fun z => a z (gradv Ψ z))) := contDiff_divg (n := 2) haG
  have hY0 : ContDiff ℝ 1 (fun y => a y (gradv (divg (fun z => a z (gradv Ψ z))) y)) :=
    (ha.of_le (by norm_num) : ContDiff ℝ 1 a).clm_apply (contDiff_gradv (n := 1) hD0)
  obtain ⟨C1, hC1⟩ := (isCompact_closedBall q r).exists_bound_of_continuousOn
    hD0.continuous.continuousOn
  obtain ⟨C2, hC2⟩ := (isCompact_closedBall q r).exists_bound_of_continuousOn
    (contDiff_divg (n := 0) hY0).continuous.continuousOn
  set Ce := μ ^ 2 + C1 ^ 2 + |C2| with hCe
  have hCe0 : 0 ≤ Ce := by positivity
  refine ⟨r, 2 / c, max 1 (max (K / 2) (2 * Ce / c)), hr, by positivity, ?_⟩
  intro τ hτ w hw hws
  have hτ1 : 1 ≤ τ := (le_max_left _ _).trans hτ
  have hτK : K ≤ 2 * τ := by have := (le_max_left _ _).trans ((le_max_right _ _).trans hτ); linarith
  have hτc : 2 * Ce / c ≤ τ := (le_max_right _ _).trans ((le_max_right _ _).trans hτ)
  have hτ0 : 0 ≤ τ := by linarith
  have hwc : HasCompactSupport w := (isCompact_closedBall q r).of_isClosed_subset
    (isClosed_tsupport w) (hws.trans ball_subset_closedBall)
  -- pointwise inequality
  have hpt : ∀ x, divg (Zc a Ψ τ μ w) x + τ * c * (‖gradv w x‖ ^ 2 + τ ^ 2 * w x ^ 2) -
      Ce * τ ^ 2 * w x ^ 2 ≤ (Sop a Ψ τ w x - Bop a Ψ τ w x) ^ 2 := by
    intro x
    have hm := pi_main hsym ha hΨ hτ0 hτK hw x (μ := μ)
    by_cases hx : x ∈ ball q r
    · have hF := hcoer x hx (gradv w x) (τ * w x)
      have hdB : divg (bv a Ψ τ) x = 2 * τ * divg (fun z => a z (gradv Ψ z)) x :=
        divg_bv τ ((haG.of_le (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero x)
      have hY := divY_eq ha hΨ τ x
      have b1 := hC1 x (ball_subset_closedBall hx)
      have b2 := hC2 x (ball_subset_closedBall hx)
      rw [Real.norm_eq_abs] at b1 b2
      have e1 : divg (bv a Ψ τ) x ^ 2 / 4 ≤ τ ^ 2 * C1 ^ 2 := by
        rw [hdB]
        have : |divg (fun z => a z (gradv Ψ z)) x| ^ 2 ≤ C1 ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) b1 2
        rw [sq_abs] at this
        nlinarith
      have e2 : |divg (fun y => a y (gradv (divg (bv a Ψ τ)) y)) x| / 2 ≤ τ ^ 2 * |C2| := by
        rw [hY, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2), abs_of_nonneg hτ0]
        have : τ ≤ τ ^ 2 := by nlinarith
        have h3 : |divg (fun y => a y (gradv (divg (fun z => a z (gradv Ψ z))) y)) x| ≤ |C2| :=
          b2.trans (le_abs_self _)
        nlinarith [abs_nonneg C2, abs_nonneg (divg (fun y => a y (gradv (divg (fun z => a z (gradv Ψ z))) y)) x)]
      have herr : (μ ^ 2 * τ ^ 2 + divg (bv a Ψ τ) x ^ 2 / 4 +
          |divg (fun y => a y (gradv (divg (bv a Ψ τ)) y)) x| / 2) * w x ^ 2 ≤ Ce * τ ^ 2 * w x ^ 2 := by
        have : (μ ^ 2 * τ ^ 2 + divg (bv a Ψ τ) x ^ 2 / 4 +
          |divg (fun y => a y (gradv (divg (bv a Ψ τ)) y)) x| / 2) ≤ Ce * τ ^ 2 := by
          rw [hCe]; nlinarith
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      have hF' : τ * c * (‖gradv w x‖ ^ 2 + τ ^ 2 * w x ^ 2) ≤
          τ * Fx a Ψ μ K x (gradv w x) (τ * w x) := by
        rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hτ0
        calc c * (‖gradv w x‖ ^ 2 + τ ^ 2 * w x ^ 2) = c * (‖gradv w x‖ ^ 2 + (τ * w x) ^ 2) := by ring
          _ ≤ _ := hF
      linarith
    · have hxs : x ∉ tsupport w := fun h => hx (hws h)
      obtain ⟨h1, h2, -, -, -⟩ := vanish_of_notMem (a := a) (Ψ := Ψ) (τ := τ) hxs
      rw [h1, h2] at hm ⊢
      have : Fx a Ψ μ K x 0 (τ * 0) = 0 := by simp [Fx, Gf, qf]
      rw [this] at hm
      simp only [norm_zero] at ⊢
      nlinarith [hm]
  -- integrate
  have hZ1 : ContDiff ℝ 1 (Zc a Ψ τ μ w) := Zc_contDiff ha hΨ τ μ hw
  have hZs : HasCompactSupport (Zc a Ψ τ μ w) := hwc.mono' fun x hx =>
    by_contra fun h => hx (Zc_zero h)
  have hdivZ : ∫ x, divg (Zc a Ψ τ μ w) x = 0 := integral_divg_eq_zero hZ1 hZs
  have hdivc : Continuous (divg (Zc a Ψ τ μ w)) := (contDiff_divg (n := 0) hZ1).continuous
  have hdivs : HasCompactSupport (divg (Zc a Ψ τ μ w)) := hwc.mono' fun x hx => by
    by_contra h
    apply hx
    have hx' : (Zc a Ψ τ μ w) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds h] with y hy using Zc_zero hy
    simp [divg, hx'.fderiv_eq]
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hgc : Continuous (gradv w) := (contDiff_gradv (n := 1) (hw.of_le (by norm_num))).continuous
  have hf1c : Continuous fun x => ‖gradv w x‖ ^ 2 + τ ^ 2 * w x ^ 2 :=
    (hgc.norm.pow 2).add (continuous_const.mul (hw1.continuous.pow 2))
  have hf1s : HasCompactSupport fun x => ‖gradv w x‖ ^ 2 + τ ^ 2 * w x ^ 2 := hwc.mono' fun x hx => by
    by_contra h
    obtain ⟨h1, h2, -, -, -⟩ := vanish_of_notMem (a := a) (Ψ := Ψ) (τ := τ) h
    exact hx (by simp [h1, h2])
  have hf2s : HasCompactSupport fun x => w x ^ 2 := hwc.mono' fun x hx => by
    by_contra h
    exact hx (by simp [(vanish_of_notMem (a := a) (Ψ := Ψ) (τ := τ) h).1])
  have hSBs : HasCompactSupport fun x => (Sop a Ψ τ w x - Bop a Ψ τ w x) ^ 2 := hwc.mono' fun x hx => by
    by_contra h
    obtain ⟨-, -, -, h4, h5⟩ := vanish_of_notMem (a := a) (Ψ := Ψ) (τ := τ) h
    exact hx (by simp [h4, h5])
  have i0 : Integrable (divg (Zc a Ψ τ μ w)) := hdivc.integrable_of_hasCompactSupport hdivs
  have i1 : Integrable fun x => ‖gradv w x‖ ^ 2 + τ ^ 2 * w x ^ 2 := hf1c.integrable_of_hasCompactSupport hf1s
  have i2 : Integrable fun x => w x ^ 2 := (hw1.continuous.pow 2).integrable_of_hasCompactSupport hf2s
  have i3 : Integrable fun x => (Sop a Ψ τ w x - Bop a Ψ τ w x) ^ 2 :=
    ((SB_continuous ha hΨ τ hw).pow 2).integrable_of_hasCompactSupport hSBs
  have i1' : Integrable fun x => τ * c * (‖gradv w x‖ ^ 2 + τ ^ 2 * w x ^ 2) := i1.const_mul _
  have i2' : Integrable fun x => Ce * τ ^ 2 * w x ^ 2 := i2.const_mul _
  have iA : Integrable fun x => divg (Zc a Ψ τ μ w) x + τ * c * (‖gradv w x‖ ^ 2 + τ ^ 2 * w x ^ 2) :=
    i0.add i1'
  have iL : Integrable fun x => divg (Zc a Ψ τ μ w) x + τ * c * (‖gradv w x‖ ^ 2 + τ ^ 2 * w x ^ 2) -
      Ce * τ ^ 2 * w x ^ 2 := iA.sub i2'
  have hint := integral_mono iL i3 hpt
  rw [integral_sub iA i2', integral_add i0 i1', integral_const_mul, integral_const_mul, hdivZ] at hint
  set I1 := ∫ x, (‖gradv w x‖ ^ 2 + τ ^ 2 * w x ^ 2)
  set I2 := ∫ x, w x ^ 2
  set I3 := ∫ x, (Sop a Ψ τ w x - Bop a Ψ τ w x) ^ 2
  have hI2 : τ ^ 2 * I2 ≤ I1 := by
    have := integral_mono (i2.const_mul (τ ^ 2)) i1 (fun x => by
      simp only; nlinarith [sq_nonneg ‖gradv w x‖])
    rwa [integral_const_mul] at this
  have hI20 : 0 ≤ I2 := integral_nonneg fun x => sq_nonneg _
  have hCeτ : Ce * τ ^ 2 * I2 ≤ c / 2 * τ * I1 := by
    have h1 : Ce ≤ c / 2 * τ := by
      rw [div_le_iff₀ hc] at hτc; linarith
    calc Ce * τ ^ 2 * I2 ≤ c / 2 * τ * (τ ^ 2 * I2) := by
          have := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg τ) hI20)
          nlinarith
      _ ≤ c / 2 * τ * I1 := mul_le_mul_of_nonneg_left hI2 (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith

end InverseProblemsLean.PDE
