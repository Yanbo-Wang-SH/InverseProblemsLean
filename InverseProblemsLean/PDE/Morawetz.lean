import InverseProblemsLean.PDE.Green
import InverseProblemsLean.PDE.WKB
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The Morawetz identity for `Δ + k² N`

For `v = a + i b` (`a, b` real, `C²`), `N, α ∈ C¹` real and `β` a real constant, with the
multiplier `M v = x·∇v − ikβ v + α v` (`β, α ∈ C¹`), i.e. `Re M v = x·∇a + kβ b + α a`, `Im M v = x·∇b − kβ a + α b`,
and the real vector field
`Q = 2 (Re Mv ∇a + Im Mv ∇b) + (k² N |v|² − |∇v|²) x`,
we have (`morawetz_identity`, [GPS, Lemma 4.1] with `A = I`)
`div Q = 2 Re(conj(Mv) (Δ + k²N) v) + (2α − d + 2)|∇v|² + ((d − 2α)N + x·∇N) k²|v|² + 2 Re(v̄ ∇v·∇α)
  + 2 Re(ik v̄ ∇v·∇β)`.
-/

open Filter Topology InnerProductSpace Module Laplacian

namespace InverseProblemsLean.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma divg_add {F G : E → E} {x : E} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divg (fun y => F y + G y) x = divg F x + divg G x := by
  unfold divg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun y => F y + G y) = F + G from rfl, fderiv_add hF hG]
  simp [inner_add_left]

lemma sum_fderiv_mul_fderiv (u v : E → ℝ) (x : E) :
    ∑ i, fderiv ℝ v x (bas E i) * fderiv ℝ u x (bas E i) = fderiv ℝ v x (gradv u x) := by
  simp only [gradv, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `div (φ ∇u) = φ Δu + ∇φ·∇u` -/
lemma divg_smul_gradv' {u v : E → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) (x : E) :
    divg (fun y => v y • gradv u y) x = v x * Δ u x + fderiv ℝ v x (gradv u x) := by
  rw [divg_smul_gradv hu hv, sum_fderiv_mul_fderiv]

lemma sum_inner_bas (x : E) : ∑ i, ⟪x, bas E i⟫_ℝ • bas E i = x := by
  conv_rhs => rw [← (bas E).sum_repr' x]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]

/-- `div (w x) = d w + x·∇w` -/
lemma divg_smul_id {w : E → ℝ} {x : E} (hw : DifferentiableAt ℝ w x) :
    divg (fun y => w y • y) x = finrank ℝ E * w x + fderiv ℝ w x x := by
  have h : HasFDerivAt (fun y => w y • y) ((fderiv ℝ w x).smulRight x + w x • ContinuousLinearMap.id ℝ E) x := by
    have := hw.hasFDerivAt.smul (hasFDerivAt_id x)
    rw [add_comm]; exact this
  unfold divg
  rw [h.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_add', Pi.add_apply, inner_add_left,
    real_inner_smul_left, Finset.sum_add_distrib]
  have h1 : ∑ i, fderiv ℝ w x (bas E i) * ⟪x, bas E i⟫_ℝ = fderiv ℝ w x x := by
    have e := congrArg (fderiv ℝ w x) (sum_inner_bas x)
    rw [← e]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i : Fin (finrank ℝ E), w x * ⟪bas E i, bas E i⟫_ℝ = finrank ℝ E * w x := by
    simp [(bas E).orthonormal.1]
  rw [h1, h2]; ring


lemma fderiv_gradv_self (a : E → ℝ) (x : E) : fderiv ℝ a x (gradv a x) = gradSq a x := by
  simp only [gradv, gradSq, map_sum, map_smul, smul_eq_mul, sq]

lemma fderiv_gradv_comm (a b : E → ℝ) (x : E) :
    fderiv ℝ b x (gradv a x) = fderiv ℝ a x (gradv b x) := by
  simp only [gradv, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma D2_symm {a : E → ℝ} (ha : ContDiff ℝ 2 a) (x u v : E) :
    fderiv ℝ (fderiv ℝ a) x u v = fderiv ℝ (fderiv ℝ a) x v u :=
  ((ha.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)) u v

lemma hasFDerivAt_fderiv_self {a : E → ℝ} (ha : ContDiff ℝ 2 a) (x : E) :
    HasFDerivAt (fun y => fderiv ℝ a y y)
      ((fderiv ℝ a x).comp (ContinuousLinearMap.id ℝ E) + (fderiv ℝ (fderiv ℝ a) x).flip x) x := by
  have hd : Differentiable ℝ (fderiv ℝ a) :=
    (ha.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact (hd x).hasFDerivAt.clm_apply (hasFDerivAt_id x)

lemma hasFDerivAt_gradSq {a : E → ℝ} (ha : ContDiff ℝ 2 a) (x : E) :
    HasFDerivAt (gradSq a)
      (∑ i, (2 * fderiv ℝ a x (bas E i)) • (fderiv ℝ (fderiv ℝ a) x).flip (bas E i)) x := by
  have hd : Differentiable ℝ (fderiv ℝ a) :=
    (ha.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : gradSq a = fun y => ∑ i, fderiv ℝ a y (bas E i) ^ 2 := rfl
  rw [e]
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have h1 : HasFDerivAt (fun y => fderiv ℝ a y (bas E i))
      ((fderiv ℝ (fderiv ℝ a) x).flip (bas E i)) x := by
    have := (hd x).hasFDerivAt.clm_apply (hasFDerivAt_const (bas E i) x)
    simpa using this
  have := h1.pow 2
  convert this using 1
  ext v; simp

lemma fderiv_gradSq_apply {a : E → ℝ} (ha : ContDiff ℝ 2 a) (x v : E) :
    fderiv ℝ (gradSq a) x v = 2 * fderiv ℝ (fderiv ℝ a) x v (gradv a x) := by
  rw [(hasFDerivAt_gradSq ha x).fderiv]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, gradv, map_sum, map_smul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `Re M v = x·∇a + kβ b + α a` -/
noncomputable def mPa (k : ℝ) (β α a b : E → ℝ) (y : E) : ℝ :=
  fderiv ℝ a y y + k * β y * b y + α y * a y

/-- `Im M v = x·∇b − kβ a + α b` -/
noncomputable def mPb (k : ℝ) (β α a b : E → ℝ) (y : E) : ℝ :=
  fderiv ℝ b y y - k * β y * a y + α y * b y

/-- `k² N |v|² − |∇v|²` -/
noncomputable def mW (k : ℝ) (N a b : E → ℝ) (y : E) : ℝ :=
  k ^ 2 * N y * (a y ^ 2 + b y ^ 2) - (gradSq a y + gradSq b y)

/-- the Morawetz vector field `Q = 2 Re(conj(Mv) ∇v) + (k²N|v|² − |∇v|²) x` -/
noncomputable def mQ (k : ℝ) (β N α a b : E → ℝ) (y : E) : E :=
  (2 * mPa k β α a b y) • gradv a y + (2 * mPb k β α a b y) • gradv b y + mW k N a b y • y

variable {a b N α β : E → ℝ}

lemma contDiff_fderiv_self (ha : ContDiff ℝ 2 a) : ContDiff ℝ 1 (fun y => fderiv ℝ a y y) :=
  (ha.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_id

lemma contDiff_gradSq (ha : ContDiff ℝ 2 a) : ContDiff ℝ 1 (gradSq a) := by
  have e : gradSq a = fun y => ∑ i, fderiv ℝ a y (bas E i) ^ 2 := rfl
  rw [e]
  exact ContDiff.sum fun i _ =>
    ((ha.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).pow 2

lemma contDiff_mPa (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hα : ContDiff ℝ 1 α)
    (hβ : ContDiff ℝ 1 β) (k : ℝ) : ContDiff ℝ 1 (mPa k β α a b) :=
  ((contDiff_fderiv_self ha).add ((contDiff_const.mul hβ).mul (hb.of_le (by norm_num)))).add
    (hα.mul (ha.of_le (by norm_num)))

lemma contDiff_mPb (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hα : ContDiff ℝ 1 α)
    (hβ : ContDiff ℝ 1 β) (k : ℝ) : ContDiff ℝ 1 (mPb k β α a b) :=
  ((contDiff_fderiv_self hb).sub ((contDiff_const.mul hβ).mul (ha.of_le (by norm_num)))).add
    (hα.mul (hb.of_le (by norm_num)))

lemma contDiff_mW (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hN : ContDiff ℝ 1 N) (k : ℝ) :
    ContDiff ℝ 1 (mW k N a b) :=
  ((contDiff_const.mul hN).mul (((ha.of_le (by norm_num)).pow 2).add
    ((hb.of_le (by norm_num)).pow 2))).sub ((contDiff_gradSq ha).add (contDiff_gradSq hb))

lemma contDiff_mQ (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hN : ContDiff ℝ 1 N)
    (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β) (k : ℝ) : ContDiff ℝ 1 (mQ k β N α a b) :=
  (((contDiff_const.mul (contDiff_mPa ha hb hα hβ k)).smul (gradv_contDiff ha)).add
    ((contDiff_const.mul (contDiff_mPb ha hb hα hβ k)).smul (gradv_contDiff hb))).add
    ((contDiff_mW ha hb hN k).smul contDiff_id)

lemma fderiv_mPa_apply (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hα : ContDiff ℝ 1 α)
    (hβ : ContDiff ℝ 1 β) (k : ℝ) (x v : E) :
    fderiv ℝ (mPa k β α a b) x v = fderiv ℝ (fderiv ℝ a) x v x + fderiv ℝ a x v +
      k * (fderiv ℝ β x v * b x + β x * fderiv ℝ b x v) +
      (fderiv ℝ α x v * a x + α x * fderiv ℝ a x v) := by
  have hβd := (hβ.differentiable (by norm_num)) x
  have hbd := (hb.differentiable (by norm_num)) x
  have had := (ha.differentiable (by norm_num)) x
  have hαd := (hα.differentiable (by norm_num)) x
  have h := ((hasFDerivAt_fderiv_self ha x).add ((hβd.hasFDerivAt.const_mul k).mul hbd.hasFDerivAt)).add
    (hαd.hasFDerivAt.mul had.hasFDerivAt)
  rw [HasFDerivAt.fderiv (f := mPa k β α a b) h]
  simp; ring

lemma fderiv_mPb_apply (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hα : ContDiff ℝ 1 α)
    (hβ : ContDiff ℝ 1 β) (k : ℝ) (x v : E) :
    fderiv ℝ (mPb k β α a b) x v = fderiv ℝ (fderiv ℝ b) x v x + fderiv ℝ b x v -
      k * (fderiv ℝ β x v * a x + β x * fderiv ℝ a x v) +
      (fderiv ℝ α x v * b x + α x * fderiv ℝ b x v) := by
  have hβd := (hβ.differentiable (by norm_num)) x
  have hbd := (hb.differentiable (by norm_num)) x
  have had := (ha.differentiable (by norm_num)) x
  have hαd := (hα.differentiable (by norm_num)) x
  have h := ((hasFDerivAt_fderiv_self hb x).sub ((hβd.hasFDerivAt.const_mul k).mul had.hasFDerivAt)).add
    (hαd.hasFDerivAt.mul hbd.hasFDerivAt)
  rw [HasFDerivAt.fderiv (f := mPb k β α a b) h]
  simp; ring

lemma fderiv_mW_apply (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hN : ContDiff ℝ 1 N)
    (k : ℝ) (x v : E) :
    fderiv ℝ (mW k N a b) x v = k ^ 2 * (fderiv ℝ N x v * (a x ^ 2 + b x ^ 2) +
      N x * (2 * a x * fderiv ℝ a x v + 2 * b x * fderiv ℝ b x v)) -
      (2 * fderiv ℝ (fderiv ℝ a) x v (gradv a x) + 2 * fderiv ℝ (fderiv ℝ b) x v (gradv b x)) := by
  have hbd := (hb.differentiable (by norm_num)) x
  have had := (ha.differentiable (by norm_num)) x
  have hNd := (hN.differentiable (by norm_num)) x
  have h := ((hNd.hasFDerivAt.const_mul (k ^ 2)).mul ((had.hasFDerivAt.pow 2).add
    (hbd.hasFDerivAt.pow 2))).sub ((hasFDerivAt_gradSq ha x).add (hasFDerivAt_gradSq hb x))
  rw [HasFDerivAt.fderiv (f := mW k N a b) h]
  have e1 := fderiv_gradSq_apply ha x v
  have e2 := fderiv_gradSq_apply hb x v
  rw [(hasFDerivAt_gradSq ha x).fderiv] at e1
  rw [(hasFDerivAt_gradSq hb x).fderiv] at e2
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply] at *
  rw [e1, e2]
  simp; ring

/-- **the Morawetz identity** ([GPS, Lemma 4.1], `A = I`) -/
theorem morawetz_identity (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hN : ContDiff ℝ 1 N)
    (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β) (k : ℝ) (x : E) :
    divg (mQ k β N α a b) x =
      2 * (mPa k β α a b x * (Δ a x + k ^ 2 * N x * a x) +
        mPb k β α a b x * (Δ b x + k ^ 2 * N x * b x)) +
      (2 * α x - finrank ℝ E + 2) * (gradSq a x + gradSq b x) +
      ((finrank ℝ E - 2 * α x) * N x + fderiv ℝ N x x) * k ^ 2 * (a x ^ 2 + b x ^ 2) +
      2 * (a x * fderiv ℝ α x (gradv a x) + b x * fderiv ℝ α x (gradv b x)) +
      2 * k * (b x * fderiv ℝ β x (gradv a x) - a x * fderiv ℝ β x (gradv b x)) := by
  have hPa := contDiff_mPa ha hb hα hβ k
  have hPb := contDiff_mPb ha hb hα hβ k
  have hW := contDiff_mW ha hb hN k
  have d1 : ContDiff ℝ 1 fun y => (2 * mPa k β α a b y) • gradv a y :=
    (contDiff_const.mul hPa).smul (gradv_contDiff ha)
  have d2 : ContDiff ℝ 1 fun y => (2 * mPb k β α a b y) • gradv b y :=
    (contDiff_const.mul hPb).smul (gradv_contDiff hb)
  have d3 : ContDiff ℝ 1 fun y => mW k N a b y • y := hW.smul contDiff_id
  have e0 : mQ k β N α a b = fun y => ((2 * mPa k β α a b y) • gradv a y +
      (2 * mPb k β α a b y) • gradv b y) + mW k N a b y • y := rfl
  rw [e0, divg_add ((d1.add d2).differentiable (by norm_num) x) (d3.differentiable (by norm_num) x),
    divg_add (d1.differentiable (by norm_num) x) (d2.differentiable (by norm_num) x),
    divg_smul_gradv' ha (contDiff_const.mul hPa), divg_smul_gradv' hb (contDiff_const.mul hPb),
    divg_smul_id (hW.differentiable (by norm_num) x)]
  have f1 : fderiv ℝ (fun y => 2 * mPa k β α a b y) x (gradv a x) =
      2 * fderiv ℝ (mPa k β α a b) x (gradv a x) := by
    rw [fderiv_const_mul (hPa.differentiable (by norm_num) x)]; rfl
  have f2 : fderiv ℝ (fun y => 2 * mPb k β α a b y) x (gradv b x) =
      2 * fderiv ℝ (mPb k β α a b) x (gradv b x) := by
    rw [fderiv_const_mul (hPb.differentiable (by norm_num) x)]; rfl
  rw [f1, f2, fderiv_mPa_apply ha hb hα hβ, fderiv_mPb_apply ha hb hα hβ, fderiv_mW_apply ha hb hN,
    D2_symm ha x (gradv a x) x, D2_symm hb x (gradv b x) x, fderiv_gradv_self a x,
    fderiv_gradv_self b x, fderiv_gradv_comm a b x]
  simp only [mPa, mPb, mW]
  ring

end InverseProblemsLean.PDE
