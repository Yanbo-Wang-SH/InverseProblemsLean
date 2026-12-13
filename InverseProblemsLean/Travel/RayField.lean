import InverseProblemsLean.ODE.C2
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# The ray (Hamiltonian) vector field of a refractive index, with a cut-off

`H(x,p) = |p|²/(2n(x)²)`, `ẋ = p/n²`, `ṗ = (|p|²/n³)∇n`.  Multiplying by a smooth compactly
supported cut-off `c(x,p) ≥ 0` gives a `C²` field `V_c = c V` with compact support, hence with
bounded first and second derivatives, so `flow_C1_of_C2` applies; `H` is still conserved
(`DH · V = 0`), and where `c = 1` the trajectories are the rays.
-/

open Set Filter Topology InnerProductSpace
open scoped NNReal Gradient

namespace InverseProblemsLean.Travel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- the ray field -/
noncomputable def rayV (n : F → ℝ) (z : F × F) : F × F :=
  ((n z.1)⁻¹ ^ 2 • z.2, (‖z.2‖ ^ 2 * (n z.1)⁻¹ ^ 3) • ∇ n z.1)

/-- the Hamiltonian -/
noncomputable def ham (n : F → ℝ) (z : F × F) : ℝ := ‖z.2‖ ^ 2 / (2 * n z.1 ^ 2)

/-- the cut-off field -/
noncomputable def rayVc (n : F → ℝ) (c : F × F → ℝ) (z : F × F) : F × F := c z • rayV n z

variable {n : F → ℝ} (hn : ContDiff ℝ 3 n) (hpos : ∀ x, 0 < n x)
include hn hpos

lemma contDiff_grad : ContDiff ℝ 2 (∇ n) := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ n) := hn.fderiv_right (by norm_num)
  have : ∇ n = (toDual ℝ F).symm ∘ fderiv ℝ n := by funext x; rfl
  rw [this]
  exact (toDual ℝ F).symm.toContinuousLinearEquiv.contDiff.comp h1

lemma contDiff_inv_n : ContDiff ℝ 3 fun x => (n x)⁻¹ :=
  hn.inv fun x => (hpos x).ne'

lemma contDiff_rayV : ContDiff ℝ 2 (rayV n) := by
  have hi := (contDiff_inv_n hn hpos).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hg := contDiff_grad hn hpos
  unfold rayV
  refine ContDiff.prodMk ?_ ?_
  · exact ((hi.comp contDiff_fst).pow 2).smul contDiff_snd
  · exact ((contDiff_snd.norm_sq ℝ).mul ((hi.comp contDiff_fst).pow 3)).smul (hg.comp contDiff_fst)

variable {c : F × F → ℝ} (hc : ContDiff ℝ 2 c) (hcs : HasCompactSupport c)
include hc hcs

lemma contDiff_rayVc : ContDiff ℝ 2 (rayVc n c) := hc.smul (contDiff_rayV hn hpos)

lemma hasCompactSupport_rayVc : HasCompactSupport (rayVc n c) :=
  hcs.smul_right

end InverseProblemsLean.Travel
