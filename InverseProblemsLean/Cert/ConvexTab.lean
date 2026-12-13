import InverseProblemsLean.Cert.Gamma
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Interval enclosures of a convex function from a table of point enclosures

Grid `g_i = g0 + i h` (fixed point), table `tab i ∋ f(g_i)`.  For `x ∈ [g_j, g_{j+1}]`, convexity
gives `f x ≤ max (f g_j) (f g_{j+1})` and the secant bounds
`f x ≥ f g_j + min 0 (f g_j - f g_{j-1})`, `f x ≥ f g_{j+1} - max 0 (f g_{j+2} - f g_{j+1})`.
-/

open Set Real

namespace InverseProblemsLean.Cert

/-- secant lower bound to the right of `a` -/
lemma convex_lower_left {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f) {p a t h : ℝ}
    (hp : p ∈ s) (ht : t ∈ s) (hh : 0 < h) (hpa : a = p + h) (hat : a ≤ t) (hta : t ≤ a + h) :
    f a + min 0 (f a - f p) ≤ f t := by
  rcases hat.eq_or_lt with h0 | h1
  · subst h0; have := min_le_left 0 (f a - f p); linarith
  · have hpa' : p < a := by linarith
    have hs := hf.slope_mono_adjacent hp ht hpa' h1
    rw [show a - p = h by linarith, div_le_div_iff₀ hh (by linarith)] at hs
    have hl0 : 0 < (t - a) / h := div_pos (by linarith) hh
    have hl1 : (t - a) / h ≤ 1 := by rw [div_le_one hh]; linarith
    -- `f t - f a ≥ (f a - f p) (t - a)/h`
    have key : (f a - f p) * ((t - a) / h) ≤ f t - f a := by
      rw [mul_div_assoc']; rw [div_le_iff₀ hh]; linarith
    rcases le_total 0 (f a - f p) with hd | hd
    · rw [min_eq_left hd]; nlinarith
    · rw [min_eq_right hd]; nlinarith

/-- secant lower bound to the left of `b` -/
lemma convex_lower_right {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f) {b q t h : ℝ}
    (hq : q ∈ s) (ht : t ∈ s) (hh : 0 < h) (hbq : q = b + h) (htb : t ≤ b) (hbt : b - h ≤ t) :
    f b - max 0 (f q - f b) ≤ f t := by
  rcases htb.eq_or_lt with h0 | h1
  · subst h0; have := le_max_left 0 (f q - f t); linarith
  · have hbq' : b < q := by linarith
    have hs := hf.slope_mono_adjacent ht hq h1 hbq'
    rw [show q - b = h by linarith, div_le_div_iff₀ (by linarith) hh] at hs
    have key : f b - f t ≤ (f q - f b) * ((b - t) / h) := by
      rw [mul_div_assoc', le_div_iff₀ hh]; linarith
    have hl0 : 0 < (b - t) / h := div_pos (by linarith) hh
    have hl1 : (b - t) / h ≤ 1 := by rw [div_le_one hh]; linarith
    rcases le_total 0 (f q - f b) with hd | hd
    · rw [max_eq_right hd]; nlinarith
    · rw [max_eq_left hd]; nlinarith

/-- a table of point enclosures on a uniform grid -/
structure Tab where
  g0 : ℤ
  hU : ℤ
  N : ℕ
  tab : ℕ → I
  gmin : ℤ

namespace Tab

/-- grid point (fixed point) -/
def gp (T : Tab) (i : ℕ) : ℤ := T.g0 + i * T.hU

/-- lower bound on the cell `[g_j, g_{j+1}]` -/
def cellLo (T : Tab) (j : ℕ) : ℤ :=
  max ((T.tab j).lo + min 0 ((T.tab j).lo - (T.tab (j - 1)).hi))
    ((T.tab (j + 1)).lo - max 0 ((T.tab (j + 2)).hi - (T.tab (j + 1)).lo))

/-- the minimum of `cellLo` over `[j0, j0 + n]` -/
def minCells (T : Tab) (j0 : ℕ) : ℕ → ℤ
  | 0 => T.cellLo j0
  | n + 1 => min (T.cellLo j0) (T.minCells (j0 + 1) n)

lemma minCells_le (T : Tab) (j0 n j : ℕ) (h1 : j0 ≤ j) (h2 : j ≤ j0 + n) :
    T.minCells j0 n ≤ T.cellLo j := by
  induction n generalizing j0 with
  | zero => have : j = j0 := by omega
            subst this; simp [minCells]
  | succ n ih =>
    simp only [minCells]
    rcases h1.eq_or_lt with h | h
    · subst h; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (j0 + 1) (by omega) (by omega))

/-- the cell indices of an interval -/
def ia (T : Tab) (a : I) : ℤ := (a.lo - T.g0) / T.hU
def ib (T : Tab) (a : I) : ℤ := max (-((-(a.hi - T.g0)) / T.hU)) (T.ia a + 1)

/-- the enclosure -/
def eval (T : Tab) (a : I) : I :=
  ⟨if T.ib a - T.ia a ≤ 8 then T.minCells (T.ia a).toNat (T.ib a - T.ia a - 1).toNat else T.gmin,
   max (T.tab (T.ia a).toNat).hi (T.tab (T.ib a).toNat).hi⟩

/-- validity of a table for `f` (convex on `s`) -/
structure Valid (T : Tab) (f : ℝ → ℝ) (s : Set ℝ) : Prop where
  hU : 0 < T.hU
  mem : ∀ i ≤ T.N, (T.tab i).mem (f (val (T.gp i)))
  dom : ∀ i ≤ T.N, val (T.gp i) ∈ s
  gmin : ∀ j, 1 ≤ j → j + 2 ≤ T.N → T.gmin ≤ T.cellLo j

lemma val_gp (T : Tab) (i : ℕ) : val (T.gp i) = val T.g0 + i * val T.hU := by
  unfold gp val; push_cast; ring

lemma mono_val : Monotone val := fun m n h =>
  div_le_div_of_nonneg_right (by exact_mod_cast h) S_real_pos.le

/-- the cell bound is a lower bound on the cell -/
lemma cellLo_le {T : Tab} {f : ℝ → ℝ} {s : Set ℝ} (hT : T.Valid f s) (hf : ConvexOn ℝ s f)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 2 ≤ T.N) {x : ℝ} (hx : x ∈ s)
    (hl : val (T.gp j) ≤ x) (hr : x ≤ val (T.gp (j + 1))) : val (T.cellLo j) ≤ f x := by
  have hh : 0 < val T.hU := div_pos (by exact_mod_cast hT.hU) S_real_pos
  have g1 := T.val_gp (j - 1); have g2 := T.val_gp j; have g3 := T.val_gp (j + 1)
  have g4 := T.val_gp (j + 2)
  have hjc : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1]; simp
  rw [hjc] at g1; push_cast at g3 g4
  have m0 := hT.mem (j - 1) (by omega); have m1 := hT.mem j (by omega)
  have m2 := hT.mem (j + 1) (by omega); have m3 := hT.mem (j + 2) hj2
  have L := convex_lower_left hf (hT.dom (j - 1) (by omega)) hx hh (by rw [g2, g1]; ring) hl
    (by rw [g3] at hr; rw [g2]; linarith)
  have R := convex_lower_right hf (hT.dom (j + 2) hj2) hx hh (by rw [g4, g3]; ring) hr
    (by rw [g2] at hl; rw [g3]; linarith)
  unfold cellLo
  rw [mono_val.map_max]
  refine max_le ?_ ?_
  · rw [I.val_add, mono_val.map_min, I.val_sub]
    refine le_trans ?_ L
    have : min (val 0) (val (T.tab j).lo - val (T.tab (j - 1)).hi) ≤
        min 0 (f (val (T.gp j)) - f (val (T.gp (j - 1)))) := by
      have : val (0:ℤ) = 0 := by simp [val]
      rw [this]; exact min_le_min le_rfl (by linarith [m1.1, m0.2])
    linarith [m1.1]
  · rw [I.val_sub, mono_val.map_max, I.val_sub]
    refine le_trans ?_ R
    have : max 0 (f (val (T.gp (j + 2))) - f (val (T.gp (j + 1)))) ≤
        max (val 0) (val (T.tab (j + 2)).hi - val (T.tab (j + 1)).lo) := by
      have : val (0:ℤ) = 0 := by simp [val]
      rw [this]; exact max_le_max le_rfl (by linarith [m3.2, m2.1])
    linarith [m2.1]

/-- **soundness of the table enclosure** -/
theorem mem_eval {T : Tab} {f : ℝ → ℝ} {s : Set ℝ} (hT : T.Valid f s) (hf : ConvexOn ℝ s f)
    {a : I} {x : ℝ} (ha : a.mem x) (h1 : 1 ≤ T.ia a) (h2 : T.ib a + 1 ≤ T.N) :
    (T.eval a).mem (f x) := by
  set i := T.ia a with hi
  set j := T.ib a with hj
  have hU := hT.hU
  have hS := S_real_pos
  have hh : 0 < val T.hU := div_pos (by exact_mod_cast hU) hS
  have hij : i + 1 ≤ j := le_max_right _ _
  have hi0 : 0 ≤ i := by omega
  have hin : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg hi0
  have hjn : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg (by omega)
  -- the grid points bracket `x`
  have hgi : val (T.gp i.toNat) ≤ x := by
    refine le_trans (mono_val ?_) ha.1
    unfold gp; rw [hin]
    have := Int.ediv_mul_le (a.lo - T.g0) hU.ne'
    rw [hi]; unfold ia; linarith
  have hgj : x ≤ val (T.gp j.toNat) := by
    refine ha.2.trans (mono_val ?_)
    unfold gp; rw [hjn]
    have hc : a.hi - T.g0 ≤ (-((-(a.hi - T.g0)) / T.hU)) * T.hU := by
      have := Int.ediv_mul_le (-(a.hi - T.g0)) hU.ne'; linarith
    have : -((-(a.hi - T.g0)) / T.hU) ≤ j := le_max_left _ _
    nlinarith
  have hsc : Set.OrdConnected s := convex_iff_ordConnected.mp hf.1
  have hxs : x ∈ s := hsc.out (hT.dom _ (by omega)) (hT.dom _ (by omega)) ⟨hgi, hgj⟩
  unfold eval I.mem
  constructor
  · -- the cell containing `x`
    set r : ℝ := (x - val T.g0) / val T.hU with hr
    have hvg : ∀ n : ℤ, val (T.g0 + n * T.hU) = val T.g0 + n * val T.hU := fun n => by
      unfold val; push_cast; ring
    have hri : (i : ℝ) ≤ r := by
      rw [hr, le_div_iff₀ hh]; have := hgi; unfold gp at this; rw [hin, hvg] at this; linarith
    have hrj : r ≤ j := by
      rw [hr, div_le_iff₀ hh]; have := hgj; unfold gp at this; rw [hjn, hvg] at this; linarith
    set m : ℤ := min ⌊r⌋ (j - 1) with hm
    have hmi : i ≤ m := le_min (Int.le_floor.mpr (by exact_mod_cast hri)) (by omega)
    have hk : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
    have hgk : val (T.gp m.toNat) ≤ x := by
      unfold gp; rw [hk, hvg]
      have : (m : ℝ) ≤ r := (Int.cast_le.mpr (min_le_left _ _)).trans (Int.floor_le r)
      rw [hr, le_div_iff₀ hh] at this; linarith
    have hgk1 : x ≤ val (T.gp (m.toNat + 1)) := by
      unfold gp; push_cast; rw [hk, show T.g0 + (m + 1) * T.hU = T.g0 + (m + 1) * T.hU from rfl,
        hvg]
      push_cast
      rcases min_choice ⌊r⌋ (j - 1) with h | h
      · have := Int.lt_floor_add_one r
        rw [← hm, h] at *
        rw [hr, div_lt_iff₀ hh] at this; linarith
      · rw [← hm] at h; rw [h]; push_cast
        have := hgj; unfold gp at this; rw [hjn, hvg] at this; linarith
    have hcl := cellLo_le hT hf (j := m.toNat) (by omega) (by omega) hxs hgk hgk1
    refine le_trans (mono_val ?_) hcl
    split_ifs with hc
    · exact minCells_le T _ _ _ (by omega) (by omega)
    · exact hT.gmin _ (by omega) (by omega)
  · have hseg : x ∈ segment ℝ (val (T.gp i.toNat)) (val (T.gp j.toNat)) := by
      rw [segment_eq_Icc (hgi.trans hgj)]; exact ⟨hgi, hgj⟩
    have := hf.le_on_segment (hT.dom _ (by omega)) (hT.dom _ (by omega)) hseg
    refine this.trans ?_
    rw [mono_val.map_max]
    exact max_le_max (hT.mem _ (by omega)).2 (hT.mem _ (by omega)).2

end Tab
end InverseProblemsLean.Cert
