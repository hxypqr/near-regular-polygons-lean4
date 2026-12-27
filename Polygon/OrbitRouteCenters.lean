import Polygon.OrbitRouteGap

/-! # A finite list of angular centers for each marked development

All vertices of all tiles up to the travel bound are included, with
a two-letter margin for chart changes. Reversing the word preserves
this bound. The list size is independent of the marked polygon and
of the starting vertex. Centers need not stay separated. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Angular
open Set Real OrbitMark
variable {n : ℕ} [NeZero n] {K : Body} {x : space n} {i j : Fin n}
    {B L r : ℝ} {p d v : Plane} {w : List (Fin n)}

def charts (n : ℕ) [NeZero n] (B : ℝ) :=
  (Set.univ : Set (Fin n)) ×ˢ alphabet n (B+1)

theorem charts_finite (n : ℕ) [NeZero n] (B : ℝ) : (charts n B).Finite :=
  finite_univ.prod (finite_alphabet _ _)

def tip (x : space n) (i : Fin n) (z : Fin n × List (Fin n)) : Plane :=
  Path.iso x z.2 (point z.1 x) - point i x

def tips (x : space n) (i : Fin n) (B : ℝ) : Set Plane :=
  tip x i '' charts n B

theorem tips_finite (x : space n) (i : Fin n) (B : ℝ) : (tips x i B).Finite :=
  (charts_finite n B).image _

def unitDir (v : Plane) := ‖v‖⁻¹ • v

def centers (x : space n) (i : Fin n) (B r : ℝ) : Set Plane :=
  unitDir '' {v ∈ tips x i B | r/2 ≤ ‖v‖}

theorem centers_finite (x : space n) (i : Fin n) (B r : ℝ) :
    (centers x i B r).Finite :=
  ((tips_finite x i B).subset (sep_subset ..)).image _

theorem center_count (x : space n) (i : Fin n) (B r : ℝ) :
    (centers x i B r).ncard ≤ (charts n B).ncard :=
  (ncard_image_le ((tips_finite x i B).subset (sep_subset ..))).trans
    ((ncard_le_ncard (sep_subset ..) (tips_finite x i B)).trans
      (ncard_image_le (charts_finite n B)))

lemma unit_norm (hv : v ≠ 0) : ‖unitDir v‖ = 1 := by
  rw [unitDir,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)

lemma radial (v : Plane) : ‖v‖ • unitDir v = v := by
  by_cases hv : v = 0
  · simp [hv]
  rw [unitDir,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]

lemma center_norm (hr : 0 < r) (hd : d ∈ centers x i B r) : ‖d‖ = 1 := by
  obtain ⟨v,⟨_,hv⟩,rfl⟩ := hd
  exact unit_norm (norm_pos_iff.mp ((half_pos hr).trans_le hv))

lemma run_tip (H : NearTable x K) (h : TimedRun x K p v w L) (hl : L ≤ B)
    {u : List (Fin n)} (hu : u.length ≤ w.length + 2) (i j : Fin n) :
    Path.iso x u (point j x) - point i x ∈ tips x i B := by
  refine ⟨(j,u),⟨trivial,?_⟩,rfl⟩
  change (u.length:ℝ) ≤ 2+(8/3)*(B+1)
  have hh : (u.length:ℝ) ≤ (w.length:ℝ)+2 := by exact_mod_cast hu
  linarith [H.count h]

lemma adjacent_tips (H : NearTable x K) (h : TimedRun x K p v w L) (hl : L ≤ B)
    {u u' a b : List (Fin n)} (hu : u ++ u' = w)
    (hab : a.length + b.length ≤ 2) (i j : Fin n) :
    Path.iso x (a ++ u ++ b) (point j x) - point i x ∈ tips x i B ∧
    Path.iso x (a ++ u.reverse ++ b) (point j x) - point i x ∈ tips x i B := by
  constructor <;> apply run_tip H h hl _ i j <;>
    simp only [← hu,List.length_append,List.length_reverse] <;> omega

end Polygon.Transfer.Shear.Billiard.Angular
