import Polygon.OrbitCylinderWrapCross
import Polygon.OrbitCylinderWrapPass

/-! # Starting a run at a vertical port or at the previous transverse hit -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Wrap
open Real OrbitMark RegularTiles Billiard Transfer.Ray
variable {n j : ℕ} [NeZero n] {a : Bool} {K : Body} {F : Room}
    {s r t u v x y : ℝ}

def Entry (n j : ℕ) (a : Bool) (s r u : ℝ) :=
  (r = 0 ∧ |u| ≤ half n j a ∧ s*u < half n j a) ∨
  (r ∈ Set.Ioo (0:ℝ) 1 ∧ u = -s*halfWay n j a r)

omit [NeZero n] in
lemma Entry.range (h : Entry n j a s r u) : 0 ≤ r ∧ r < 1 := by
  rcases h with ⟨rfl,_⟩ | ⟨hr,_⟩
  · exact ⟨le_rfl,zero_lt_one⟩
  · exact ⟨hr.1.le,hr.2⟩

omit [NeZero n] in
lemma Entry.strict (h : Entry n j a s r u) (hn : 5 ≤ n) (hs : switch s)
    (hj : j+2 ≤ n) (hw : 0 < width n j) : s*u < halfWay n j a r := by
  rcases h with ⟨rfl,_,hu⟩ | ⟨hr,rfl⟩
  · simpa [halfWay] using hu
  · rw [hs.minus]
    linarith [inside hn hj hw a hr]

lemma Entry.mem (h : Entry n j a s r u) (hn : 5 ≤ n) (H : Arena (0 : space n) K)
    (hs : switch s) (hF : Has n j a F) :
    F.locate (r*width n j) u ∈ K.pts := by
  rcases h with ⟨rfl,hu,_⟩ | ⟨hr,rfl⟩
  · rw [zero_mul]
    exact hF.left_mem hn H hu
  · obtain ⟨_,_,_,_,hh⟩ := hF.adjacent hn H hs.opposite
    exact H.member (hh r hr.1 hr.2).2.1

lemma Entry.free (h : Entry n j a s r u) (hn : 5 ≤ n) (H : Arena (0 : space n) K)
    (hs : switch s) (hF : Has n j a F) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    clear (0 : space n) (F.locate (r*width n j) u) (F.wall n j a s t) := by
  rcases h with ⟨rfl,hu,hh⟩ | ⟨hr,rfl⟩
  · rw [zero_mul]
    obtain ⟨_,_,_,_,hw⟩ := hF.adjacent hn H hs
    exact (hw t ht.1 ht.2).2.2.1 u hu hh
  · exact opposite_clear hn H hF hs hr ht

omit [NeZero n] in
lemma travel (F : Room) (hx : 0 < x)
    (he : u + (t-r)*(y/x*width n j) = v) :
    line (F.locate (r*width n j) u) (F.speed x y) ((t-r)*(width n j/x)) =
      F.locate (t*width n j) v := by
  rw [Room.travel,← he]
  congr 1 <;> field_simp
  ring

end Polygon.Transfer.Shear.Axis.Strips.Wrap
