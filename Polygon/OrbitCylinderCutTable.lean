import Polygon.OrbitCylinderProjectedRay

/-! # Iterating a re-cut in a fixed angular sector on the metric double -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Axis OrbitMark.Closing
variable {n : ℕ} [NeZero n] {K : Body}

def atWall (n : ℕ) (j : ℤ) (s : Bool) (v : ℝ) := j * (π/n) + oriented s v

/-- A one-cylinder-period negative twist. The two real coordinates are
those of the developed displacement, measured in the framing of the cut.
No assumption on length isolation, the atlas, or selected words is used. -/
def CutTable (n : ℕ) [NeZero n] (K : Body) :=
  ∀ (j : ℤ) (s : Bool) (k : ℤ) (v r : ℝ),
    v ∈ Set.Icc (k*π) (k*π+π) → Projected n K (atWall n j s v) r →
    ∃ w l, w ∈ Set.Icc (k*π) (k*π+π) ∧ dx w l = dx v r ∧
      dy w l = dy v r - Twist.c n * dx v r ∧ Projected n K (atWall n j s w) l

lemma Projected.pos {u r : ℝ} (h : Projected n K u r) : 0 < r := by
  rcases h with ⟨rfl,_⟩|⟨M,_,rfl,_⟩
  · norm_num
  · exact norm_pos_iff.mpr (sub_ne_zero.mpr M.nonzero)

namespace CutTable
variable (H : CutTable n K) {j k : ℤ} {s : Bool} {v r : ℝ}
include H

lemma iterate (hv : v ∈ Set.Icc (k*π) (k*π+π))
    (h : Projected n K (atWall n j s v) r) (a : ℕ) :
    ∃ w l, w ∈ Set.Icc (k*π) (k*π+π) ∧ dx w l = dx v r ∧
      dy w l = dy v r - a * Twist.c n * dx v r ∧ Projected n K (atWall n j s w) l := by
  induction a with
  | zero => exact ⟨v,r,hv,rfl,by simp,h⟩
  | succ a ih =>
    obtain ⟨u,p,hu,hx,hy,hp⟩ := ih
    obtain ⟨w,l,hw,hx',hy',hl⟩ := H j s k u p hu hp
    exact ⟨w,l,hw,hx'.trans hx,by rw [hy',hy,hx,Nat.cast_succ];ring,hl⟩

theorem down (h : Projected n K (atWall n j s v) r) (a : ℕ) :
    ∃ w l, Across 0 (-(a*Twist.c n)) v r w l ∧ Projected n K (atWall n j s w) l := by
  let k : ℤ := ⌊v/π⌋
  have hv : v ∈ Set.Icc (k*π) (k*π+π) := by
    refine ⟨(le_div_iff₀ pi_pos).mp (Int.floor_le _),?_⟩
    have hh := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one (v/π))
    rw [add_mul,one_mul] at hh
    exact hh.le
  obtain ⟨w,l,hw,hx,hy,hl⟩ := H.iterate hv h a
  exact ⟨w,l,⟨hl.pos,⟨_,hv,hw⟩,by simpa using hx,by simpa [sub_eq_add_neg] using hy⟩,hl⟩

end CutTable
end Polygon.Transfer.Shear

