import Polygon.OrbitCylinderCutTable

/-! # Positive twists in tilted cylinder coordinates from the same re-cut -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Axis OrbitMark.Closing

namespace Across
variable {φ B v r w l : ℝ}

theorem mirror (h : Across 0 (-B) (-v) r w l) : Across 0 B v r (-w) l := by
  obtain ⟨d,⟨h₁,h₂⟩,h₃,h₄⟩ := h.sector
  refine ⟨h.pos,⟨-d-π,⟨by linarith,by linarith⟩,by constructor <;> linarith⟩,?_,?_⟩
  · simpa [dx] using congrArg Neg.neg h.hor
  · simpa [dx,dy] using h.ver

lemma frame (φ t r : ℝ) :
    dx (φ+t) r = cos φ * dx t r - sin φ * dy t r ∧
    dy (φ+t) r = sin φ * dx t r + cos φ * dy t r := by
  simp only [dx,dy,sin_add,cos_add]
  constructor <;> ring

lemma transverse (φ t r : ℝ) :
    cos φ * dx (φ+t) r + sin φ * dy (φ+t) r = dx t r := by
  rw [(frame φ t r).1,(frame φ t r).2]
  linear_combination dx t r * sin_sq_add_cos_sq φ

theorem rotate (h : Across 0 B v r w l) (φ : ℝ) :
    Across φ B (φ+v) r (φ+w) l := by
  obtain ⟨d,⟨h₁,h₂⟩,h₃,h₄⟩ := h.sector
  have hx : dx w l = dx v r := by simpa using h.hor
  have hy : dy w l = dy v r + B * dx v r := by simpa using h.ver
  refine ⟨h.pos,⟨φ+d,⟨by linarith,by linarith⟩,by constructor <;> linarith⟩,?_,?_⟩
  · rw [transverse,(frame φ w l).1,(frame φ v r).1,hx,hy];ring
  · rw [transverse,(frame φ w l).2,(frame φ v r).2,hx,hy];ring

end Across

namespace CutTable
variable {n : ℕ} [NeZero n] {K : Body} (H : CutTable n K) {j : ℤ} {s : Bool} {v r : ℝ}
include H

theorem up (h : Projected n K (atWall n j s v) r) (a : ℕ) :
    ∃ w l, Across 0 (a*Twist.c n) v r w l ∧ Projected n K (atWall n j s w) l := by
  have he (t : ℝ) : atWall n j (!s) (-t) = atWall n j s t := by
    cases s <;> simp [atWall,oriented]
  rw [← he] at h
  obtain ⟨w,l,hw,hl⟩ := H.down h a
  refine ⟨-w,l,hw.mirror,?_⟩
  rw [← he,neg_neg]
  exact hl

theorem inclined (h : Projected n K (atWall n j s v) r) (a : ℕ) (i : ℤ) :
    ∃ w l, Across (i*(π/n)) (a*Twist.c n) v r w l ∧
      Projected n K (atWall n j s w) l := by
  let k := if s then j+i else j-i
  let φ := i*(π/n)
  have he (t : ℝ) : atWall n k s t = atWall n j s (φ+t) := by
    cases s <;> simp [atWall,oriented,k,φ] <;> ring
  have hh : Projected n K (atWall n k s (v-φ)) r := by
    rw [he,add_sub_cancel]
    exact h
  obtain ⟨w,l,hw,hl⟩ := H.up hh a
  rw [he] at hl
  exact ⟨φ+w,l,by simpa only [add_sub_cancel] using hw.rotate φ,hl⟩

end CutTable
end Polygon.Transfer.Shear

