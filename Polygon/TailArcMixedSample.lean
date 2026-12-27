import Polygon.TailArcMixed
import Polygon.TailArcNormals

/-! Conversion of the cyclic mixed-area formula to the actual erosion
sample of a marked hull. -/

noncomputable section
namespace Polygon.Tail.Fan.NormalData
open Set OrbitMark CornerRate Erosion

variable {n : ℕ} [NeZero n] {K : Body} {p : space n} {Ω : Type}

theorem sample_mixed (h : NormalData K p) (B : Ω → Set Plane) (ω : Ω)
    (hc : IsCompact (B ω)) (hne : (B ω).Nonempty) {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ i, b * edgeWidth (CornerRate.support (B ω)) (theta p i)
      (delta p (i-1)) (delta p i) < dist (displaced p i) (displaced p (i+1))) :
    sample K b B ω = area K -
      b * (∑ i, dist (displaced p i) (displaced p (i+1)) * CornerRate.support (B ω) (theta p i)) +
      b^2 * fanSum (theta p) (delta p) (B ω) := by
  let d := fun i => CornerRate.support K.pts (theta p i)
  have hp (i : Fin n) : 0 < h.order.edgeLength d i :=
    (h.side_pos i).trans_eq (h.edgeLength i).symm
  have hw (i : Fin n) :
      b * (h.order.left (B ω) i + Cyclic.right (theta p) (delta p) (B ω) i) <
        h.order.edgeLength d i := by
    rw [show h.order.edgeLength d i = _ from h.edgeLength i, Cyclic.left, Cyclic.right,
      h.prev, add_comm (edgeOffset _ _ _ _)]
    exact hs i
  have he := h.order.mixed h.hull hp hc hne hb hw
  simpa only [d, h.edgeLength, sample] using he

end Polygon.Tail.Fan.NormalData
