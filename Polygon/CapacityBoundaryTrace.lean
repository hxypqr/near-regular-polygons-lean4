import Polygon.CapacityFrameDerivative

/-! On a side rectangle reaching an interior chord, the only boundary
below that chord is the graph of the lower section function. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set Filter Metric

theorem lower_frontier {K : Body} {c v : Plane} {x y d : ℝ}
    (hn : ∀ p ∈ frame c v ⁻¹' K.pts, 0 ≤ p.2)
    (hy : frame c v (x,y) ∈ frontier K.pts)
    (hd : frame c v (x,d) ∈ interior K.pts) (hyd : y < d) :
    height (frame c v ⁻¹' K.pts) x = y := by
  have hy' : (x,y) ∈ frame c v ⁻¹' K.pts := K.compact.isClosed.closure_subset hy.1
  obtain ⟨hm,_,hle⟩ := min_height (K.compact.isClosed.preimage (frame_cont c v)) hn hy'
  apply hle.antisymm
  by_contra! h
  let z := height (frame c v ⁻¹' K.pts) x
  have hz : z < y := h
  have hd' := sub_pos.mpr (hz.trans hyd)
  let a := (d-y)/(d-z)
  let b := (y-z)/(d-z)
  have ha : 0 < a := div_pos (sub_pos.mpr hyd) hd'
  have hb : 0 < b := div_pos (sub_pos.mpr hz) hd'
  have hab : a+b = 1 := by
    unfold a b
    rw [← add_div,sub_add_sub_cancel,div_self hd'.ne']
  have he : a • (x,z) + b • (x,d) = (x,y) := by
    ext
    · change a • x + b • x = x
      rw [← add_smul,hab,one_smul]
    change a*z + b*d = y
    unfold a b
    field_simp
    ring
  apply hy.2
  apply K.convex.openSegment_self_interior_subset_interior (x := frame c v (x,z)) hm hd
  exact ⟨a,b,ha,hb,hab,by rw [← frame_combo _ _ _ _ hab,he]⟩

theorem reflected_value {K : Body} {c v : Plane} {x y d r : ℝ} {U : ℝ → ℝ → ℝ}
    {G : Plane → ℝ} (hv : ‖v‖ = 1)
    (hn : ∀ p ∈ frame c v ⁻¹' K.pts, 0 ≤ p.2)
    (hy : frame c v (x,y) ∈ frontier K.pts)
    (hd : frame c v (x,d) ∈ interior K.pts) (hyd : y < d)
    (hx : x ∈ ball edge r) (he : G (frame c v (x,y)) = U x y) :
    let p := frame c v (x,y)
    let t := axialCoord c v p
    t ∈ ball edge r ∧ G p = U t (height (frame c v ⁻¹' K.pts) t) := by
  dsimp only
  rw [axialCoord_frame hv,lower_frontier hn hy hd hyd]
  exact ⟨hx,he⟩

end Polygon.Capacity.Side
