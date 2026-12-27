import Polygon.CapacityBoundaryTrace

/-! A checkable local criterion for the trace in ClassicalPatch. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set Metric

theorem chord_match {K : Body} {c v : Plane} {r d : ℝ} {U : ℝ → ℝ → ℝ}
    {G η : Plane → ℝ} (hv : ‖v‖ = 1)
    (hn : ∀ p ∈ frame c v ⁻¹' K.pts, 0 ≤ p.2)
    (hd : ∀ x ∈ ball edge r, frame c v (x,d) ∈ interior K.pts)
    (hs : ∀ p ∈ frontier K.pts, η p ≠ 0 → ∃ x ∈ ball edge r, ∃ y < d, frame c v (x,y) = p)
    (he : ∀ x ∈ ball edge r, ∀ y ∈ Ico 0 d, G (frame c v (x,y)) = U x y) :
    ∀ p ∈ frontier K.pts, η p ≠ 0 →
      let t := axialCoord c v p
      t ∈ ball edge r ∧ G p = U t (height (frame c v ⁻¹' K.pts) t) := by
  intro p hp hη
  obtain ⟨x,hx,y,hy,rfl⟩ := hs p hp hη
  have hK : frame c v (x,y) ∈ K.pts := K.compact.isClosed.closure_subset hp.1
  exact reflected_value hv hn hp (hd x hx) hy hx (he x hx y ⟨hn (x,y) hK,hy⟩)

end Polygon.Capacity.Side
