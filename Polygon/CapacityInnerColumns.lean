import Polygon.CapacityRestriction

/-! Restricting a lift to the inner body preserves its column formula.
Only the physical derivative identities on the inner body are used. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Set Filter Side

theorem Restriction.columns {K : Body} (M : Restriction K) {c v : Plane} (hv : ‖v‖ = 1)
    {w : Strict.Vector} {z : ℝ → ℝ} {r d L : ℝ} (hL : 0 ≤ L)
    (p q l : ℝ × ℝ → ℝ)
    (h : ∀ᵐ y ∂volume.prod volume, frame c v y ∈ K.pts →
      (y ∉ box r d → w (frame c v y) = 0) ∧
      (y ∈ box r d → |p y| ≤ L ∧ |q y| ≤ L ∧ |l y| ≤ L ∧
        w (frame c v y) =
          (p y * z y.1 + q y * deriv z y.1) • turn v - (l y * z y.1) • v)) :
    Columns (M.op w) c v z r d L := by
  let S := frame c v ⁻¹' K.pts
  refine ⟨S.indicator p,S.indicator q,S.indicator l,?_⟩
  filter_upwards [h,(frame_volume c hv).1.quasiMeasurePreserving.ae (M.acts w)]
    with y hy he
  rw [he]
  by_cases hK : frame c v y ∈ K.pts
  · have hS : y ∈ S := hK
    rw [indicator_of_mem hK,indicator_of_mem hS,indicator_of_mem hS,indicator_of_mem hS]
    exact hy hK
  have hS : y ∉ S := hK
  rw [indicator_of_notMem hK,indicator_of_notMem hS,indicator_of_notMem hS,
    indicator_of_notMem hS]
  simp [hL]

end Polygon.Capacity.Dirichlet
