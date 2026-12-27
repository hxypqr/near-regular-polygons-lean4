import Polygon.CornerRatePerimeterSqueeze

/-! Steiner's formula and the construction of planar mixed-area
geometry from first principles, including lower-dimensional summands. -/

noncomputable section
namespace Polygon.CornerRate
open Set MeasureTheory Filter Real Metric Topology Tangential Erosion
open scoped Pointwise NNReal ENNReal

lemma disk_mixed_nonnegative (K : Body) : 0 ≤ crossArea K.pts unitDisk := by
  apply ge_of_tendsto (pairing_limit (figure_body K) disk_figure)
  refine Eventually.of_forall fun k => Finset.sum_nonneg fun i _ => ?_
  rw [unitDisk,unit_support,mul_one]
  exact width_nonneg K.compact K.nonempty (turn_mem (mesh_three k)) (turn_mem (mesh_three k)) _

lemma steiner_centered {K : Body} (h : (0 : Plane) ∈ interior K.pts) :
    crossArea K.pts unitDisk = perimeter K := by
  rw [perimeter,Measure.real,← perimeter_limit_eq h,ENNReal.toReal_ofReal (disk_mixed_nonnegative K)]

/-- The unit disk coefficient is precisely one-dimensional Hausdorff
measure of the boundary, for every convex body. -/
theorem disk_perimeter : DiskPerimeter := by
  intro K
  obtain ⟨x,hx⟩ := K.inside
  let f := IsometryEquiv.addRight (-x)
  let X := (fun y => y + -x) '' K.pts
  have he : (0:Plane) ∈ interior X := by
    have h : f '' interior K.pts = interior X := f.toHomeomorph.image_interior _
    rw [← h]
    exact ⟨x,hx,add_neg_cancel _⟩
  have hX : Figure X := (figure_body K).shift _
  let B : Body := ⟨X,hX.compact,hX.convex,⟨_,he⟩⟩
  have hp : perimeter B = perimeter K := by
    have h : f '' frontier K.pts = frontier B.pts := f.toHomeomorph.image_frontier _
    rw [perimeter,Measure.real,← h,f.hausdorffMeasure_image,perimeter,Measure.real]
  have hc : crossArea B.pts unitDisk = crossArea K.pts unitDisk := by
    change crossArea ((fun y => y + -x) '' K.pts) unitDisk = _
    rw [crossArea_comm,cross_shift,crossArea_comm]
  exact hc.symm.trans ((steiner_centered (K:=B) he).trans hp)

theorem steiner (K : Body) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (K.pts + s • unitDisk) =
      area K + s*perimeter K + s^2*volume.real unitDisk := by
  rw [constructed_polynomial (figure_body K) disk_figure hs,disk_perimeter K]
  rfl

/-- An explicit construction requiring no external planar geometry laws. -/
def planar_measure : MeasureLaw := constructed_law disk_perimeter

theorem planar_inequality {X Y : Set Plane} (hx : Figure X) (hy : Figure Y) :
    4 * volume.real X * volume.real Y ≤ crossArea X Y ^ 2 :=
  planar_measure.inequality hx hy

theorem planar_equality : MixedEquality := planar_measure.equality

variable {Ω : Type} [MeasurableSpace Ω] {K : Body} {n : ℕ}

def steiner_geometry (hn : 3 ≤ n) (hK : Regular n K) (L : Law Ω)
    (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L) (h : ClassicalPolygon) :
    Geometry n K Ω :=
  constructed_geometry hn hK L disk_perimeter hc ht h

end Polygon.CornerRate
