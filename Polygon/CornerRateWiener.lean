import Polygon.CornerRateStopped
import Polygon.CornerRateOrigin
import Polygon.CornerRateBrownian

/-! End-to-end passage from the centered Wiener covariance kernel to
the bridge support tail, without assuming a reflection principle. -/

noncomputable section
namespace Polygon.CornerRate
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Erosion Tangential
attribute [local instance] pathSpace pathBorel
variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {B : Motion L}

theorem Motion.Wiener.reflection (D : B.Wiener) : B.Reflection :=
  D.grid.reflection D.gaussianPath D.start

theorem Motion.Brownian.tail (D : B.Brownian) : ProjectionTail L :=
  D.wiener.reflection.tail

def wiener_geometry {K : Body} {n : ℕ} (hn : 3 ≤ n) (hK : Regular n K)
    (B : Motion L) (D : B.Brownian) (h : ClassicalPolygon) :
    Geometry n K Ω := reflection_geometry hn hK B D.wiener.reflection h

end Polygon.CornerRate
