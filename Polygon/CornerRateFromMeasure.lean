import Polygon.CornerRateIntrinsic
import Polygon.CornerRateMinkowski

/-! From the classical planar area measure to all arbitrary-body
erosion estimates and angular limits. The planar mixed-area inequality,
its equality case, and normal fans are proved internally. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {Ω : Type} [MeasurableSpace Ω] {K : Body} {n : ℕ}

def measure_geometry (hn : 3 ≤ n) (hK : Regular n K)
    (L : Law Ω) (P : MeasureLaw) (hc : ∀ ω, IsCompact (L.path ω))
    (ht : ProjectionTail L) (h : ClassicalPolygon) : Geometry n K Ω :=
  intrinsic_geometry hn hK L P.planar P.equality hc ht h

/-- The older planar package also supplies its own equality case. -/
theorem PlanarLaw.equality (P : PlanarLaw) : MixedEquality :=
  MeasureLaw.equality ⟨P.measure,P.total⟩

end Polygon.CornerRate
