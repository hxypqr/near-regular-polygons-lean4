import Polygon.CornerRateBrownianUnitLaw
import Polygon.CornerRateCanonical

/-! A fixed choice of the unique standard planar Wiener law.
The only external bridge identity needed for the heat trace is
diagonal survival, formulated for this particular probability law. -/

noncomputable section
namespace Polygon.CornerRate.Construction
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace

attribute [local instance] realSpace realBorel Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel
open Erosion Cameron

def standardReal : Measure RPath := scalar_exists.choose

theorem standardReal_spec : Scalar standardReal := scalar_exists.choose_spec

def standard : Measure Pair := standardReal.prod standardReal

theorem standard_raw : Raw standard planar := standardReal_spec.raw

theorem standard_unique {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal B μ) : standard = planeLaw μ B := by
  unfold standard planeLaw
  rw [standardReal_spec.unique (scalar h)]

def HeatDiagonal : Prop := Diagonal standard planar

def standardLaw (hd : HeatDiagonal) : Law Pair := standard_raw.law hd

def standardMotion (hd : HeatDiagonal) : Motion (standardLaw hd) :=
  standard_raw.pathMotion hd

theorem standardBrownian (hd : HeatDiagonal) : (standardMotion hd).Brownian :=
  Raw.brownian (L := standardLaw hd) standard_raw (fun _ => rfl)

theorem standardProjection (hd : HeatDiagonal) : ProjectionTail (standardLaw hd) :=
  (standardBrownian hd).tail

def standardGeometry {K : Body} {n : ℕ} (hn : 3 ≤ n) (hK : Regular n K)
    (hd : HeatDiagonal) (hp : ClassicalPolygon) : Geometry n K Pair :=
  standard_raw.direct hd hn hK hp

end Polygon.CornerRate.Construction
