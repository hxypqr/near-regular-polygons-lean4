import Polygon.CornerRatePlanarBM
import Polygon.CornerRateUniqueScalar

/-! From a single ordinary real Brownian motion on any probability space
to a planar bridge on a fixed product of two continuous path spaces.
The resulting measure does not depend on the input realization. -/

noncomputable section
namespace Polygon.CornerRate.Construction
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace

attribute [local instance] realSpace realBorel Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel
open Erosion Cameron

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

def planeLaw (μ : Measure Ω) (B : ℝ≥0 → Ω → ℝ) : Measure Pair :=
  (scalarLaw μ B).prod (scalarLaw μ B)

theorem from_brownian (h : IsBrownianReal B μ) : Raw (planeLaw μ B) planar :=
  (scalar h).raw

theorem unique_law {Ω' : Type} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    {B' : ℝ≥0 → Ω' → ℝ} (h : IsBrownianReal B μ) (h' : IsBrownianReal B' μ') :
    planeLaw μ B = planeLaw μ' B' := by
  unfold planeLaw
  rw [(scalar h).unique (scalar h')]

def law (h : IsBrownianReal B μ) (hd : Diagonal (planeLaw μ B) planar) : Law Pair :=
  (from_brownian h).law hd

def motion (h : IsBrownianReal B μ) (hd : Diagonal (planeLaw μ B) planar) :
    Motion (law h hd) :=
  (from_brownian h).pathMotion hd

theorem brownian (h : IsBrownianReal B μ) (hd : Diagonal (planeLaw μ B) planar) :
    (motion h hd).Brownian :=
  Raw.brownian (L := law h hd) (from_brownian h) (fun _ => rfl)

def geometry {K : Body} {n : ℕ} (hn : 3 ≤ n) (hK : Regular n K)
    (h : IsBrownianReal B μ) (hd : Diagonal (planeLaw μ B) planar)
    (hp : ClassicalPolygon) : Geometry n K Pair :=
  (from_brownian h).direct hd hn hK hp

end Polygon.CornerRate.Construction
