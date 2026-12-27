import Polygon.RegularInverse
import Polygon.HeatLocateLowerMean

/-! Uniform control of the second heat coefficient for convex competitors
converging to a full-dimensional limit. The limiting support and its
angular law are exactly those in the regular inverse theorem. -/
noncomputable section
namespace Polygon.HeatSample
open Set MeasureTheory Filter Real Metric Topology Tangential Erosion CornerRate
variable {P : ℕ → Body} {K : Body}

attribute [local instance] Construction.realSpace Construction.realBorel
    CornerRate.pathSpace CornerRate.pathBorel

theorem corner_bounded (h : Tendsto (fun i => hausdorffDist (P i).pts K.pts) atTop (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in atTop, ∀ s : ℝ, 0 < s → |corner (P i) s| ≤ M :=
  Lower.uniform_bound h (Construction.standardMotion CornerRate.Kernel.heat_diagonal).compact
    (Construction.standardProjection CornerRate.Kernel.heat_diagonal)

theorem corner_upper {n : ℕ} {R : Body} (hn : 3 ≤ n) (hR : Regular n R)
    (h : Tendsto (fun i => hausdorffDist (P i).pts K.pts) atTop (𝓝 0))
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[>] 0)) (b : ℝ)
    (hb : ((Construction.standardGeometry hn hR CornerRate.Kernel.heat_diagonal
      Sector.classical_polygon).normals K).B < b) :
    ∀ᶠ i in atTop, corner (P i) (s i) < b := by
  let D := Construction.standardGeometry hn hR CornerRate.Kernel.heat_diagonal Sector.classical_polygon
  let A := Classical.choice (planar_measure.planar.fans K)
  exact Lower.mean_upper h hs A.recorded.minimal A.F
    (Construction.standardMotion CornerRate.Kernel.heat_diagonal).compact
    (Construction.standardProjection CornerRate.Kernel.heat_diagonal) b
    ((D.expected K).trans_lt hb)

end Polygon.HeatSample

