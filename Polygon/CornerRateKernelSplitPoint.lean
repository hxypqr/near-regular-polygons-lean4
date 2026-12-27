import Polygon.CornerRateKernelTime

/-! The position at a split time of the planar bridge. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open Real

def splitPoint (s t : ℝ) (x y v : Plane) : Plane :=
  x + (s/(s+t)) • (y-x) + √(2*s*t/(s+t)) • v

end Polygon.CornerRate.Kernel

