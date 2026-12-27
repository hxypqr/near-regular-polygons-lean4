import Polygon.CornerRateKernelExpansion
import Polygon.CornerRateBrownianConcrete

/-! Only a local heat kernel identification is needed. The integrated
trace identity is obtained here by integrating the spectral density. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Tail.Physical
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
open Construction Erosion

def stay (K : Body) (s : ℝ) (x : Plane) :=
  standard.real {ω | x ∈ erode (interior K.pts) s (Cameron.trace planar ω)}

def LocalExpansion : Prop :=
  ∀ K s, 0 < s → ∀ᵐ x ∂(volume : Measure Plane), stay K s x =
    (4*π*(s^2/2)) * ∑' j, term K (s^2/2) j x

theorem LocalExpansion.diagonal (D : LocalExpansion) : HeatDiagonal := by
  intro K s hs
  change scaled K s = ∫ x, stay K s x ∂volume
  rw [integral_congr_ae (D K s hs),integral_const_mul,
    trace K (show 0 < s^2/2 by positivity)]
  rfl

end Polygon.CornerRate.Kernel
