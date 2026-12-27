import Polygon.CornerRateKernelRegular
import Polygon.CornerRateKernelAlmost

/-! # The weak equation for the specified Brownian kernel suffices

Neither joint continuity nor a spectral expansion is required.
Both continuity assertions needed in the diagonal argument follow from
the two endpoint measures and the convexity of the body. -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open MeasureTheory Filter Real Tail.Physical Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

theorem Rows.expansion {K : Body} (D : Rows K) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂(volume : Measure Plane), HasSum (fun j => term K t j x) (killed K t x x) :=
  D.trace_at ht (regular_diagonal K ht) (regular_product K (half_pos ht))

def HeatEquation : Prop := ∀ K : Body, Nonempty (Rows K)

theorem HeatEquation.localExpansion (D : HeatEquation) : LocalExpansion := by
  intro K s hs
  obtain ⟨P⟩ := D K
  filter_upwards [P.expansion (show 0 < s^2/2 by positivity)] with x he
  exact (identify K hs x).trans (congrArg (fun z => (4*π*(s^2/2))*z) he.tsum_eq.symm)

theorem HeatEquation.diagonal (D : HeatEquation) : HeatDiagonal :=
  D.localExpansion.diagonal

end Polygon.CornerRate.Kernel
