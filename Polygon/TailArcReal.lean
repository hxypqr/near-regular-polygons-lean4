import Polygon.TailArcSides
import Polygon.CornerRateKernelTheorem

/-! # Short straight heat arcs at the universal cutoff -/
noncomputable section
namespace Polygon.Tail
open Filter Topology OrbitMark OrbitFactor CornerRate Erosion
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {n : ℕ} [NeZero n] {R : Body}

theorem marked_arcs (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ᶠ x in 𝓝 (0:space n), Nonempty (Straight (Construction.standardLaw Kernel.heat_diagonal)
      hn hR x (11/20) (arcBound hn hR)) := by
  let B := Construction.standardMotion Kernel.heat_diagonal
  exact (arc_sides hn hR B (Construction.standardProjection Kernel.heat_diagonal)
    (regular_margin hn)).mp (arc_straight hn hR B (by norm_num : (0:ℝ)<11/20))

end Polygon.Tail
