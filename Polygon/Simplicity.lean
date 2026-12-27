import Polygon.SimpleOscillation
import Polygon.SimpleSequence
import Polygon.SimpleEnergy
import Polygon.SimpleShift

/-! Simplicity of the lowest variational level on every planar convex body. -/
namespace Polygon

theorem first_gap (K : Body) : eigen K 0 < eigen K 1 :=
  lt_of_le_of_ne (eigen_ordered K zero_le_one) fun he =>
    Strict.no_sign_change (Strict.local_log_bound K) (Strict.crossing_estimate K)
      (Strict.changing_sequence he)

end Polygon
