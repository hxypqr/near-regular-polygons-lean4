import Polygon.BridgeGroundSmooth
import Polygon.BridgeGroundLipschitz

/-! # Extension of the canonical pointwise mode for every convex body -/

noncomputable section
namespace Polygon
namespace SideKernel
open CornerRate.Kernel Strict.Helm Set
open scoped ContDiff

def extended (K : Body) (j : ℕ) := prolong K (pointMode K j)

theorem extension (K : Body) (j : ℕ) : Extension K j (extended K j) := by
  have he : EqOn (extended K j) (pointMode K j) K.pts := prolong_equal _ _
  refine ⟨he.mono interior_subset,(pointMode_continuous K j).continuousOn.congr he,?_⟩
  intro x hx hn
  exact (prolong_smooth (modePair_H0 K j) (modePair_all K j) (pointMode_continuous K j)
    (modePair_ae K j) (eigen_nonneg K j) hx hn).of_le (by decide)

end SideKernel
end Polygon
