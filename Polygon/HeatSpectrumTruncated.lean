import Polygon.HeatSpectrumJoint
import Polygon.OrbitHexWindowExactTruncated
import Polygon.OrbitSpatialExactCatalog

/-! # Convex-body stability conditional on finite-symbol integral estimates -/
noncomputable section
namespace Polygon
open Transfer.Shear.Core Transfer.NormalForm.Sectors
variable {n : ℕ} [NeZero n] {R : Body} {b : ℝ}

theorem truncated_observations (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (hw : ∀ e : n = 6, HexTruncated (by decide) (e ▸ hR : Regular 6 R))
    (hg : ∀ (h₅ : 5 ≤ n) (h₆ : n ≠ 6),
      Arms.TruncatedData h₅ h₆ (Arms.physicalWords_spec h₅) hn hR) :
    JointObservations n R (4*n) b :=
  wave_observations hn hR hb ⟨fun e => (hw e).expansion,
    fun h k => (((hg h k).catalogs).bands k).words⟩

theorem hexagon_observations (hR : Regular 6 R) (hb : 0 < b)
    (hw : HexTruncated (by decide) hR) : JointObservations 6 R 24 b :=
  truncated_observations (by decide) hR hb (fun e => by cases e; exact hw)
    (fun _ h => (h rfl).elim)

end Polygon

