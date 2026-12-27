import Polygon.OrbitCylinderShotCatalog
import Polygon.OrbitShearSectorCut

/-! # Unconditional existence and uniqueness of the physical arm -/
noncomputable section
namespace Polygon.Transfer.Shear.Label
open Axis Billiard OrbitMark
variable {n : ℕ} [NeZero n] {R : Body} {A : Piece n → Prop} {a : ℕ}
    (L : Label n A) (hn : 5 ≤ n) (hR : Regular n R)

include hn hR

theorem unique_launch (ha : 0 < a) : ∃! M, L.Starts R a M :=
  L.actual (cutTable hn hR) hn hR ha

theorem physical_launch (ha : 0 < a) :
    ∃ M, Trajectory R M 0 ∧ M.start = (L.leg a).start ∧ M.word ≠ [] ∧
      outgoing M = outgoing (L.leg a) ∧ (canonical hn).available (Piece.single M) := by
  obtain ⟨M,hm,_⟩ := L.unique_launch hn hR ha
  exact ⟨M,hm.1,hm.2.1,L.reflects hn ha hm.2.2.2,hm.out hn hR ha,
    Axis.physical_leg hn hR hm.1⟩

end Polygon.Transfer.Shear.Label
