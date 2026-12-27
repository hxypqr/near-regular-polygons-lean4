import Polygon.OrbitUniqueShift
import Polygon.OrbitDensityMark

/-! # Cyclic identification and absence of self-rotation -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Shear Shear.Billiard Ray
open scoped Classical Fin.CommRing
set_option maxHeartbeats 650000
variable {n m : ℕ} [NeZero n] [NeZero m] {R : Body} {L σ τ : ℝ}
    {D E : Circuit n m} {f g : ℝ → Plane} {A B : Leg n}

namespace Hit
variable {r k : ℕ} [NeZero r]

def Rigid (B : CircuitFamily n r k) (same : Fin k → Fin k → Prop) :=
  (∀ i j, same i j ↔ ∃ b : Fin r, ∀ t, (B.circuits j).legs t = (B.circuits i).legs (t+b)) ∧
  ∀ i (b : Fin r), (∀ t, (B.circuits i).legs t = (B.circuits i).legs (t+b)) → b = 0

end Hit
end Polygon.Transfer.NormalForm.Sectors
