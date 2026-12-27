import Polygon.OrbitUnfoldRecord
import Polygon.OrbitDensityNative

/-! # Identification of every stationary unfolded arm with a measured circuit -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh CornerPlan Longitudinal Shear Shear.Billiard Shear.Billiard.Angular
open scoped Classical ContDiff Fin.CommRing

namespace Unfold
open Stage CutOrder Shear.Axis CornerCutoff
variable {n r k : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {B : CircuitFamily n r k} {Q : Subdivision hn hR B.L} {ℓ η : ℝ}

/-- The circuit label is determined at the level of a spot and an unfolded
stationary sheet. The choice of a collection of kept words is immaterial. -/
def ClassifiedArms (G : Tuned B Q ℓ η) (δ : Accuracy Q) : Prop :=
  ∀ S (w : G.Y.SlotWord S) (A : Spot G.Y G.Z ℓ η δ S w), A.Fixed r →
    ∀ l (I : Mesh.Seed Q S (G.Y.A.edge ∘ w) A.center l),
      ∃ (ho : (I.atWord (w:=w) rfl).order = r) (i : Fin k),
        B.length i = ArmRecord.phaseLength (label ho) ((I.atWord (w:=w) rfl).join.arm ho) ∧
        B.W i = flux ho ((I.atWord (w:=w) rfl).join.arm ho)

set_option maxHeartbeats 950000 in
theorem classified_arms {h₅ : 5 ≤ n} {T : Shear.Selection n (canonical h₅).available (Fin r)}
    {O : Fin k → Shear.Order n r (Fin r)} (J : IsolatedWindow h₅ hR T O)
    (hr : 3 ≤ r) (hk : 0 < k) (hg : ∀ i, (O i).legal T.F)
    {P : Subdivision hn hR (Shear.Order.family O T h₅ hr hk hg).L}
    (G : Tuned (Shear.Order.family O T h₅ hr hk hg) P ℓ η) (δ : Accuracy P) :
    ClassifiedArms G δ := by
  intro S w A hA l I
  let c := I.atWord (w:=w) rfl
  have ho : c.order = r := hA.2.2.1
  exact ⟨ho,c.selected_arm J hr hk hg rfl ho A.cl⟩

open Hexagon Hexagon.Physical

set_option maxHeartbeats 950000 in
theorem classified_hex_arms {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))}
    (G : Tuned (Hexagon.Physical.family (trials_pos j)) P ℓ η) (δ : Accuracy P) :
    ClassifiedArms G δ := by
  intro S w A _ l I
  exact (I.atWord (w:=w) rfl).hex_arm (q:=j) A.cl

end Unfold
end Polygon.Transfer.NormalForm.Sectors
