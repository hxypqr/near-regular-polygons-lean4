import Polygon.OrbitEscapeClockGroup

/-! # Reflection copies of aligned sheets on a common axis -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Shear.Billiard.Angular CornerPlan Mesh Metric
open scoped Classical ContDiff Fin.CommRing
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J U V : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}

namespace Clock
open Stage
variable {r k : ℕ} [NeZero r] {B : CircuitFamily n r k}
    (U : Scan hn hR B)
    {E : Finset (Fin (U.Q.n+1))} {w : U.grid.Y.SlotWord (U.grid.clock E)}
    (hw : included U.grid E w)
    (hp : (U.full.spot E w hw).Fixed r)
    {l : Fin ((U.grid.clock E).degree+1) → Beam.Image}
    (I : Mesh.Seed U.Q (U.grid.clock E) (U.grid.Y.A.edge ∘ w) (U.full.spot E w hw).center l)

set_option maxHeartbeats 850000 in
theorem local_mass (z : space n →ₗ[ℝ] ℝ) :
    massAt B (U.full.localWeights U.arms E w) z =
    if B.first (index U.arms hp I) = z then
      (∫ t, U.grid.F.gateProduct U.radius 0
        (sites (U.full.spot E w hw) (U.full.side E w hw) I t) w) * B.W (index U.arms hp I) else 0 := by
  rw [Complete.localWeights,dif_pos hw,dif_pos hp]
  have hf : ∀ i, ¬U.grid.Y.nearTip U.radius (w i) := by
    rcases hw with h|h
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1
    exact h.1
  exact group_sum U.arms hp I (U.full.check E w hw) hf z

include hp in
theorem local_zero
    (hnone : ¬∃ l, Mesh.Seed U.Q (U.grid.clock E) (U.grid.Y.A.edge ∘ w) (U.full.spot E w hw).center l)
    (z : space n →ₗ[ℝ] ℝ) :
    massAt B (U.full.localWeights U.arms E w) z = 0 := by
  rw [Complete.localWeights,dif_pos hw,dif_pos hp,Finset.sum_eq_zero]
  · exact map_zero (group B z)
  intro j _
  rw [vector,dif_neg (fun h => hnone ⟨j,h⟩)]

end Clock

end Polygon.Transfer.NormalForm.Sectors.Unfold
