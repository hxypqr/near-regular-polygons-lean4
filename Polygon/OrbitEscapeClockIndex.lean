import Polygon.OrbitEscapeClockPath
import Polygon.OrbitEscapeClockTotal
import Polygon.OrbitUnfoldVector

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
open Stage CutOrder
variable {r k : ℕ} [NeZero r] {B : CircuitFamily n r k} {Q : Subdivision hn hR B.L}
    {ℓ η : ℝ} {δ : Accuracy Q} {G : Tuned B Q ℓ η}
    {S₁ : Window.Schedule (Q.n+1)} {w₁ : G.Y.SlotWord S₁}
    {p : Spot G.Y G.Z ℓ η δ S₁ w₁} {u v : Fin (S₁.degree+1) → Beam.Image}
    {m₁ : Fin (S₁.degree+1) → Option (Fin n)}
    (ha : ClassifiedArms G δ) (hp : p.Fixed r)
    (I : Mesh.Seed Q S₁ (G.Y.A.edge ∘ w₁) p.center u)
    (I' : Mesh.Seed Q S₁ (G.Y.A.edge ∘ w₁) p.center v)

set_option maxHeartbeats 950000 in
theorem index_eq (hm : Sheet p m₁) :
    B.length (index ha hp I') = B.length (index ha hp I) ∧
    B.W (index ha hp I') = B.W (index ha hp I) ∧
    B.first (index ha hp I') = B.first (index ha hp I) := by
  let W := walls hp hm.1
  obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp (transitive W I I' hm)
  let A := Classical.choice (W.change U.property)
  let K : Mesh.Seed Q S₁ (G.Y.A.edge ∘ w₁) p.center (A.label u) := I'
  have ho : I.G.cuts.card = r := hp.2.2.1
  have hi := (ha _ _ p hp _ I).choose_spec.choose_spec
  have hj := (ha _ _ p hp _ K).choose_spec.choose_spec
  have hl : B.length (index ha hp I') = B.length (index ha hp I) :=
    hj.1.trans ((A.length_eq I K ho).trans hi.1.symm)
  exact ⟨hl,hj.2.trans ((A.flux_eq I K ho).trans hi.2.symm),by rw [CircuitFamily.first,
    CircuitFamily.first,hl]⟩

end Clock

end Polygon.Transfer.NormalForm.Sectors.Unfold
