import Polygon.OrbitRecoverCircle
import Polygon.OrbitCoincideModel

/-! # Realizing every stationary chart by one of the catalogued physical paths -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Coherent.Moving
open Mesh CornerPlan Stage Unfold CutOrder CornerCutoff
open scoped Classical ContDiff Fin.CommRing
set_option maxHeartbeats 760000
variable {n r k : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {E : Finset (Fin (P.n+1))}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {e : Fin (S.degree+1) → Fin n} {l : Fin (S.degree+1) → Beam.Image}
    {ℓ η : ℝ} {ρ : Accuracy P} {A : Stage.Spot Y Z ℓ η ρ S w}
    {B : CircuitFamily n r k} {Q : Subdivision hn hR B.L}


namespace Unfold.Scan
theorem realizes {U : Scan hn hR B} [Fact (0 < B.L)] (hm : U.Models) {σ : ℝ}
    {f : Fin k → ℝ → Plane} (p : ∀ i, FamilyCurve.Follows σ R (B.circuits i) B.L (f i))
    {E : Finset (Fin (U.Q.n+1))} (H : Synced E (U.grid.clock E))
    {w : U.grid.Y.SlotWord (U.grid.clock E)} (hw : included U.grid E w)
    (hp : (U.full.spot E w hw).Fixed r) {u} (I : U.Labels hw u) :
    ∃ i : Fin k, B.first i = B.first (index U.arms hp I) ∧ B.W i = B.W (index U.arms hp I) ∧
      ∃ x : AddCircle B.L, ∀ b : ℝ, |b| ≤ (U.full.spot E w hw).d → ∀ l,
        AddCircle.liftIoc B.L 0 (f i) (x+↑b+Hit.offset U.Q H l) =
          Clock.sites (U.full.spot E w hw) (U.full.side E w hw) I b l := by
  let A := U.full.spot E w hw
  have hc : I.G.cuts.card = r := hp.2.2.1
  obtain ⟨i,hi,hi',D,a,ha,he⟩ := hm hw hp I hc
  obtain ⟨τ,g,hg,x,hx⟩ := (p i).rotate_to hn hR (D:=D) a ha (Hit.origin hc H)
  have hv : I.G.Visible := visible_of_near (Y:=U.grid.Y) (S:=U.grid.clock E) (a:=w)
    A.high I.located A.cl
  refine ⟨i,hi,hi',x,?_⟩
  intro b hb j
  rw [add_assoc,←hx,←add_assoc]
  exact I.hits_at H (U.full.check E w hw) hv hc he hg b hb j

end Unfold.Scan
end Polygon.Transfer.NormalForm.Sectors
