import Polygon.OrbitHitReading
import Polygon.OrbitRecoverActual

/-! # Physical support and absence of long returns in the actual experiments

The synchronized subdivision is chosen fine enough to separate the finitely
many full paths, uniformly in their origins. No incidence input is needed.
-/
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
open Hit
variable {U : Scan hn hR B} [Fact (0 < B.L)] {σ : ℝ} {f : Fin k → ℝ → Plane}
  (H : ∀ E, Isolated E → Synced E (U.grid.clock E))
  (O : Mobile.Origins B U.grid.Y U.radius)
  {same : Fin k → Fin k → Prop}
  {E : Finset (Fin (U.Q.n+1))} {w : U.grid.Y.SlotWord (U.grid.clock E)}
  (hw : included U.grid E w) {u : Fin ((U.grid.clock E).degree+1) → Beam.Image}


theorem hits (hm : U.Models)
    (p : ∀ i, FamilyCurve.Follows σ R (B.circuits i) B.L (f i))
    (ht : ∀ i, LocalPath n R B.L (U.Q.t+U.Q.t) (f i))
    (ho : ∀ i, O.X i = FamilyCurve.sample U.Q (f i))
    (hs : Stage.Separates U.Q (fun i => curve B.L (f i))) (hr : Rigid B same) :
    U.Hits H O same := by
  rintro E hE w hw hp u I ⟨b,hb⟩
  obtain ⟨i,h₁,h₂,x,hx⟩ := realizes hm p (H E hE) hw hp I
  let A := U.full.spot E w hw
  have hd : 0 < A.d := (U.grid.Y.positive.trans A.short.1).trans A.margin
  obtain ⟨hl,hg⟩ := U.narrow hw hp I
  refine ⟨i,h₁,h₂,?_⟩
  exact incidence (H E hE) p hs hr hd hl (Mobile.clockWeight U.grid.F H O E w)
    (Mobile.clock_cont U.grid.F H O E w) (reads_at H O hw hp I hE p ht ho)
    (fun j y he => active_at H O hw I hE p ho hb j y (he b (hg b hb))) i x hx

theorem physical_hits {A : PhysicalSamples B U.Q U.radius U.grid.clock}
    (hm : U.Models) (ha : Stage.Tracked A)
    (hs : Stage.Separates U.Q (fun i => AddCircle.liftIoc B.L 0 (A.route i)))
    (hr : Hit.Rigid B same) :
    U.Hits A.ordered (A.origins U.grid.Y) same :=
  hits _ _ hm A.physical ha (fun _ => rfl) hs hr

open Hexagon Hexagon.Physical
theorem hex_hits {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {U : Scan hn hR (Hexagon.Physical.family (trials_pos j))}
    {A : HexSamples U.Q U.radius U.grid.clock} [Fact (0 < baseLength (trials j))]
    (hm : U.Models) (ha : Stage.HexTracked A)
    (hs : Stage.Separates U.Q (fun i => AddCircle.liftIoc (baseLength (trials j)) 0 (A.route i)))
    (hr : Hit.Rigid (Hexagon.Physical.family (trials_pos j)) Eq) :
    U.Hits A.ordered (A.origins U.grid.Y U.step) Eq := by
  letI : Fact (0 < (Hexagon.Physical.family (trials_pos j)).L) :=
    ⟨(Hexagon.Physical.family (trials_pos j)).pos⟩
  exact hits _ _ hm (σ:=1) (f:=A.route) (fun i => (A.physical i).family) ha (fun _ => rfl) hs hr

end Unfold.Scan
end Polygon.Transfer.NormalForm.Sectors
