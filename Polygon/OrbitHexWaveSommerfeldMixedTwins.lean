import Polygon.OrbitHexWaveSommerfeldMixedRadial
import Polygon.OrbitSpatialRadialTests
import Polygon.OrbitWordParamConeRadialStretch

/-! At a pair of true corner arrivals the two angular measures are sampled
about a single moving vertex. A radial estimate therefore applies to the
entire mixed image without replacing either retarded kernel. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open Cone.Slab.Slice Metric
open scoped ContDiff

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r d : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {i : Fin (S.degree+1)} {Z : Slab}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}

variable {ε δ : ℝ}

namespace Beam

def Twins (hn : 3 ≤ N) (hR : Regular N R) (A B : Beam N) (W V : Slab)
    (d ε : ℝ) (hδ : 0 < δ) (f : Plane → ℂ) : Prop :=
  ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ z ∈ closedBall (0:space N) d,
    Tail.Fan.NormalData (body hn hR z) z →
    ∀ x ∈ closedBall A.start d, x ∈ interior (body hn hR z).pts →
    ∀ y ∈ closedBall A.stop ε, y ∈ interior (body hn hR z).pts →
    ∀ w ∈ closedBall B.stop d, w ∈ interior (body hn hR z).pts →
    ∀ p ∈ closedBall (1:ℝ) d, ∀ q ∈ closedBall (1:ℝ) d,
      ‖∫ t in (0:ℝ)..1, Radial.along hδ f (point (A.edge+1) z) y t *
        A.actual W z x (A.stretch z (exp (Radial.tick δ t)) y) h p A.time *
        B.actual V z (B.stretch z (exp (Radial.tick δ t)) y) w h q B.time‖ ≤ M*h^k

theorem Twins.tick {A B : Beam N} {W V : Slab} {f : Plane → ℂ} {hδ : 0 < δ}
    (H : Twins hn hR A B W V d ε hδ f) (he : A.edge = B.edge) :
    TickDecay hn hR A.edge A.start A.stop B.stop d ε hδ f
      (fun z h u v p => A.actual W z u v h p A.time)
      (fun z h u v p => B.actual V z u v h p B.time) := by
  intro k
  obtain ⟨M,hM,hv⟩ := H k
  refine ⟨M,hM,?_⟩
  intro h hh z hz G x hx hx' y hy hy' w hw hw' p hp q hq
  have H' := hv h hh z hz G x hx hx' y hy hy' w hw hw' p hp q hq
  simpa only [Radial.along,Radial.point,stretch,← he,mul_assoc] using H'

end Beam

namespace Mesh
open CornerPlan

theorem mixed_twins_rate (H : Surrounds D C) (hc : Y.Centered S w X d)
    (hw : w ∈ Y.surviving r Z S) (hd : 0 < d) (hb : InBand C D d)
    (ht : P.t + P.t < 1/2)
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) X)
    (hi : i ∈ (plan _ _ _ hl).cuts) (hj : i+1 ∈ (plan _ _ _ hl).cuts)
    {σ : ℝ} (hp : RadialPatch hn hR (Y.A.edge (w i)) (X i) ε σ)
    (hs : d ≤ σ) (hδ : 0 < δ) (hδ' : δ ≤ σ)
    (he : Beam.Twins hn hR (beams (Y.A.edge ∘ w) (elapsed P S) X i)
      (beams (Y.A.edge ∘ w) (elapsed P S) X (i+1))
      (Y.slotApertures Z S i) (Y.slotApertures Z S (i+1)) d ε hδ (Y.A.m (w i)).f)
    (x : space N) (q : ℝ) :
    Rate q (Y.mixedValue Z C D x S w X (directSet (Y.A.edge ∘ w) (elapsed P S) X) l) := by
  have heq := (plan _ _ _ hl).adjacent_elapsed ht hi hj
  have hu : i ∉ directSet (Y.A.edge ∘ w) (elapsed P S) X := Finset.mem_compl.mp hi
  have hv : i+1 ∉ directSet (Y.A.edge ∘ w) (elapsed P S) X := Finset.mem_compl.mp hj
  refine mixed_tick_rate H hc hw hd hb hp hs hδ hδ' ?_ x q
  rw [siteKernel_actual hu,siteKernel_actual hv]
  exact he.tick heq

end Mesh
end Polygon.Transfer.NormalForm.Sectors

