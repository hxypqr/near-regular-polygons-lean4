import Polygon.OrbitSpatialSeparatedTrace
import Polygon.OrbitWordParamConeSlotReflections
import Polygon.OrbitHexWaveSommerfeldImageRate

/-! # Integrate every reflected image over all remaining sites and frequencies -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}
open Metric

open Cone.Slab.Slice
open scoped ContDiff

namespace Mesh
variable {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {Z : Slab} {x : space N} {s d : ℝ} {i : Fin (S.degree+1)}
    {X : Fin S.degree → Plane} {Q : Fin (S.degree+1) → ℝ}
    {V : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}


lemma Centered.covers (hc : Y.Centered S w V d) :
    Y.coversBeams S w (beams (Y.A.edge ∘ w) (elapsed P S) V) d := by
  intro U hU i
  have hh := mem_closedBall.mp (hc U hU)
  exact ⟨(dist_le_pi_dist U V (previous i)).trans hh,(dist_le_pi_dist U V i).trans hh⟩

theorem signed_image_rate (H : Surrounds D C) (hc : Y.Centered S w V d)
    (hw : w ∈ Y.surviving r Z S) (hd : 0 < d) (hb : InBand C D d)
    (hh : InteriorWall hn hR (developments (Y.A.edge ∘ w) l) V i d)
    (x : space N) (q : ℝ) :
    Rate q (fun h s => Y.imageIntegral C D (domain hn hR x h s) h S w
      (Y.signedPath S w Z V l (h • s • x) h)) := by
  let G := fun h s : ℝ => Y.signedPath S w Z V l (h • s • x) h
  have hm : MeasurablePulses G := by
    filter_upwards with h s _ j
    exact (beams (Y.A.edge ∘ w) (elapsed P S) V j).signed_meas (l j)
      (Y.slotApertures Z S j) (h • s • x) h (elapsed P S j)
  have hu : BoundedPulses G := by
    intro j
    obtain ⟨M,hM,he⟩ := Beam.signed_cost (N:=N) (Y.slotApertures Z S j)
    refine ⟨M,hM,?_⟩
    filter_upwards with h s _ u v p
    exact he (beams (Y.A.edge ∘ w) (elapsed P S) V j) (l j)
      (h • s • x) u v h p (elapsed P S j)
  have he : Y.PairBound C D x S w i G := signed_inner hc hw hd hb hh x
  exact Y.image_pair_rate H hm hu he q

end Mesh
end Polygon.Transfer.NormalForm.Sectors

