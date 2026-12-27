import Polygon.OrbitSpatialNeighborTest
import Polygon.OrbitHexWaveSommerfeldAnnulusWord

/-! # Sufficiency of the two adjacent error bounds for one angular interval per side -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CutOrder
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}

def singleWindow (Y : Mesh P) (m : ℕ) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (i : Fin (S.degree+1)) (p : space N) (h : ℝ) (u : FilterMask) :=
  ∃ b : ℝ, Annulus.Slice u (centerFrame p (Y.A.edge (w i))) (h^angleExponent m) b

theorem truncate_single (ha : A.card = m+4) (ha' : ∀ i ∈ A, Y.Shielded Z S w i)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (H : Y.NeighborTest Z C D x S w ha (Y.singleWindow (m+3) S w)) :
    Y.SlotTruncation (m+3) Z C D x S w := by
  apply NeighborTest.truncate ha hz hc hd H
  obtain ⟨B,hb,he⟩ := schur_word ha' hz hc hd x (m+3)
  refine ⟨B,hb,?_⟩
  filter_upwards [he] with h hh t ht i hi
  obtain ⟨hn,hs,hg⟩ := hh t ht i hi
  exact ⟨hn,hs,fun u v ⟨b,hu⟩ ⟨b',hv⟩ => hg b b' u v hu hv⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh

