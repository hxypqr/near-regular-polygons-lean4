import Polygon.OrbitSpatialNeighborTest
import Polygon.OrbitHexWaveSommerfeldAnnulusMany

/-! # Replace the global excess trace estimate by two local angular estimates -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CutOrder
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}

def windowsAt (Y : Mesh P) (m J : ℕ) (W : ℝ) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (i : Fin (S.degree+1)) (p : space N) (h : ℝ) (u : FilterMask) :=
  Annulus.Slices u (centerFrame p (Y.A.edge (w i))) (W*h^angleExponent m) J

def AngularSeparation (Y : Mesh P) (m : ℕ) (Z : Slab) (C D : Cutoff) (x : space N)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (A : Finset (Fin (S.degree+1))) :=
  ∃ k : ℕ, m = k+3 ∧ ∃ (ha : A.card = k+4) (J : ℕ) (W : ℝ), 0 < W ∧
    Y.NeighborTest Z C D x S w ha (Y.windowsAt m J W S w)

theorem AngularSeparation.truncate (ha' : ∀ i ∈ A, Y.Shielded Z S w i)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (H : Y.AngularSeparation m Z C D x S w A) :
    Y.SlotTruncation m Z C D x S w := by
  obtain ⟨k,rfl,ha,J,W,hw,h⟩ := H
  exact NeighborTest.truncate ha hz hc hd h (schur_word_many ha' hz hc hd x (k+3) J hw)

end Polygon.Transfer.NormalForm.Sectors.Mesh

