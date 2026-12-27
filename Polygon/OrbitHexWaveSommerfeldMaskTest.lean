import Polygon.OrbitHexWaveSommerfeldMaskPairs
import Polygon.OrbitSpatialAngularSeparation
import Polygon.OrbitHexWaveSommerfeldDirectionsScale

/-! Reduction of the actual angular truncation to packet estimates with
only smooth physical masks at the packet interfaces. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))} {p : space N} {K : Body} {h : ℝ}
open CutOrder Shear.Billiard Shear.Billiard.Angular

def passes (Y : Mesh P) (Z : Slab) (hc : Away C) (hd : Away D) (K : Body)
    (h : ℝ) (S : Window.Schedule (P.n+1)) (i : Fin (S.degree+1)) :=
  doubleSteps Y.W Z hc hd P.t (S.label i) K h

def gates (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (i : Fin (S.degree+1)) := Y.A.m (w i)

def barriers (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (i : Fin (S.degree+1)) := (Y.A.supportMask (w i)).multiplier

theorem restricted_front (H : Y.A.Valid K (displaced p) P.radius)
    (G : Tail.Fan.NormalData K p) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (hh : 0 < h) (w : Y.SlotWord S) (i : Fin (S.degree+1)) :
    Y.restrictedOp Z C D p h S w i = Y.barriers S w (previous i) *
      CutOrder.front (Y.gates S w) (Y.passes Z hc hd K h S) i := by
  unfold restrictedOp CutOrder.front barriers gates passes
  rw [TimeSlot.wave_eq]
  exact congrArg _ (H.window G (Y.slot_confined hz (S.label i)).short
    ((S.label i).bandpass_away hc hd) hh _ _)

def SmoothBearingTest (Y : Mesh P) (Z : Slab) (hc : Away C) (hd : Away D) (x : space N)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) {A : Finset (Fin (S.degree+1))}
    (ha : A.card = m+4) (B : ℝ) :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1,
    let p := h • t • x
    let W := fun i => angleScreen p (Y.A.edge (w (atSlot ha i))) B
      (h^angleExponent (m+3))
    PacketSides ha (Y.gates S w) (Y.passes Z hc hd (body hn hR p) h S)
      W h (target (m+3)+1) M

set_option maxHeartbeats 500000 in
theorem SmoothBearingTest.separation {ha : A.card = m+4} {B : ℝ}
    {hc : Away C} {hd : Away D}
    (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (H : Y.SmoothBearingTest Z hc hd x S w ha B) :
    Y.AngularSeparation (m+3) Z C D x S w A := by
  obtain ⟨M,hM,he⟩ := H
  refine ⟨m,rfl,ha,(charts N B).ncard,2,by norm_num,(2*π)⁻¹^2*M,by positivity,?_⟩
  filter_upwards [he,along_arc x Y.fine.valid,along_arc x (normal_data hn hR),
    self_mem_nhdsWithin] with h h₁ hv hg hh t ht
  change 0 < h at hh
  let W := fun i => angleScreen (h • t • x) (Y.A.edge (w (atSlot ha i))) B
    (h^angleExponent (m+3))
  refine ⟨W,W,?_,?_⟩
  case refine_2 =>
    exact PacketSides.adjacent (Y.gates S w) (Y.barriers S w)
      (Y.passes Z hc hd (body hn hR (h • t • x)) h S) _
      (fun j => Y.A.absorb_support (w j))
      (restricted_front (hv t ht) (hg t ht) hz hc hd hh w)
      (fun j => Y.A.supportMask_norm (w j)) hh (h₁ t ht)
  intro i
  have hs := (angleScreen_spec (h • t • x) (Y.A.edge (w (atSlot ha i))) B
    (show 0 < h^angleExponent (m+3) by positivity)).slices
  exact ⟨hs,hs⟩

theorem SmoothBearingTest.truncate {ha : A.card = m+4} {B : ℝ}
    {hc : Away C} {hd : Away D}
    (hs : ∀ i ∈ A, Y.Shielded Z S w i)
    (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (H : Y.SmoothBearingTest Z hc hd x S w ha B) :
    Y.SlotTruncation (m+3) Z C D x S w :=
  (H.separation hz).truncate hs hz hc hd

end Polygon.Transfer.NormalForm.Sectors.Mesh

