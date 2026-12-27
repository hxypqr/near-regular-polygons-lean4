import Polygon.OrbitSpatialCoherentOverlap
import Polygon.OrbitSpatialAngularSeparation
import Polygon.OrbitHexWaveSommerfeldDirectionsScreen

/-! # The two complementary packet products at the actual finite direction lists -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CutOrder
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}

open Shear.Billiard
open Shear.Billiard.Angular

def BearingTest (Y : Mesh P) (Z : Slab) (C D : Cutoff) (x : space N)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) {A : Finset (Fin (S.degree+1))}
    (ha : A.card = m+4) (B : ℝ) :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1,
    let p := h • t • x
    let X := Y.restrictedOp Z C D p h S w
    let W := fun i => angleScreen p (Y.A.edge (w (atSlot ha i))) B
      (h^angleExponent (m+3))
    Coherent.Unmatched (fun i => X (atSlot ha i)) (fun i => (follow ha X i).prod)
      (fun i => (W i).multiplier) (fun i => (W i).multiplier) h (target (m+3)+1) M

set_option maxHeartbeats 500000 in
theorem BearingTest.separation {ha : A.card = m+4} {B : ℝ}
    (H : Y.BearingTest Z C D x S w ha B) :
    Y.AngularSeparation (m+3) Z C D x S w A := by
  obtain ⟨M,hM,he⟩ := H
  refine ⟨m,rfl,ha,(charts N B).ncard,2,by norm_num,(2*π)⁻¹^2 * M,by positivity,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with h h₁ hh t ht
  change 0 < h at hh
  let W := fun i => angleScreen (h • t • x) (Y.A.edge (w (atSlot ha i))) B
    (h^angleExponent (m+3))
  refine ⟨W,W,?_,?_⟩
  case refine_2 =>
    have h₃ := h₁ t ht
    dsimp only at h₃ ⊢
    exact Coherent.Unmatched.adjacent _ _ _ _ h₃ hh
  intro i
  have hs := (angleScreen_spec (h • t • x) (Y.A.edge (w (atSlot ha i))) B
    (show 0 < h^angleExponent (m+3) by positivity)).slices
  exact ⟨hs,hs⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh

