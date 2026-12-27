import Polygon.OrbitSpatialInitialPair
import Polygon.OrbitHexWaveSommerfeldMaskPinnedTest

/-! # Only the factors propagated through the unmarked passage remain -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CutOrder
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}

open Coherent Shear.Billiard Shear.Billiard.Angular ContinuousLinearMap
open scoped ContDiff

def TerminalPair (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    {A : Finset (Fin (S.degree+1))} (ha : A.card = m+4)
    (Z : Slab) (hc : Away C) (hd : Away D) (z : space N) (h : ℝ)
    (G : Coherent.Profile) (b a ρ q M r : ℝ) (i : Fin (m+4)) :=
  let j := atSlot ha i
  let k := atSlot ha (i+1)
  let F := Y.gates S w
  let K := body hn hR z
  let T := Y.passes Z hc hd K h S
  let U := Y.screensAt S w ha z h
  let tr := Retained z K ρ (h^angleExponent (m+3)) (passage ha (elapsed P S) i) b a
  (∀ p ξ, ‖p‖ ≤ r → tr p (-ξ) →
      ‖adjoint ((CutOrder.follow ha (CutOrder.front F T) i).prod * CutOrder.front F T k)
        (G.scaled h p ξ)‖ ≤ M*h^q) ∧
  (∀ p ξ, ‖p‖ ≤ r → tr p ξ →
      ‖(Y.barriers S w (previous j) * T j * (U i).multiplier *
        (CutOrder.follow ha (back F T) i).prod) (G.scaled h p ξ)‖ ≤ M*h^q)

variable {ha : A.card = m+4} {hc : Away C} {hd : Away D} {r b a ρ h q : ℝ}
    {z : space N} {G : Coherent.Profile}

set_option maxHeartbeats 650000 in
theorem pair_reduction {M : Fin (m+4) → ℝ} {T : ℝ} (hh : 0 < h)
    (hm : ∀ i, 0 ≤ M i) (ht : 0 ≤ T)
    (hi : ∀ i, Y.InitialPair S w ha Z hc hd z h G b a ρ (q+2) (M i) i)
    (he : ∀ i, Y.TerminalPair S w ha Z hc hd z h G b a ρ (q+2) T r i) :
    Y.PinnedRapidSides S w ha (Y.passes Z hc hd (body hn hR z) h S) (Y.screensAt S w ha z h)
      G h q (uniformCost (∑ i, M i) T a) r := by
  intro i
  have hm' := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => hm j)
  have hb : M i ≤ ∑ j, M j := Finset.single_le_sum (f:=M) (fun j _ => hm j) (Finset.mem_univ i)
  have hl (ξ : Plane) := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (show 0 ≤ h^(q+2) by positivity)) (Coherent.weight_nonneg ξ)
  obtain ⟨h₁,h₂⟩ := hi i
  obtain ⟨h₃,h₄⟩ := he i
  exact ⟨rapid_input hh hm' ht (fun p ξ => (h₁ p ξ).imp_left (fun h' => h'.trans (hl ξ))) h₃,
    rapid_output hh hm' ht (fun p ξ => (h₂ p ξ).imp_left (fun h' => h'.trans (hl ξ))) h₄⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh
