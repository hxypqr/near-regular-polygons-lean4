import Polygon.OrbitHexWaveSommerfeldMaskCaps
import Polygon.OrbitSpatialCoherentEnds
import Polygon.OrbitSpatialCoherentRapid

/-! # Two one-sided tests on a fixed spatial ball for each marked passage -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CutOrder
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}

open Coherent Shear.Billiard Shear.Billiard.Angular

def RapidSides (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    {A : Finset (Fin (S.degree+1))} (ha : A.card = m+4)
    (K : Fin (S.degree+1) → Sectors.Angular.Op) (V : Fin (m+4) → FilterMask)
    (G : Coherent.Profile) (h q M r : ℝ) :=
  ∀ i : Fin (m+4),
    let F := Y.gates S w
    let j := atSlot ha i
    let k := atSlot ha (i+1)
    Coherent.Rapid G h q M r (K j * reject (F j) (V i))
      ((CutOrder.follow ha (CutOrder.front F K) i).prod * CutOrder.front F K k) ∧
    Coherent.Rapid G h q M r (K j * (V i).multiplier * (CutOrder.follow ha (back F K) i).prod)
      (reject (F (previous k)) (V (i+1)) * CutOrder.front F K k)

set_option maxHeartbeats 550000 in
theorem RapidSides.packets {ha : A.card = m+4}
    {K : Fin (S.degree+1) → Sectors.Angular.Op} {V : Fin (m+4) → FilterMask}
    {r h q M T : ℝ} {G : Coherent.Profile}
    (hg : Function.support G.g ⊆ Metric.ball 0 1)
    (hh : 0 < h) (hu : h ≤ 1) (he : Enclosed Y.A r)
    {z : space N} {e : Fin (m+4) → Fin N} {B a : ℝ} {J : ℕ → ℝ}
    (hv : ∀ i, Shear.Billiard.Angular.Screen z (e i) B a J (V i))
    (hc : PacketCaps (Y.gates S w) K T)
    (H : Y.RapidSides S w ha K V (G.dilate hh) h q M (r+1)) :
    PacketSides ha (Y.gates S w) K V h q (packetCost (r+1) (T*M)) := by
  intro i
  obtain ⟨h₁,h₂⟩ := H i
  let j := atSlot ha i
  let k := atSlot ha (i+1)
  refine ⟨h₁.overlap (hc.left_first j (V i)) (hc.right_first ha i k) ?_,
    h₂.overlap (hc.left_last ha i j (V i)) (hc.right_last k (V (i+1))) ?_⟩
  · intro x ξ hx
    exact Or.inl (far_left G hg hh hu he hx ξ (w j) (V i) (K j))
  intro x ξ hx
  exact Or.inr (far_right G hg hh hu he hx ξ (w (previous k))
    Y.fine.smooth (hv (i+1)) (CutOrder.front (Y.gates S w) K k))

end Polygon.Transfer.NormalForm.Sectors.Mesh
