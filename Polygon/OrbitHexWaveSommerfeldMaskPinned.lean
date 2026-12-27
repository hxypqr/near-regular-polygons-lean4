import Polygon.OrbitSpatialRapidTest

/-! Retain the preceding support projection at the far exterior of
both products. In this form the input and output of *each* marked
wave stay in the two supports of the shielded passage. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}
open CutOrder Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
open Coherent

def PinnedRapidSides (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    {A : Finset (Fin (S.degree+1))} (ha : A.card = m+4)
    (K : Fin (S.degree+1) → Sectors.Angular.Op) (V : Fin (m+4) → FilterMask)
    (G : Coherent.Profile) (h q M r : ℝ) :=
  ∀ i : Fin (m+4),
    let F := Y.gates S w
    let j := atSlot ha i
    let k := atSlot ha (i+1)
    let L := Y.barriers S w (previous j) * K j
    Coherent.Rapid G h q M r (L * reject (F j) (V i))
      ((CutOrder.follow ha (CutOrder.front F K) i).prod * CutOrder.front F K k) ∧
    Coherent.Rapid G h q M r (L * (V i).multiplier * (CutOrder.follow ha (back F K) i).prod)
      (reject (F (previous k)) (V (i+1)) * CutOrder.front F K k)

variable {ha : A.card = m+4}
    {K X : Fin (S.degree+1) → Sectors.Angular.Op} {V : Fin (m+4) → FilterMask}
    {r h q M T : ℝ} {G : Coherent.Profile}

private lemma rapid_contract {a b p : Sectors.Angular.Op} (hp : ‖p‖ ≤ 1)
    (H : Rapid G h q M r a b) : Rapid G h q M r (p*a) b := by
  intro x ξ hx
  rcases H x ξ hx with h₁|h₂
  · left
    exact (p.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans h₁)
  exact Or.inr h₂

theorem RapidSides.pinned (H : Y.RapidSides S w ha K V G h q M r) :
    Y.PinnedRapidSides S w ha K V G h q M r := by
  intro i
  have hp := Y.A.supportMask_norm (w (previous (atSlot ha i)))
  obtain ⟨h₁,h₂⟩ := H i
  simpa only [barriers,mul_assoc] using
    And.intro (rapid_contract hp h₁) (rapid_contract hp h₂)

set_option maxHeartbeats 650000 in
theorem PinnedRapidSides.adjacent
    (hg : Function.support G.g ⊆ Metric.ball 0 1)
    (hh : 0 < h) (hu : h ≤ 1) (he : Enclosed Y.A r)
    {z : space N} {e : Fin (m+4) → Fin N} {B a : ℝ} {J : ℕ → ℝ}
    (hv : ∀ i, Shear.Billiard.Angular.Screen z (e i) B a J (V i))
    (hc : PacketCaps (Y.gates S w) K T)
    (hx : ∀ j, X j = Y.barriers S w (previous j) * CutOrder.front (Y.gates S w) K j)
    (H : Y.PinnedRapidSides S w ha K V (G.dilate hh) h q M (r+1)) :
    Sectors.Angular.Adjacent (fun i => X (atSlot ha i)) (fun i => (follow ha X i).prod)
      (fun i => (V i).multiplier) (fun i => (V i).multiplier)
      ((2*π)⁻¹^2 * packetCost (r+1) (T*M) * h^q) := by
  intro i
  obtain ⟨h₁,h₂⟩ := H i
  let j := atSlot ha i
  let k := atSlot ha (i+1)
  let F := Y.gates S w
  let L := Y.barriers S w (previous j) * K j
  have hp (l : Fin (S.degree+1)) :
      (F l).multiplier * Y.barriers S w l = (F l).multiplier := Y.A.absorb_support (w l)
  have hb : ‖Y.barriers S w (previous j)‖ ≤ 1 := Y.A.supportMask_norm _
  have hl : ‖L * reject (F j) (V i)‖ ≤ T := by
    rw [show L = Y.barriers S w (previous j) * K j from rfl,mul_assoc]
    exact Sectors.Angular.clip_left hb (hc.left_first j (V i))
  have hr : ‖L * (V i).multiplier * (follow ha (back F K) i).prod‖ ≤ T := by
    simpa only [L,mul_assoc] using Sectors.Angular.clip_left hb (hc.left_last ha i j (V i))
  have h₃ := h₁.overlap hl (hc.right_first ha i k) (fun x ξ hu' =>
    Or.inl (far_left G hg hh hu he hu' ξ (w j) (V i) L))
  have h₄ := h₂.overlap hr (hc.right_last k (V (i+1))) (fun x ξ hu' =>
    Or.inr (far_right G hg hh hu he hu' ξ (w (previous k))
      Y.fine.smooth (hv (i+1)) (CutOrder.front F K k)))
  dsimp only
  rw [outside_first ha F _ K X hp hx,outside_last ha F _ K X hp hx]
  simpa only [L,j,k,F,mul_assoc] using And.intro (h₃.product hh) (h₄.product hh)

end Polygon.Transfer.NormalForm.Sectors.Mesh

