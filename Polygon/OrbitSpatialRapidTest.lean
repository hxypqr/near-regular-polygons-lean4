import Polygon.OrbitSpatialRapidSides
import Polygon.OrbitSpatialCoherentSmooth

/-! # Reduction to one rapidly decreasing side on a compact set of centers -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CutOrder
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}

open Coherent Shear.Billiard.Angular
open scoped ContDiff

def RapidTest (Y : Mesh P) (Z : Slab) (hc : Away C) (hd : Away D) (x : space N)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) {A : Finset (Fin (S.degree+1))}
    (ha : A.card = m+4) (B : ℝ) :=
  ∀ (G : Coherent.Profile), ContDiff ℝ ∞ G.g → Function.support G.g = Metric.ball 0 1 →
  ∀ r : ℝ, 0 < r → ∃ M : ℝ, 0 ≤ M ∧
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ t ∈ Icc (0:ℝ) 1,
    let p := h • t • x
    let V := fun i => angleScreen p (Y.A.edge (w (atSlot ha i))) B
      (h^angleExponent (m+3))
    Y.RapidSides S w ha (Y.passes Z hc hd (body hn hR p) h S)
      V (G.dilate hh) h (target (m+3)+1) M r

theorem RapidTest.smooth {ha : A.card = m+4} {B : ℝ} {hc : Away C} {hd : Away D}
    (H : Y.RapidTest Z hc hd x S w ha B) :
    Y.SmoothBearingTest Z hc hd x S w ha B := by
  obtain ⟨G,hs,hg⟩ := small_profile (show (0:ℝ) < 1 from zero_lt_one)
  obtain ⟨r,hr,he⟩ := enclosed Y.fine.smooth
  obtain ⟨M,hm,hb⟩ := H G hs hg (r+1) (by positivity)
  obtain ⟨T,ht,hc'⟩ := Y.packet_cap Z hc hd
  refine ⟨packetCost (r+1) (T*M),cost_nonneg _ (mul_nonneg (zero_le_one.trans ht) hm),?_⟩
  filter_upwards [hb,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with h hh' hh hu t ht'
  change 0 < h at hh
  change h < 1 at hu
  exact RapidSides.packets hg.subset hh hu.le he
    (e:=fun i => Y.A.edge (w (atSlot ha i)))
    (fun i => angleScreen_spec (h • t • x) _ B
      (show 0 < h^angleExponent (m+3) by positivity))
    (hc' (body hn hR (h • t • x)) h S w) (hh' hh t ht')

end Polygon.Transfer.NormalForm.Sectors.Mesh
