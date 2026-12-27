import Polygon.OrbitHexWaveSommerfeldMaskPinned

/-! The actual truncation criterion with both shielded endpoints. -/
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

def PinnedRapidTest (Y : Mesh P) (Z : Slab) (hc : Away C) (hd : Away D) (x : space N)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) {A : Finset (Fin (S.degree+1))}
    (ha : A.card = m+4) (B : ℝ) :=
  ∀ (G : Coherent.Profile), ContDiff ℝ ∞ G.g → Function.support G.g = Metric.ball 0 1 →
  ∀ r : ℝ, 0 < r → ∃ M : ℝ, 0 ≤ M ∧
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ t ∈ Icc (0:ℝ) 1,
    let p := h • t • x
    let V := fun i => angleScreen p (Y.A.edge (w (atSlot ha i))) B
      (h^angleExponent (m+3))
    Y.PinnedRapidSides S w ha (Y.passes Z hc hd (body hn hR p) h S)
      V (G.dilate hh) h (target (m+3)+1) M r

variable {ha : A.card = m+4} {B : ℝ} {hc : Away C} {hd : Away D}

theorem RapidTest.pinned (H : Y.RapidTest Z hc hd x S w ha B) :
    Y.PinnedRapidTest Z hc hd x S w ha B := by
  intro G hs hg r hr
  obtain ⟨M,hM,he⟩ := H G hs hg r hr
  refine ⟨M,hM,?_⟩
  filter_upwards [he] with h h' hh t ht
  exact (h' hh t ht).pinned

set_option maxHeartbeats 650000 in
theorem PinnedRapidTest.separation (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (H : Y.PinnedRapidTest Z hc hd x S w ha B) :
    Y.AngularSeparation (m+3) Z C D x S w A := by
  obtain ⟨G,hs,hg⟩ := small_profile (show (0:ℝ) < 1 from zero_lt_one)
  obtain ⟨r,hr,he⟩ := enclosed Y.fine.smooth
  obtain ⟨M,hm,hb⟩ := H G hs hg (r+1) (by positivity)
  obtain ⟨T,ht,hc'⟩ := Y.packet_cap Z hc hd
  have hp := cost_nonneg (r+1) (mul_nonneg (zero_le_one.trans ht) hm)
  refine ⟨m,rfl,ha,(charts N B).ncard,2,by norm_num,
    (2*π)⁻¹^2 * packetCost (r+1) (T*M),by positivity,?_⟩
  filter_upwards [hb,along_arc x Y.fine.valid,along_arc x (normal_data hn hR),
    self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with h h₁ hv hn' hh hu t ht'
  change 0 < h at hh
  change h < 1 at hu
  let W := fun i => angleScreen (h • t • x) (Y.A.edge (w (atSlot ha i))) B
    (h^angleExponent (m+3))
  have hW (i) := angleScreen_spec (h • t • x) (Y.A.edge (w (atSlot ha i))) B
    (show 0 < h^angleExponent (m+3) by positivity)
  refine ⟨W,W,fun i => ⟨(hW i).slices,(hW i).slices⟩,?_⟩
  exact PinnedRapidSides.adjacent hg.subset hh hu.le he
    (e:=fun i => Y.A.edge (w (atSlot ha i))) hW
    (hc' (body hn hR (h • t • x)) h S w)
    (restricted_front (hv t ht') (hn' t ht') hz hc hd hh w) (h₁ hh t ht')

theorem PinnedRapidTest.truncate
    (hs : ∀ i ∈ A, Y.Shielded Z S w i)
    (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (H : Y.PinnedRapidTest Z hc hd x S w ha B) :
    Y.SlotTruncation (m+3) Z C D x S w :=
  (H.separation hz).truncate hs hz hc hd

end Polygon.Transfer.NormalForm.Sectors.Mesh

